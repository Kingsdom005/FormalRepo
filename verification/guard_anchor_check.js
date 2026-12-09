#!/usr/bin/env node
/*
 * Guard-source anchoring checker.
 *
 * Purpose: shrink the trust surface of the manually encoded C guards in
 * PACT.CExpr.  Instead of asking the reader to trust that a tagged expression
 * faithfully reflects a host source site, this checker reads the real C files
 * from the host tree and *machine-extracts* the protection-relevant token
 * patterns at each site, then compares them with an expectation table that is
 * versioned together with the Lean guards.
 *
 * What is still manual: choosing the site and writing the expected pattern.
 * What becomes machine-checked: that the real source at that site still
 * contains the decision the model guard claims to project.  A drift in the
 * host source (guard removed, renamed, inverted) is reported as a failure.
 *
 * Scope: eight sites in five host C files.  The first four are the original
 * extraction anchors; the four added sites cover the resource-lifecycle
 * tokens (space creation/release, task registration and exit cleanup) that
 * are machine-anchored but NOT claimed to be guard-extraction sites.
 *
 * Usage:
 *   node verification/guard_anchor_check.js [--host PATH] [--json] [--out PATH]
 *
 * Default host path is the RTEMS tree used by the manuscript; override with
 * --host for another checkout.
 */

const fs = require('fs');
const path = require('path');

const DEFAULT_HOST = path.resolve(
  __dirname,
  '../../../master-thesis/rtems-LARTS-2fcb66b996f0361a6ed266451e7522655495f337'
);

/*
 * Expectation table.  Each entry ties one tagged guard in PACT.CExpr to a
 * concrete source file and the token patterns that must be present for the
 * projection claim to hold.  Patterns are regular expressions applied to the
 * whole file; `count` is the minimum number of distinct lines that must match.
 */
const EXPECTATIONS = [
  {
    id: 'syscall',
    leanGuard: 'syscallGuardExpr / sendGuardExpr',
    file: 'cpukit/libenhance/kernel/rtems_syscall.c',
    description: 'syscall number bounds check gates the kernel entry',
    patterns: [
      { name: 'lower_bound', re: /number\s*>\s*0/, minLines: 1 },
      { name: 'upper_bound', re: /number\s*<\s*NELEM\s*\(\s*rtems_syscalls\s*\)/, minLines: 1 },
    ],
  },
  {
    id: 'space',
    leanGuard: 'mapGuardExpr',
    file: 'cpukit/libenhance/space/rtems_mmspace.c',
    description: 'region range check gates private mapping creation',
    patterns: [
      { name: 'range_guard', re: /region_begin\s*>=\s*region_end/, minLines: 1 },
      { name: 'align_down', re: /RTEMS_ALIGN_DOWN\s*\(/, minLines: 1 },
      { name: 'align_up', re: /RTEMS_ALIGN_UP\s*\(/, minLines: 1 },
    ],
  },
  {
    id: 'exit',
    leanGuard: 'destroyGuardExpr',
    file: 'cpukit/libenhance/classic/rtemsenhanceexit.c',
    description: 'reclamation is gated by shared-space ownership condition',
    patterns: [
      { name: 'ownership_guard', re: /shared_pid\s*==\s*enhance_task->pid/, minLines: 1 },
      { name: 'image_free', re: /_Workspace_Free\s*\(\s*enhance_task->enhance_image\s*\)/, minLines: 1 },
      { name: 'space_free', re: /_RtemsUserSpaceFree\s*\(\s*enhance_task->enhance_vms\s*\)/, minLines: 1 },
    ],
  },
  {
    id: 'task_header',
    leanGuard: 'switchGuardExpr / admitGuardExpr',
    file: 'cpukit/include/rtems/enhancetask/enhance_t.h',
    description: 'enhanced task control block carries domain identity via PID fields',
    patterns: [
      { name: 'pid_field', re: /\bpid\b/, minLines: 1 },
      { name: 'shared_pid_field', re: /shared_pid/, minLines: 1 },
      { name: 'address_space', re: /enhance_vms/, minLines: 1 },
    ],
  },
  {
    id: 'space_create',
    leanGuard: 'allocate lifecycle anchor (no extraction claim)',
    file: 'cpukit/libenhance/space/rtems_mmspace.c',
    description: 'address-space creation gates allocation failure and ASID bound',
    patterns: [
      { name: 'space_alloc_check', re: /if\s*\(\s*!\s*space\s*\)/, minLines: 1 },
      { name: 'asid_bound', re: /asid\s*>=\s*KERNEL_ASID_MAX/, minLines: 1 },
      { name: 'mapping_alloc_check', re: /if\s*\(\s*!\s*mm\s*\)/, minLines: 1 },
    ],
  },
  {
    id: 'space_release',
    leanGuard: 'unmapPrivate/recycle lifecycle anchor (no extraction claim)',
    file: 'cpukit/libenhance/space/rtems_mmspace.c',
    description: 'address-space teardown checks the root pointer before release',
    patterns: [
      { name: 'release_null_guard', re: /if\s*\(\s*space\s*\)/, minLines: 1 },
      { name: 'release_call', re: /_RtemsUserSpacePageTableRelease\s*\(\s*space\s*\)/, minLines: 1 },
      { name: 'free_entry', re: /void\s+_RtemsUserSpaceFree\s*\(/, minLines: 1 },
    ],
  },
  {
    id: 'task_registry',
    leanGuard: 'spawn/stop lifecycle anchor (no extraction claim)',
    file: 'cpukit/libenhance/classic/enhancetaskmanagement.c',
    description: 'PID lookup bounds the index and install/clear pairs bind a domain',
    patterns: [
      { name: 'pid_bound', re: /pid\s*>=\s*RTEMS_ENHANCE_COUNT_MAX/, minLines: 1 },
      { name: 'registry_install', re: /process_vectors\s*\[\s*enhance_task->pid\s*\]\s*=\s*enhance_task/, minLines: 1 },
      { name: 'registry_clear', re: /process_vectors\s*\[\s*child_enhance->pid\s*\]\s*=\s*NULL/, minLines: 1 },
    ],
  },
  {
    id: 'exit_cleanup',
    leanGuard: 'stop/recycle lifecycle anchor (no extraction claim)',
    file: 'cpukit/libenhance/classic/rtemsenhanceexit.c',
    description: 'exit cleanup gates per-process descriptor release and task teardown',
    patterns: [
      { name: 'clone_files_guard', re: /clone_flags\s*&\s*RTEMS_CLONE_FILES/, minLines: 1 },
      { name: 'pfd_list_free', re: /_Workspace_Free\s*\(\s*enhance_task->pfd_list\s*\)/, minLines: 1 },
      { name: 'eid_guard', re: /if\s*\(\s*!\s*enhance_task->eid\s*\)/, minLines: 1 },
    ],
  },
];

function parseArgs(argv) {
  const args = { host: DEFAULT_HOST, json: false, out: null };
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === '--host') args.host = path.resolve(argv[++i]);
    else if (argv[i] === '--json') args.json = true;
    else if (argv[i] === '--out') args.out = path.resolve(argv[++i]);
    else if (argv[i] === '--help') {
      console.log('Usage: guard_anchor_check.js [--host PATH] [--json] [--out PATH]');
      process.exit(0);
    }
  }
  return args;
}

function matchingLines(text, re) {
  const lines = text.split(/\r?\n/);
  const out = [];
  for (let i = 0; i < lines.length; i++) {
    if (re.test(lines[i])) out.push(i + 1);
  }
  return out;
}

function checkAll(host) {
  const entries = [];
  for (const exp of EXPECTATIONS) {
    const abs = path.join(host, exp.file);
    const entry = {
      id: exp.id,
      leanGuard: exp.leanGuard,
      file: exp.file,
      sourceFound: fs.existsSync(abs),
      description: exp.description,
      patterns: [],
    };
    let text = '';
    if (entry.sourceFound) text = fs.readFileSync(abs, 'utf8');
    let allOk = entry.sourceFound;
    for (const pat of exp.patterns) {
      const lines = entry.sourceFound ? matchingLines(text, pat.re) : [];
      const ok = lines.length >= pat.minLines;
      if (!ok) allOk = false;
      entry.patterns.push({ name: pat.name, minLines: pat.minLines, matchedLines: lines.length, sampleLines: lines.slice(0, 3), ok });
    }
    entry.ok = allOk;
    entries.push(entry);
  }
  const passed = entries.filter(e => e.ok).length;
  return {
    host,
    generatedAt: new Date().toISOString(),
    siteCount: entries.length,
    passed,
    failed: entries.length - passed,
    allOk: passed === entries.length,
    entries,
  };
}

function main() {
  const args = parseArgs(process.argv.slice(2));
  const result = checkAll(args.host);
  const text = JSON.stringify(result, null, 2);
  if (args.out) fs.writeFileSync(args.out, text + '\n');
  if (args.json) {
    console.log(text);
  } else {
    console.log(`Guard-source anchoring: ${result.passed}/${result.siteCount} sites matched`);
    for (const e of result.entries) {
      console.log(`  [${e.ok ? 'OK' : 'FAIL'}] ${e.id} (${e.file})`);
      for (const p of e.patterns) {
        console.log(`      ${p.ok ? '+' : '-'} ${p.name}: ${p.matchedLines} line(s)`);
      }
    }
  }
  if (!result.allOk) process.exitCode = 1;
}

main();
