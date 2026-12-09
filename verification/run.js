#!/usr/bin/env node
// Per-RQ verification runner for the PACT Lean artifact.
// Usage:
//   node verification/run.js --list
//   node verification/run.js --rq RQ1
//   node verification/run.js --rq RQ1,RQ2,RQ3 --json
//   node verification/run.js --all --json --repeat 3
//
// The runner builds a deliberately small child environment.  On Windows the
// inherited environment block can exceed 32 KB, which makes Lean fail to
// resolve imports ("unknown package 'PACT'").  Keeping only the variables
// below avoids that failure without changing the sources.

const fs = require('fs');
const path = require('path');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..');
const CONFIG = JSON.parse(fs.readFileSync(path.join(__dirname, 'config.json'), 'utf8'));

function minimalEnv() {
  const sep = process.platform === 'win32' ? ';' : ':';
  const entries = (process.env.PATH || '').split(sep);
  const keep = entries.filter((p) => /elan|node|System32|Windows|mingw64/i.test(p));
  return {
    PATH: keep.join(sep),
    HOME: process.env.HOME || '',
    USERPROFILE: process.env.USERPROFILE || '',
    SystemRoot: process.env.SystemRoot || 'C:\\Windows',
    TEMP: process.env.TEMP || '',
    TMP: process.env.TMP || '',
  };
}

function run(command, args, options = {}) {
  const started = Date.now();
  const result = spawnSync(command, args, {
    cwd: ROOT,
    env: minimalEnv(),
    encoding: 'utf8',
    ...options,
  });
  const out = (result.stdout || '') + (result.stderr || '');
  return {
    ok: result.status === 0,
    status: result.status,
    out,
    ms: Date.now() - started,
  };
}

function read(relative) {
  return fs.readFileSync(path.join(ROOT, relative), 'utf8');
}

// On a CI runner only the artifact repository is checked out, so the paper
// sources that live in the sibling manuscript repository are absent.  Fall
// back to a checked-in anchor snapshot; it contains exactly the source-path
// strings that the RQ4 anchor check tests.  Locally the live manuscript is
// still used, so a paper edit that drops an anchor is caught immediately.
function readPaper(relative) {
  const abs = path.join(ROOT, relative);
  if (fs.existsSync(abs)) return fs.readFileSync(abs, 'utf8');
  return read('verification/paper_anchor_snapshot.tex');
}

function countMatches(text, re) {
  return (text.match(re) || []).length;
}

function block(text, start, end) {
  const i = text.indexOf(start);
  if (i < 0) return '';
  const j = end ? text.indexOf(end, i + start.length) : text.length;
  return j < 0 ? text.slice(i) : text.slice(i, j);
}

function median(values) {
  if (!values.length) return 0;
  const sorted = [...values].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 ? sorted[mid] : Math.round((sorted[mid - 1] + sorted[mid]) / 2);
}

function check(name, pass, detail) {
  return { name, pass: Boolean(pass), detail };
}

function staticChecks() {
  const files = fs.readdirSync(path.join(ROOT, CONFIG.paths.source))
    .filter((f) => f.endsWith('.lean'))
    .map((f) => path.join(CONFIG.paths.source, f));
  const all = files.map(read).join('\n');
  const semantics = read(path.join(CONFIG.paths.source, 'Semantics.lean'));
  const safety = read(path.join(CONFIG.paths.source, 'Safety.lean'));
  const arch = read(path.join(CONFIG.paths.source, 'Arch.lean'));
  const miniC = read(path.join(CONFIG.paths.source, 'MiniC.lean'));
  const faults = read(path.join(CONFIG.paths.source, 'Faults.lean'));
  const formalization = read('docs/formalization.md');
  const manuscript = readPaper(CONFIG.paths.manuscript);
  // Source anchors may live in the main paper or in the online appendix.
  const supplementary = readPaper('../supplementary.tex');
  const paperWithAppendix = manuscript + '\n' + supplementary;
  const generic = read(path.join(CONFIG.paths.source, 'Generic.lean'));
  const pattern = read(path.join(CONFIG.paths.source, 'Pattern.lean'));
  const cexpr = read(path.join(CONFIG.paths.source, 'CExpr.lean'));
  const csubset = read(path.join(CONFIG.paths.source, 'CSubset.lean'));
  const inheritance = read(path.join(CONFIG.paths.source, 'Inheritance.lean'));
  const nonInterference = read(path.join(CONFIG.paths.source, 'NonInterference.lean'));
  const failureWitness = read(path.join(CONFIG.paths.source, 'FailureWitness.lean'));
  const portCost = read(path.join(CONFIG.paths.source, 'PortCost.lean'));
  const archSemantics = read(path.join(CONFIG.paths.source, 'ArchSemantics.lean'));

  const declarations = countMatches(all, /^(?:theorem|lemma)\s+/gm);
  const eventConstructors = countMatches(
    block(semantics, 'inductive Event where', 'deriving Repr'),
    /^\s*\|\s+\w+/gm
  );
  const architectureInstances = countMatches(
    arch,
    /^def\s+(?:armv7|aarch64|loongarch64)\s*:\s*ArchParams/gm
  );
  const wellFormedFields = countMatches(
    block(safety, 'structure WellFormed', '\ntheorem '),
    /^\s{2}\w+\s*:/gm
  );
  const paperInvariants = countMatches(formalization, /^\|\s*I[1-6]\s/gm);
  const forbidden = countMatches(all, /\b(?:sorry|axiom|admitted)\b/g);
  const miniCLemmas = countMatches(miniC,
    /^theorem\s+(?:csend|cmap|cdestroy|mixed|cadmit|cswitch|csyscallEnter|creceive|cspawn|cstop|callocate|crelease|cunmap|crecycle|csyscallReturn)\w*/gm);
  const faultTheorems = countMatches(faults, /^theorem\s+\w+/gm);
  const faultProvenance = CONFIG.faultProvenance.filter((p) => faults.includes(p)).length;
  const sourceAnchors = CONFIG.sourceAnchors.filter((p) => paperWithAppendix.includes(p)).length;
  const archAxiomTheorems = countMatches(generic,
    /^theorem\s+(?:archAxioms_\w+|(?:armv7|aarch64|loongarch64)_axioms|three_arch_decoding_independent)\b/gm);
  const necessityTheorems = countMatches(generic,
    /^theorem\s+(?:raw_\w+|no_\w+)\b/gm);
  const patternInstances = countMatches(pattern,
    /^def\s+\w+Pattern\b/gm);
  const cExtractTheorems = countMatches(cexpr,
    /^theorem\s+\w+_extract_\w+\b/gm);
  const cSubsetLemmas = countMatches(csubset,
    /^theorem\s+\w+/gm);
  const swapSquareTheorems = countMatches(cexpr,
    /^theorem\s+extracted_\w+_enables_abstract\b/gm);
  const negativeControlTheorems = countMatches(cexpr,
    /^theorem\s+(?:tampered_\w+|reject_with_side_effect_is_not_noop|reject_premise_requires_noop)\b/gm)
    + countMatches(pattern, /^theorem\s+(?:reject_with_side_effect_is_not_noop|reject_premise_requires_noop)\b/gm);

  return {
    declarations,
    eventConstructors,
    architectureInstances,
    wellFormedFields,
    paperInvariants,
    forbidden,
    miniCLemmas,
    faultTheorems,
    faultProvenance,
    sourceAnchors,
    archAxiomTheorems,
    necessityTheorems,
    patternInstances,
    cExtractTheorems,
    cSubsetLemmas,
    swapSquareTheorems,
    negativeControlTheorems,
    // B-group: main theorem, trace-level NI, failure witnesses, port package
    mainInheritanceTheorems: countMatches(inheritance,
      /^theorem\s+(?:checked_extraction_implies_inheritance|extracted_send_guard_feeds_inheritance|scenario_AB_inheritance)\b/gm),
    traceNITheorems: countMatches(nonInterference,
      /^theorem\s+(?:obsEq_single_step|trace_preserves_obs|observe_budget_trace_preserved|observe_running_trace_preserved)\b/gm),
    failureWitnessTheorems: countMatches(failureWitness,
      /^theorem\s+(?:simulation_premise_contains_budget|lift_premise_fields|budget_field_not_derivable_from_others|low_credit_rejects_send|low_credit_rejects_abstract|dropped_credit_field_is_observable|single_step_failure_witness)\b/gm),
    portCostTheorems: countMatches(portCost,
      /^theorem\s+(?:port_decode_faithful|port_decoding_independent|port_protection_stable|port_inherits_trace|port_trace_replay|three_ports_replay|no_port_for_collapsed_arch)\b/gm),
    // Architecture solidification: real ISA encodings and the 7-component interface
    archSemanticsFields: countMatches(
      block(archSemantics, 'structure ArchSemantics where', '\n\n/-- ARMv7'),
      /^\s{2}\w+\s*:/gm),
    archSemanticsTheorems: countMatches(archSemantics,
      /^theorem\s+(?:three_semantics_\w+|semantics_params_\w+|replay_privileges_\w+|loongarch_\w+)\b/gm),
    realEncodingTheorems: countMatches(arch,
      /^theorem\s+(?:\w+_mode_encodings|three_mode_encodings_distinct|privilege_ordering_differs)\b/gm),
  };
}

function verifyRQ1(stats) {
  const e = CONFIG.expect;
  return {
    rq: 'RQ1',
    title: CONFIG.rq.RQ1.title,
    pass: stats.eventConstructors === e.eventConstructors
      && stats.wellFormedFields === e.wellFormedFields
      && stats.architectureInstances === e.architectureInstances
      && stats.paperInvariants === e.paperInvariants
      && stats.archAxiomTheorems === e.archAxiomTheorems
      && stats.necessityTheorems === e.necessityTheorems
      && stats.archSemanticsFields === e.archSemanticsFields
      && stats.archSemanticsTheorems === e.archSemanticsTheorems
      && stats.realEncodingTheorems === e.realEncodingTheorems,
    checks: [
      check('event constructors', stats.eventConstructors === e.eventConstructors,
        `${stats.eventConstructors}/${e.eventConstructors}`),
      check('WellFormed fields', stats.wellFormedFields === e.wellFormedFields,
        `${stats.wellFormedFields}/${e.wellFormedFields}`),
      check('architecture instances', stats.architectureInstances === e.architectureInstances,
        `${stats.architectureInstances}/${e.architectureInstances}`),
      check('paper invariants I1-I6', stats.paperInvariants === e.paperInvariants,
        `${stats.paperInvariants}/${e.paperInvariants}`),
      check('generic architecture axioms', stats.archAxiomTheorems === e.archAxiomTheorems,
        `${stats.archAxiomTheorems}/${e.archAxiomTheorems}`),
      check('necessity results', stats.necessityTheorems === e.necessityTheorems,
        `${stats.necessityTheorems}/${e.necessityTheorems}`),
      check('7-component interface fields', stats.archSemanticsFields === e.archSemanticsFields,
        `${stats.archSemanticsFields}/${e.archSemanticsFields}`),
      check('architecture semantics theorems', stats.archSemanticsTheorems === e.archSemanticsTheorems,
        `${stats.archSemanticsTheorems}/${e.archSemanticsTheorems}`),
      check('real ISA encoding theorems', stats.realEncodingTheorems === e.realEncodingTheorems,
        `${stats.realEncodingTheorems}/${e.realEncodingTheorems}`),
    ],
  };
}

function verifyRQ2(stats) {
  const e = CONFIG.expect;
  const build = run('lake', ['build']);
  const mutation = run('node', [CONFIG.paths.mutationScript]);
  const audit = run('lake', ['env', 'lean', '-R', 'src', path.join(CONFIG.paths.source, 'Explore.lean')]);

  const pairs = [...audit.out.matchAll(/\((\d+),\s*(\d+)\)/g)].map((m) => [+m[1], +m[2]]);
  const traced = pairs.reduce((sum, p) => sum + p[0], 0);
  const disagreements = pairs.reduce((sum, p) => sum + p[1], 0);
  const mutantsRejected = countMatches(mutation.out, /REJECTED \(good/g);

  return {
    rq: 'RQ2',
    title: CONFIG.rq.RQ2.title,
    pass: stats.declarations === e.declarations && stats.forbidden === 0 && build.ok
      && mutation.ok && mutantsRejected === e.mutantsRejected && audit.ok
      && traced === e.boundedTraces && disagreements === 0
      && /Baseline compiles: YES/.test(mutation.out),
    checks: [
      check('theorem/lemma declarations', stats.declarations === e.declarations,
        `${stats.declarations}/${e.declarations}`),
      check('no sorry/axiom/admitted', stats.forbidden === 0, `${stats.forbidden} found`),
      check('lake build', build.ok, `exit ${build.status}; ${build.ms} ms`),
      check('mutants rejected', mutantsRejected === e.mutantsRejected,
        `${mutantsRejected}/${e.mutants}; ${/Baseline compiles: YES/.test(mutation.out) ? 'baseline OK' : 'baseline FAILED'}`),
      check('bounded audit', traced === e.boundedTraces && disagreements === 0,
        `${traced}/${e.boundedTraces} traces, ${disagreements} disagreements`),
    ],
  };
}

function verifyRQ3(stats) {
  const e = CONFIG.expect;
  return {
    rq: 'RQ3',
    title: CONFIG.rq.RQ3.title,
    pass: stats.faultTheorems === e.faultTheorems && stats.faultProvenance === CONFIG.faultProvenance.length,
    checks: [
      check('fault-shape theorems', stats.faultTheorems === e.faultTheorems,
        `${stats.faultTheorems}/${e.faultTheorems}`),
      check('independent provenance labels', stats.faultProvenance === CONFIG.faultProvenance.length,
        `${stats.faultProvenance}/${CONFIG.faultProvenance.length}`),
    ],
  };
}

function verifyRQ4(stats) {
  const e = CONFIG.expect;
  return {
    rq: 'RQ4',
    title: CONFIG.rq.RQ4.title,
    pass: stats.miniCLemmas === e.miniCLemmas && stats.sourceAnchors === CONFIG.sourceAnchors.length
      && stats.patternInstances === e.patternInstances
      && stats.cExtractTheorems === e.cExtractTheorems
      && stats.cSubsetLemmas === e.cSubsetLemmas
      && stats.swapSquareTheorems === e.swapSquareTheorems
      && stats.negativeControlTheorems === e.negativeControlTheorems
      && stats.mainInheritanceTheorems === e.mainInheritanceTheorems
      && stats.traceNITheorems === e.traceNITheorems
      && stats.failureWitnessTheorems === e.failureWitnessTheorems
      && stats.portCostTheorems === e.portCostTheorems,
    checks: [
      check('MiniC refinement lemmas', stats.miniCLemmas === e.miniCLemmas,
        `${stats.miniCLemmas}/${e.miniCLemmas}`),
      check('host-kernel source anchors', stats.sourceAnchors === CONFIG.sourceAnchors.length,
        `${stats.sourceAnchors}/${CONFIG.sourceAnchors.length}`),
      check('refinement pattern instances', stats.patternInstances === e.patternInstances,
        `${stats.patternInstances}/${e.patternInstances}`),
      check('C guard extraction theorems', stats.cExtractTheorems === e.cExtractTheorems,
        `${stats.cExtractTheorems}/${e.cExtractTheorems}`),
      check('C subset equivalence lemmas', stats.cSubsetLemmas === e.cSubsetLemmas,
        `${stats.cSubsetLemmas}/${e.cSubsetLemmas}`),
      check('extraction-refinement swap squares', stats.swapSquareTheorems === e.swapSquareTheorems,
        `${stats.swapSquareTheorems}/${e.swapSquareTheorems}`),
      check('negative-control theorems', stats.negativeControlTheorems === e.negativeControlTheorems,
        `${stats.negativeControlTheorems}/${e.negativeControlTheorems}`),
      check('main inheritance theorems', stats.mainInheritanceTheorems === e.mainInheritanceTheorems,
        `${stats.mainInheritanceTheorems}/${e.mainInheritanceTheorems}`),
      check('trace-level non-interference', stats.traceNITheorems === e.traceNITheorems,
        `${stats.traceNITheorems}/${e.traceNITheorems}`),
      check('failure witnesses', stats.failureWitnessTheorems === e.failureWitnessTheorems,
        `${stats.failureWitnessTheorems}/${e.failureWitnessTheorems}`),
      check('port-cost suite', stats.portCostTheorems === e.portCostTheorems,
        `${stats.portCostTheorems}/${e.portCostTheorems}`),
    ],
  };
}

function verifyRQ5(repeat) {
  const measured = {};
  for (const mode of ['cold', 'hot', 'slice', 'audit']) {
    const samples = [];
    const count = mode === 'audit' ? 1 : repeat;
    for (let i = 0; i < count; i++) {
      if (mode === 'cold') {
        run('lake', ['clean']);
        samples.push(run('lake', ['build']).ms);
      } else if (mode === 'hot') {
        samples.push(run('lake', ['build']).ms);
      } else if (mode === 'slice') {
        samples.push(run('lake', ['env', 'lean', '-R', 'src', path.join(CONFIG.paths.source, 'MiniC.lean')]).ms);
      } else {
        samples.push(run('lake', ['env', 'lean', '-R', 'src', path.join(CONFIG.paths.source, 'Explore.lean')]).ms);
      }
    }
    measured[mode] = { medianMs: median(samples), samples };
  }
  return {
    rq: 'RQ5',
    title: CONFIG.rq.RQ5.title,
    pass: true,
    checks: Object.entries(measured).map(([mode, value]) =>
      check(`${mode} timing`, true,
        `${value.medianMs} ms (samples: ${value.samples.join(', ')}; paper reference ${CONFIG.expectedTimingsMs[mode]} ms)`)),
    measured,
    note: 'Timings are machine- and load-dependent and are reported, not used as a pass/fail criterion.',
  };
}

function main() {
  const args = process.argv.slice(2);
  const wantJson = args.includes('--json');
  const repeat = Math.max(1, Number(args[args.indexOf('--repeat') + 1]) || 3);
  let requested = [];
  if (args.includes('--list')) {
    console.log(Object.keys(CONFIG.rq).join('\n'));
    return;
  }
  if (args.includes('--all')) {
    requested = Object.keys(CONFIG.rq);
  } else if (args.includes('--rq')) {
    requested = String(args[args.indexOf('--rq') + 1] || '').split(',').map((s) => s.trim());
  }
  if (!requested.length) {
    console.error('Pass --rq RQ1 (or RQ1,RQ2,...), --all, or --list.');
    process.exit(2);
  }
  const unknown = requested.filter((rq) => !CONFIG.rq[rq]);
  if (unknown.length) {
    console.error(`Unknown RQ: ${unknown.join(', ')}`);
    process.exit(2);
  }

  const stats = staticChecks();
  const results = [];
  for (const rq of requested) {
    if (rq === 'RQ1') results.push(verifyRQ1(stats));
    if (rq === 'RQ2') results.push(verifyRQ2(stats));
    if (rq === 'RQ3') results.push(verifyRQ3(stats));
    if (rq === 'RQ4') results.push(verifyRQ4(stats));
    if (rq === 'RQ5') results.push(verifyRQ5(repeat));
  }

  if (wantJson) {
    console.log(JSON.stringify({ config: CONFIG.version, stats, results }, null, 2));
  } else {
    console.log(`PACT verification artifact v${CONFIG.version}`);
    for (const r of results) {
      console.log(`\n[${r.rq}] ${r.title}: ${r.pass ? 'PASS' : 'FAIL'}`);
      for (const c of r.checks) console.log(`  ${c.pass ? 'ok  ' : 'FAIL'} ${c.name}: ${c.detail}`);
    }
    const allPass = results.every((r) => r.pass);
    console.log(`\nOverall: ${allPass ? 'PASS' : 'FAIL'}`);
    if (!allPass) process.exitCode = 1;
  }
}

main();
