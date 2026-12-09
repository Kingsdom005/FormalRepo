#!/usr/bin/env node
// Incremental recheck study for the PACT artifact.
//
// RQ5 in the manuscript reports cold/hot/slice/audit timings but does not define
// a change set.  This script closes that gap: it parses the module import graph,
// picks a concrete guard site (sendCapacity in PACT.Semantics), computes the set
// of modules whose checked statements depend transitively on that site, and
// measures (a) rechecking exactly that closure from a clean build directory and
// (b) a full cold build, three runs each.  The reported "impact" is the closure
// size over the 25-module tree, so incrementality is an observed property of the
// dependency graph rather than an assertion.
//
// Usage: node verification/incremental_study.js [--repeat N] [--json]

const fs = require('fs');
const path = require('path');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..');
const SRC = path.join(ROOT, 'src');
const PACT_DIR = path.join(SRC, 'PACT');
// Two contrasting change sites: a foundational guard (nearly everything depends
// on it) and a leaf theorem package (nothing depends on it).  Reporting both
// makes the recheck cost predictable from the dependency graph instead of
// quoting a single favourable number.
const SEEDS = [
  { mod: 'PACT.Semantics', change: 'sendCapacity guard in PACT.Semantics' },
  { mod: 'PACT.PortCost', change: 'four-obligation port-package theorem in PACT.PortCost' },
];

function minimalEnv() {
  const sep = process.platform === 'win32' ? ';' : ':';
  const keep = (process.env.PATH || '').split(sep)
    .filter((p) => /elan|node|System32|Windows|mingw64/i.test(p));
  return {
    PATH: keep.join(sep),
    HOME: process.env.HOME || '',
    USERPROFILE: process.env.USERPROFILE || '',
    SystemRoot: process.env.SystemRoot || 'C:\\Windows',
    TEMP: process.env.TEMP || '',
    TMP: process.env.TMP || '',
  };
}

function runLakeBuild() {
  const t = Date.now();
  const r = spawnSync('lake', ['build'], { cwd: ROOT, env: minimalEnv(), encoding: 'utf8' });
  return { ok: r.status === 0, ms: Date.now() - t };
}

function runModuleCheck(mods) {
  const t = Date.now();
  let ok = true;
  for (const mod of mods) {
    const file = path.join(SRC, mod.replace(/^PACT\./, 'PACT') + '.lean');
    const r = spawnSync('lake', ['env', 'lean', '-R', 'src', file],
      { cwd: ROOT, env: minimalEnv(), encoding: 'utf8' });
    if (r.status !== 0) ok = false;
  }
  return { ok, ms: Date.now() - t };
}

function dependencyGraph() {
  const graph = {};
  for (const f of fs.readdirSync(PACT_DIR).filter((f) => f.endsWith('.lean'))) {
    const mod = 'PACT.' + f.slice(0, -5);
    const text = fs.readFileSync(path.join(PACT_DIR, f), 'utf8');
    graph[mod] = [...text.matchAll(/^import\s+(PACT\.\w+)/gm)].map((m) => m[1]);
  }
  return graph;
}

function reverseClosure(graph, seed) {
  // Modules that import seed transitively: these must be rechecked after a
  // change to seed's declarations (a conservative dependency closure).
  const affected = new Set([seed]);
  let changed = true;
  while (changed) {
    changed = false;
    for (const [mod, deps] of Object.entries(graph)) {
      if (!affected.has(mod) && deps.some((d) => affected.has(d))) {
        affected.add(mod);
        changed = true;
      }
    }
  }
  return [...affected].sort();
}

function median(values) {
  const s = [...values].sort((a, b) => a - b);
  const m = Math.floor(s.length / 2);
  return s.length % 2 ? s[m] : Math.round((s[m - 1] + s[m]) / 2);
}

function main() {
  const args = process.argv.slice(2);
  const repeat = args.includes('--repeat') ? Math.max(1, Number(args[args.indexOf('--repeat') + 1]) || 3) : 3;
  const wantJson = args.includes('--json');

  const graph = dependencyGraph();
  const totalModules = Object.keys(graph).length + 1; // + root PACT.lean

  const cold = [];
  for (let i = 0; i < repeat; i++) {
    spawnSync('lake', ['clean'], { cwd: ROOT, env: minimalEnv(), encoding: 'utf8' });
    cold.push(runLakeBuild().ms);
  }

  const studies = SEEDS.map((seed) => {
    const closure = reverseClosure(graph, seed.mod);
    const incremental = [];
    for (let i = 0; i < repeat; i++) {
      spawnSync('lake', ['clean'], { cwd: ROOT, env: minimalEnv(), encoding: 'utf8' });
      incremental.push(runModuleCheck(closure).ms);
    }
    return {
      seed: seed.mod,
      changeSet: seed.change,
      affectedModules: closure.length,
      unaffectedModules: totalModules - closure.length,
      affected: closure,
      timingsMs: {
        closureRecheckMedian: median(incremental), closureSamples: incremental,
      },
    };
  });

  // Restore a healthy full build.
  spawnSync('lake', ['clean'], { cwd: ROOT, env: minimalEnv(), encoding: 'utf8' });
  const restored = runLakeBuild();

  const result = {
    totalModules,
    coldBuildMs: { median: median(cold), samples: cold },
    studies,
    buildRestored: restored.ok,
  };

  if (wantJson) {
    console.log(JSON.stringify(result, null, 2));
  } else {
    console.log(`Full tree: ${totalModules} modules; cold build median ${result.coldBuildMs.median} ms`);
    for (const s of studies) {
      console.log(`\nChange set: ${s.changeSet}`);
      console.log(`  dependency closure: ${s.affectedModules}/${totalModules} ` +
        `(${s.unaffectedModules} unaffected)`);
      console.log(`  closure recheck median: ${s.timingsMs.closureRecheckMedian} ms ` +
        `(${s.timingsMs.closureSamples.join(', ')})`);
    }
    console.log(`\nFull build restored: ${restored.ok ? 'yes' : 'NO'}`);
  }
  if (!restored.ok) process.exitCode = 1;
}

main();
