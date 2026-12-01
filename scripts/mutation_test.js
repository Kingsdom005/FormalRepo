// Mutation testing for the MiniC refinement slice.
// Each mutant breaks one guard of step_send; the three lemmas must reject it.
// Usage: node scripts/mutation_test.js
const fs = require('fs');
const { execSync } = require('child_process');

const SRC = 'src/LARTS/MiniC.lean';
const TMP = 'src/LARTS/_Mutant.lean';
const original = fs.readFileSync(SRC, 'utf8');

// The abstract guard lives in Semantics.lean; to mutate only the MiniC side we
// break the correspondence by dropping a conjunct from the concrete guard.
const mutants = [
  {
    name: 'M1-drop-full-queue-guard',
    // Drop the queue-capacity conjunct from CGuard.
    from: '  (c.queue receiver).length < sendCapacity ∧\n  sendCredit <= c.budget sender',
    to: '  sendCredit <= c.budget sender',
  },
  {
    name: 'M2-drop-credit-guard',
    from: '  (c.queue receiver).length < sendCapacity ∧\n  sendCredit <= c.budget sender',
    to: '  (c.queue receiver).length < sendCapacity',
  },
  {
    name: 'M3-reject-mutates-state',
    // Rejected branch returns a mutated state instead of c itself.
    from: '    (c, false)\n\ndef R_C',
    to: '    ({ c with budget := fun x => c.budget x + 1 }, false)\n\ndef R_C',
  },
];

function compile(text) {
  fs.writeFileSync(TMP, text);
  try {
    execSync(`lake env lean -R src ${TMP}`, { stdio: 'pipe' });
    return { ok: true, out: '' };
  } catch (e) {
    return { ok: false, out: (e.stdout || '').toString() + (e.stderr || '').toString() };
  } finally {
    if (fs.existsSync(TMP)) fs.unlinkSync(TMP);
  }
}

console.log('=== Mutation testing: MiniC refinement slice ===\n');
let rejected = 0;
for (const m of mutants) {
  if (!original.includes(m.from)) {
    console.log(`${m.name}: SKIP (pattern not found)`);
    continue;
  }
  const text = original.replace(m.from, m.to);
  const res = compile(text);
  const errLines = res.out.split('\n').filter((l) => /error/.test(l));
  const status = res.ok ? 'SURVIVED (BAD)' : `REJECTED (good, ${errLines.length} errors)`;
  console.log(`${m.name}: ${status}`);
  if (!res.ok) rejected++;
}
console.log(`\n${rejected}/${mutants.length} mutants rejected by the proof.`);
fs.writeFileSync(SRC, original);

// Baseline must still compile.
const base = compile(original);
console.log(`Baseline compiles: ${base.ok ? 'YES' : 'NO'}`);
