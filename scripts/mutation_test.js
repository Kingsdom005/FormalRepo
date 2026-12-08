// Mutation testing for the MiniC refinement slice.
// Each mutant breaks one guard or one correspondence field; the lemmas must
// reject it. Usage: node scripts/mutation_test.js
const fs = require('fs');
const { spawnSync } = require('child_process');

const SRC = 'src/PACT/MiniC.lean';
const TMP = 'src/PACT/_Mutant.lean';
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
  {
    name: 'M4-drop-map-active-guard',
    // Drop the domain-active conjunct from CMapGuard.
    from: 'def CMapGuard (c : CState) (domain : DomainId) (page : PageId) : Prop :=\n  isActive (c.domains domain) = true ∧ c.pages page = .free',
    to: 'def CMapGuard (c : CState) (domain : DomainId) (page : PageId) : Prop :=\n  c.pages page = .free',
  },
  {
    name: 'M5-map-occupied-page',
    // Let mapping accept a page that is not free.
    from: 'def CMapGuard (c : CState) (domain : DomainId) (page : PageId) : Prop :=\n  isActive (c.domains domain) = true ∧ c.pages page = .free',
    to: 'def CMapGuard (c : CState) (domain : DomainId) (page : PageId) : Prop :=\n  isActive (c.domains domain) = true',
  },
  {
    name: 'M6-correspondence-drops-pages',
    // Break R_C by dropping the page-map field correspondence.
    from: '  c.pages = s.pages ∧\n  c.threads = s.threads ∧',
    to: '  c.threads = s.threads ∧',
  },
  {
    name: 'M7-correspondence-drops-budget',
    // Break R_C by dropping the credit field correspondence.
    from: '  c.budget = s.credit ∧\n  c.pages = s.pages ∧',
    to: '  c.pages = s.pages ∧',
  },
  {
    name: 'M8-destroy-keeps-slots',
    // Destruction must clear slots owned by the domain.
    from: '    hdr := fun slot => clearDomainSlot domain (c.hdr slot)',
    to: '    hdr := c.hdr',
  },
  {
    name: 'M9-admit-non-absent',
    // Admission must refuse an active or dead domain.
    from: '  | _ => (c, false)\n\ntheorem cadmit_step_simulates',
    to: '  | _ => ({ c with domains := update c.domains domain .dead }, true)\n\ntheorem cadmit_step_simulates',
  },
  {
    name: 'M10-switch-drop-binding-guard',
    from: 'def CSwitchGuard (c : CState) (thread : ThreadId) (domain : DomainId) : Prop :=\n  c.threads thread = some domain ∧ isActive (c.domains domain) = true',
    to: 'def CSwitchGuard (c : CState) (thread : ThreadId) (domain : DomainId) : Prop :=\n  True',
  },
  {
    name: 'M11-switch-drop-active-guard',
    from: 'def CSwitchGuard (c : CState) (thread : ThreadId) (domain : DomainId) : Prop :=\n  c.threads thread = some domain ∧ isActive (c.domains domain) = true',
    to: 'def CSwitchGuard (c : CState) (thread : ThreadId) (domain : DomainId) : Prop :=\n  c.threads thread = some domain',
  },
  {
    name: 'M12-syscall-enter-from-kernel',
    from: '  | .kernel => (c, false)\n\ntheorem csyscallEnter_step_simulates',
    to: '  | .kernel => ({ c with ctx := .kernel }, true)\n\ntheorem csyscallEnter_step_simulates',
  },
  {
    name: 'M13-correspondence-drops-domains',
    from: '  c.domains = s.domains ∧\n  c.ctx = s.context',
    to: '  c.ctx = s.context',
  },
  {
    name: 'M14-destroy-keeps-context',
    from: '    ctx := clearDomainContext c.ctx domain }',
    to: '    ctx := c.ctx }',
  },
];

function compile(text) {
  fs.writeFileSync(TMP, text);
  try {
    // Spawn directly: no cmd.exe, so this also works in a minimal Windows
    // environment where the inherited environment block would exceed 32 KB.
    const result = spawnSync('lake', ['env', 'lean', '-R', 'src', TMP], {
      encoding: 'utf8',
    });
    const out = (result.stdout || '') + (result.stderr || '');
    return { ok: result.status === 0, out };
  } catch (e) {
    return { ok: false, out: String(e) };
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
