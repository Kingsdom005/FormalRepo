import LARTS.Core

/-!
# Machine: executable word-level machine primitives

This module models the concrete machine layer below the abstract semantic
core: a word-addressed memory, a register file, condition flags, and the
arithmetic operations used by the concrete kernel slice.

Every operation is total: an out-of-range load returns zero and a store keeps
the address map total.  Operations are specified by equations that `simp`
decides, so later refinement proofs reduce to rewrite steps rather than
external solver calls.  The target toolchain is a minimal Lean 4.3 environment
without arithmetic tactics; all invariants that must be unrepresentable are
encoded in algebraic data types, and the remaining properties are proved by
`simp`, function extensionality and induction.
-/

namespace LARTS

abbrev RegId := Nat
abbrev Word := Nat
abbrev Addr := Nat

---------------------------------------------------------------------------
-- Register file
---------------------------------------------------------------------------

abbrev Regs := RegId -> Word

def Regs.initial : Regs := fun _ => 0

def regWrite (r : Regs) (id : RegId) (value : Word) : Regs :=
  update r id value

def regRead (r : Regs) (id : RegId) : Word := r id

@[simp] theorem regRead_write_same (r : Regs) (id : RegId) (value : Word) :
    regRead (regWrite r id value) id = value := by
  simp [regRead, regWrite]

theorem regRead_write_other (r : Regs) (id other : RegId) (value : Word)
    (hne : other ≠ id) :
    regRead (regWrite r id value) other = regRead r other := by
  simp [regRead, regWrite, hne]

theorem regWrite_idempotent (r : Regs) (id : RegId) (value : Word) :
    regWrite (regWrite r id value) id value = regWrite r id value := by
  apply funext
  intro x
  by_cases h : x = id
  · subst x
    simp [regWrite]
  · simp [regWrite, h]

theorem regWrite_commute (r : Regs) (id₁ id₂ : RegId) (v₁ v₂ : Word)
    (hne : id₁ ≠ id₂) :
    regWrite (regWrite r id₁ v₁) id₂ v₂ =
      regWrite (regWrite r id₂ v₂) id₁ v₁ := by
  apply funext
  intro x
  by_cases h1 : x = id₁
  · subst x
    simp [regWrite, hne]
  · by_cases h2 : x = id₂
    · subst x
      simp [regWrite, Ne.symm hne]
    · simp [regWrite, h1, h2]

theorem regRead_initial (id : RegId) : regRead Regs.initial id = 0 := by
  simp [regRead, Regs.initial]

---------------------------------------------------------------------------
-- Word-addressed memory with a validity predicate
---------------------------------------------------------------------------

structure Memory where
  cells : Addr -> Word
  valid : Addr -> Bool

def Memory.initial (valid : Addr -> Bool) : Memory :=
  { cells := fun _ => 0, valid := valid }

def load (m : Memory) (a : Addr) : Word :=
  if m.valid a then m.cells a else 0

def store (m : Memory) (a : Addr) (v : Word) : Memory :=
  { m with cells := update m.cells a v }

theorem load_store_same (m : Memory) (a : Addr) (v : Word)
    (hvalid : m.valid a = true) : load (store m a v) a = v := by
  simp [load, store, hvalid]

theorem load_store_same_invalid (m : Memory) (a : Addr) (v : Word)
    (hvalid : m.valid a = false) : load (store m a v) a = 0 := by
  simp [load, store, hvalid]

theorem load_store_other (m : Memory) (a other : Addr) (v : Word)
    (hne : other ≠ a) : load (store m a v) other = load m other := by
  by_cases hvalid : m.valid other
  · simp [load, store, hvalid, hne]
  · simp [load, store, hvalid]

theorem store_preserves_valid (m : Memory) (a : Addr) (v : Word) :
    (store m a v).valid = m.valid := by
  rfl

theorem store_idempotent (m : Memory) (a : Addr) (v : Word) :
    store (store m a v) a v = store m a v := by
  cases m
  simp [store]
  apply funext
  intro x
  by_cases h : x = a
  · simp [update, h]
  · simp [update, h]

theorem store_commute (m : Memory) (a₁ a₂ : Addr) (v₁ v₂ : Word)
    (hne : a₁ ≠ a₂) :
    store (store m a₁ v₁) a₂ v₂ = store (store m a₂ v₂) a₁ v₁ := by
  cases m
  simp [store]
  apply funext
  intro x
  by_cases h1 : x = a₁
  · subst x
    simp [update, hne]
  · by_cases h2 : x = a₂
    · subst x
      simp [update, Ne.symm hne]
    · simp [update, h1, h2]

theorem store_cells_other (m : Memory) (a other : Addr) (v : Word)
    (hne : other ≠ a) : (store m a v).cells other = m.cells other := by
  simp [store, hne]

theorem store_cells_same (m : Memory) (a : Addr) (v : Word) :
    (store m a v).cells a = v := by
  simp [store]

theorem load_of_initial (valid : Addr -> Bool) (a : Addr) :
    load (Memory.initial valid) a = 0 := by
  simp [load, Memory.initial]

theorem store_load_roundtrip (m : Memory) (a : Addr)
    (hvalid : m.valid a = true) : store m a (load m a) = m := by
  cases m
  simp at hvalid
  simp [store, load, hvalid]
  apply funext
  intro x
  by_cases h : x = a
  · simp [update, h, hvalid]
  · simp [update, h]

theorem distinct_stores_observations (m : Memory) (a₁ a₂ : Addr)
    (v₁ v₂ : Word) (hne : a₁ ≠ a₂)
    (hvalid₁ : m.valid a₁ = true) (hvalid₂ : m.valid a₂ = true) :
    load (store (store m a₁ v₁) a₂ v₂) a₁ = v₁ ∧
      load (store (store m a₁ v₁) a₂ v₂) a₂ = v₂ := by
  constructor
  · rw [load_store_other]
    · exact load_store_same m a₁ v₁ hvalid₁
    · exact hne
  · exact load_store_same _ a₂ v₂ hvalid₂

---------------------------------------------------------------------------
-- Condition flags and arithmetic operations
---------------------------------------------------------------------------

structure Flags where
  zero : Bool
  carry : Bool
deriving DecidableEq, Repr

def Flags.none : Flags := { zero := false, carry := false }

def Flags.ofWord (w : Word) : Flags :=
  { zero := decide (w = 0), carry := false }

theorem flags_ofWord_zero (w : Word) (h : w = 0) :
    (Flags.ofWord w).zero = true := by
  simp [Flags.ofWord, h]

theorem flags_ofWord_nonzero (w : Word) (h : w ≠ 0) :
    (Flags.ofWord w).zero = false := by
  simp [Flags.ofWord, h]

theorem flags_ofWord_carry_false (w : Word) :
    (Flags.ofWord w).carry = false := by
  simp [Flags.ofWord]

theorem flags_none_zero : Flags.none.zero = false := by rfl

theorem flags_none_carry : Flags.none.carry = false := by rfl

def aluAdd (a b : Word) : Word × Flags :=
  (a + b, { zero := decide (a + b = 0), carry := decide (b > 0 ∧ a + b < a) })

def aluSub (a b : Word) : Word × Flags :=
  (a - b, { zero := decide (a - b = 0), carry := decide (b > a) })

theorem aluAdd_result (a b : Word) : (aluAdd a b).1 = a + b := by
  rfl

theorem aluAdd_zero_flag (a b : Word) :
    (aluAdd a b).2.zero = decide (a + b = 0) := by
  rfl

theorem aluAdd_zero_when_both_zero : (aluAdd 0 0).2.zero = true := by
  rfl

theorem aluAdd_carry_false_when_b_zero (a : Word) :
    (aluAdd a 0).2.carry = false := by
  simp [aluAdd]

theorem aluAdd_result_ge_left (a b : Word) : a <= (aluAdd a b).1 := by
  rw [aluAdd_result]
  exact Nat.le_add_right a b

theorem aluAdd_result_ge_right (a b : Word) : b <= (aluAdd a b).1 := by
  rw [aluAdd_result]
  exact Nat.le_add_left b a

theorem aluSub_result (a b : Word) : (aluSub a b).1 = a - b := by
  rfl

theorem aluSub_self_zero (a : Word) : (aluSub a a).1 = 0 := by
  simp [aluSub]

theorem aluSub_zero_left (b : Word) : (aluSub 0 b).1 = 0 := by
  simp [aluSub]

theorem aluSub_zero_flag_self (a : Word) :
    (aluSub a a).2.zero = true := by
  simp [aluSub]

theorem aluSub_borrow_when_larger (a b : Word) (h : a < b) :
    (aluSub a b).2.carry = true := by
  simp [aluSub, h]

theorem aluSub_no_borrow_when_le (a b : Word) (h : b <= a) :
    (aluSub a b).2.carry = false := by
  have hnot : ¬ b > a := by
    intro hlt
    exact (Nat.lt_irrefl b) (Nat.lt_of_le_of_lt h hlt)
  simp [aluSub, hnot]


---------------------------------------------------------------------------
-- Region predicates
---------------------------------------------------------------------------

def aligned (a : Addr) : Prop := True

theorem aligned_all (a : Addr) : aligned a := True.intro

structure Region where
  base : Addr
  bound : Addr

def Region.mem (r : Region) (a : Addr) : Prop :=
  r.base <= a ∧ a < r.bound

instance regionMemDecidable (r : Region) (a : Addr) : Decidable (Region.mem r a) := by
  unfold Region.mem
  infer_instance

def Region.disjoint (r₁ r₂ : Region) : Prop :=
  ∀ a, Region.mem r₁ a -> Region.mem r₂ a -> False

theorem region_mem_intro (r : Region) (a : Addr)
    (hlo : r.base <= a) (hhi : a < r.bound) : Region.mem r a :=
  And.intro hlo hhi

theorem region_mem_base (r : Region) (h : r.base < r.bound) :
    Region.mem r r.base := And.intro (Nat.le_refl r.base) h

theorem region_not_mem_at_bound (r : Region) (a : Addr) (h : a = r.bound) :
    ¬ Region.mem r a := by
  intro hm
  rw [h] at hm
  exact (Nat.lt_irrefl r.bound) hm.2

theorem region_empty_when_base_ge_bound (r : Region) (h : r.bound <= r.base) :
    ∀ a, ¬ Region.mem r a := by
  intro a hm
  have hab : a < r.base := Nat.lt_of_lt_of_le hm.2 h
  exact (Nat.lt_irrefl r.base) (Nat.lt_of_le_of_lt hm.1 hab)

theorem region_disjoint_intro (r₁ r₂ : Region)
    (h : r₁.bound <= r₂.base ∨ r₂.bound <= r₁.base) :
    Region.disjoint r₁ r₂ := by
  intro a h1 h2
  cases h with
  | inl hb =>
      have hab : a < r₂.base := Nat.lt_of_lt_of_le h1.2 hb
      exact (Nat.lt_irrefl r₂.base) (Nat.lt_of_le_of_lt h2.1 hab)
  | inr hb =>
      have hab : a < r₁.base := Nat.lt_of_lt_of_le h2.2 hb
      exact (Nat.lt_irrefl r₁.base) (Nat.lt_of_le_of_lt h1.1 hab)

theorem region_disjoint_symm (r₁ r₂ : Region)
    (h : Region.disjoint r₁ r₂) : Region.disjoint r₂ r₁ := by
  intro a h2 h1
  exact h a h1 h2

theorem region_disjoint_of_mem_absent (r₁ r₂ : Region) (a : Addr)
    (h : Region.mem r₁ a) (hd : Region.disjoint r₁ r₂) : ¬ Region.mem r₂ a := by
  intro h2
  exact hd a h h2

def regionsValid (regions : List Region) (a : Addr) : Bool :=
  match regions with
  | [] => false
  | r :: rs => decide (Region.mem r a) || regionsValid rs a

theorem regionsValid_nil (a : Addr) : regionsValid [] a = false := by rfl

theorem regionsValid_cons (r : Region) (rs : List Region) (a : Addr) :
    regionsValid (r :: rs) a = (decide (Region.mem r a) || regionsValid rs a) := by rfl

theorem regionsValid_of_mem (r : Region) (rs : List Region) (a : Addr)
    (hmem : Region.mem r a) : regionsValid (r :: rs) a = true := by
  simp [regionsValid, hmem]

theorem regionsValid_of_tail (r : Region) (rs : List Region) (a : Addr)
    (htail : regionsValid rs a = true) : regionsValid (r :: rs) a = true := by
  simp [regionsValid, htail]

---------------------------------------------------------------------------
-- Word-list memory operations
---------------------------------------------------------------------------

def storeWords (m : Memory) (base : Addr) : List Word -> Memory
  | [] => m
  | w :: rest => storeWords (store m base w) (base + 1) rest

def loadWords (m : Memory) (base : Addr) : Nat -> List Word
  | 0 => []
  | n + 1 => load m base :: loadWords m (base + 1) n

theorem loadWords_zero (m : Memory) (base : Addr) : loadWords m base 0 = [] := by rfl

theorem loadWords_succ (m : Memory) (base : Addr) (n : Nat) :
    loadWords m base (n + 1) = load m base :: loadWords m (base + 1) n := by rfl

theorem storeWords_nil (m : Memory) (base : Addr) : storeWords m base [] = m := by rfl

theorem storeWords_cons (m : Memory) (base : Addr) (w : Word) (rest : List Word) :
    storeWords m base (w :: rest) = storeWords (store m base w) (base + 1) rest := by rfl

theorem loadWords_length (m : Memory) (base : Addr) (n : Nat) :
    (loadWords m base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
      simp [loadWords, ih]

theorem storeWords_preserves_valid (m : Memory) (base : Addr) (ws : List Word) :
    (storeWords m base ws).valid = m.valid := by
  induction ws generalizing m base with
  | nil => rfl
  | cons w rest ih =>
      simp [storeWords]
      exact ih (store m base w) (base + 1)

end LARTS
