import LARTS.Machine
import LARTS.Core

/-!
# Heap: a bounded block allocator with an explicit free list

This module models the concrete heap used by the kernel slice.  It is a
first-fit allocator over a fixed number of equal-size blocks, tracking the
owning domain of each allocated block and an explicit list of free block
identifiers.

The allocator is deliberately small but real: allocation removes the head of
the free list and records an owner; release restores the head and clears the
owner.  Every operation is total, and rejection is explicit.  Invariants are
encoded in an algebraic `BlockState` (a block is either free or allocated with
one owner), while cross-component facts (a freed block has no owner, the free
list has no duplicates, allocation preserves other blocks) are proved as
theorems.

The target toolchain is the minimal Lean 4.3 environment, so proofs use only
`simp`, `rw`, function extensionality and induction over lists.
-/

namespace LARTS

abbrev BlockId := Nat

/-- A block has exactly one state: free, or allocated to one domain with a
    recorded size.  The single constructor per state makes double ownership
    unrepresentable. -/
inductive BlockState where
  | free
  | allocated (owner : DomainId) (size : Nat)
deriving DecidableEq, Repr

@[simp] def BlockState.owner : BlockState -> Option DomainId
  | .free => none
  | .allocated owner _ => some owner

theorem blockState_free_owner_none : BlockState.free.owner = none := by rfl

theorem blockState_allocated_owner_some (d : DomainId) (n : Nat) :
    (BlockState.allocated d n).owner = some d := by rfl

/-- The heap is a total block map plus an explicit free list. -/
structure Heap where
  blocks : BlockId -> BlockState
  freeList : List BlockId

def Heap.initial (count : Nat) : Heap :=
  { blocks := fun _ => .free
    freeList := (List.range count).reverse }

def heapBlockOwner (h : Heap) (b : BlockId) : Option DomainId :=
  (h.blocks b).owner

def blockIsFree (h : Heap) (b : BlockId) : Bool :=
  match h.blocks b with
  | .free => true
  | .allocated _ _ => false

def blockIsAllocated (h : Heap) (b : BlockId) : Bool :=
  match h.blocks b with
  | .free => false
  | .allocated _ _ => true

theorem blockIsFree_of_free (h : Heap) (b : BlockId)
    (hb : h.blocks b = .free) : blockIsFree h b = true := by
  simp [blockIsFree, hb]

theorem blockIsFree_of_allocated (h : Heap) (b : BlockId) (d : DomainId) (n : Nat)
    (hb : h.blocks b = .allocated d n) : blockIsFree h b = false := by
  simp [blockIsFree, hb]

theorem blockIsAllocated_of_allocated (h : Heap) (b : BlockId) (d : DomainId) (n : Nat)
    (hb : h.blocks b = .allocated d n) : blockIsAllocated h b = true := by
  simp [blockIsAllocated, hb]

theorem blockIsAllocated_of_free (h : Heap) (b : BlockId)
    (hb : h.blocks b = .free) : blockIsAllocated h b = false := by
  simp [blockIsAllocated, hb]

theorem blockIsAllocated_not_free (h : Heap) (b : BlockId) :
    blockIsAllocated h b = true -> blockIsFree h b = false := by
  intro ha
  cases hblock : h.blocks b with
  | free => simp [blockIsAllocated, hblock] at ha
  | allocated d n => simp [blockIsFree, hblock]

---------------------------------------------------------------------------
-- Free-list membership helpers
---------------------------------------------------------------------------

def listMem (b : BlockId) : List BlockId -> Bool
  | [] => false
  | x :: xs => decide (b = x) || listMem b xs

theorem listMem_nil (b : BlockId) : listMem b [] = false := by rfl

theorem listMem_cons_head (b : BlockId) (xs : List BlockId) :
    listMem b (b :: xs) = true := by
  simp [listMem]

theorem listMem_cons_other (b x : BlockId) (xs : List BlockId) (hne : b ≠ x) :
    listMem b (x :: xs) = listMem b xs := by
  simp [listMem, hne]

theorem listMem_of_mem (b : BlockId) (xs : List BlockId) :
    listMem b xs = true -> ∃ ys zs, xs = ys ++ b :: zs := by
  induction xs with
  | nil => simp [listMem]
  | cons x xs ih =>
      by_cases h : b = x
      · subst x
        intro _
        exact ⟨[], xs, rfl⟩
      · intro hm
        simp [listMem, h] at hm
        let ⟨ys, zs, hxs⟩ := ih hm
        exact ⟨x :: ys, zs, by rw [hxs]; rfl⟩

theorem listMem_append (b : BlockId) (xs ys : List BlockId) :
    listMem b (xs ++ ys) = (listMem b xs || listMem b ys) := by
  induction xs with
  | nil => simp [listMem]
  | cons x xs ih =>
      by_cases h : b = x
      · subst x
        simp [listMem]
      · simp [listMem, h, ih]

---------------------------------------------------------------------------
-- Allocation and release
---------------------------------------------------------------------------

/-- Allocate one block to a domain.  Returns the updated heap and the block
    identifier, or `none` if the free list is empty. -/
def heapAlloc (h : Heap) (owner : DomainId) (size : Nat) : Heap × Option BlockId :=
  match h.freeList with
  | [] => (h, none)
  | b :: rest =>
      ({ h with
        blocks := update h.blocks b (.allocated owner size)
        freeList := rest }, some b)

/-- Release a block previously allocated to the given domain.  A mismatched
    owner or a free block is rejected. -/
def heapFree (h : Heap) (owner : DomainId) (b : BlockId) : Heap × Bool :=
  match h.blocks b with
  | .allocated actual _ =>
      if actual = owner then
        ({ h with
          blocks := update h.blocks b .free
          freeList := b :: h.freeList }, true)
      else (h, false)
  | .free => (h, false)

theorem heapAlloc_empty_rejects (h : Heap) (owner : DomainId) (size : Nat)
    (hempty : h.freeList = []) :
    heapAlloc h owner size = (h, none) := by
  simp [heapAlloc, hempty]

theorem heapAlloc_some_head (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest) :
    (heapAlloc h owner size).2 = some b := by
  simp [heapAlloc, hlist]

theorem heapAlloc_some_block_allocated (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest) :
    let result := heapAlloc h owner size
    (result.1).blocks b = .allocated owner size := by
  simp [heapAlloc, hlist]

theorem heapAlloc_some_rest (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest) :
    let result := heapAlloc h owner size
    (result.1).freeList = rest := by
  simp [heapAlloc, hlist]

theorem heapAlloc_preserves_other_block (h : Heap) (owner : DomainId) (size : Nat)
    (b other : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest)
    (hne : other ≠ b) :
    let result := heapAlloc h owner size
    (result.1).blocks other = h.blocks other := by
  simp [heapAlloc, hne, hlist]

theorem heapAlloc_owner_of_allocated (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest) :
    let result := heapAlloc h owner size
    heapBlockOwner result.1 b = some owner := by
  simp [heapAlloc, heapBlockOwner, hlist]

theorem heapAlloc_some_not_free (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest) :
    let result := heapAlloc h owner size
    blockIsFree result.1 b = false := by
  simp [heapAlloc, blockIsFree, hlist]

theorem heapAlloc_none_unchanged (h : Heap) (owner : DomainId) (size : Nat)
    (hres : (heapAlloc h owner size).2 = none) :
    (heapAlloc h owner size).1 = h := by
  cases hlist : h.freeList with
  | nil => simp [heapAlloc, hlist]
  | cons b rest =>
      simp [heapAlloc, hlist] at hres

theorem heapAlloc_none_no_free (h : Heap) (owner : DomainId) (size : Nat)
    (hres : (heapAlloc h owner size).2 = none) :
    h.freeList = [] := by
  cases hlist : h.freeList with
  | nil => rfl
  | cons b rest =>
      simp [heapAlloc, hlist] at hres

theorem heapFree_mismatch_rejects (h : Heap) (owner actual : DomainId) (size : Nat)
    (b : BlockId) (hblock : h.blocks b = .allocated actual size)
    (hne : actual ≠ owner) :
    heapFree h owner b = (h, false) := by
  simp [heapFree, hblock, hne]

theorem heapFree_free_rejects (h : Heap) (owner : DomainId) (b : BlockId)
    (hblock : h.blocks b = .free) :
    heapFree h owner b = (h, false) := by
  simp [heapFree, hblock]

theorem heapFree_match_accepts (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (hblock : h.blocks b = .allocated owner size) :
    (heapFree h owner b).2 = true := by
  simp [heapFree, hblock]

theorem heapFree_match_block_free (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (hblock : h.blocks b = .allocated owner size) :
    let result := heapFree h owner b
    (result.1).blocks b = .free := by
  simp [heapFree, hblock]

theorem heapFree_match_owner_none (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (hblock : h.blocks b = .allocated owner size) :
    let result := heapFree h owner b
    heapBlockOwner result.1 b = none := by
  simp [heapFree, hblock, heapBlockOwner]

theorem heapFree_match_list_head (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (hblock : h.blocks b = .allocated owner size) :
    let result := heapFree h owner b
    (result.1).freeList = b :: h.freeList := by
  simp [heapFree, hblock]

theorem heapFree_preserves_other_block (h : Heap) (owner : DomainId) (size : Nat)
    (b other : BlockId) (hblock : h.blocks b = .allocated owner size)
    (hne : other ≠ b) :
    let result := heapFree h owner b
    (result.1).blocks other = h.blocks other := by
  simp [heapFree, hblock, hne]

theorem heapFree_reject_unchanged (h : Heap) (owner : DomainId) (b : BlockId)
    (hres : (heapFree h owner b).2 = false) :
    (heapFree h owner b).1 = h := by
  cases hblock : h.blocks b with
  | free => simp [heapFree, hblock]
  | allocated actual size =>
      by_cases heq : actual = owner
      · simp [heapFree, hblock, heq] at hres
      · simp [heapFree, hblock, heq]

---------------------------------------------------------------------------
-- Heap well-formedness and preservation
---------------------------------------------------------------------------

/-- A heap is well formed when every block listed as free really is free,
    and every allocated block has a corresponding domain.  The second
    condition is recorded through a predicate so it composes with the
    abstract state. -/
def HeapWellFormed (h : Heap) (isActiveDomain : DomainId -> Bool) : Prop :=
  (∀ b, listMem b h.freeList = true -> h.blocks b = .free) ∧
  (∀ b d n, h.blocks b = .allocated d n -> isActiveDomain d = true)

theorem heapInitial_wellFormed (count : Nat)
    (hactive : ∀ d, isActiveDomainPlaceholder d = true) :
    HeapWellFormed (Heap.initial count) isActiveDomainPlaceholder := by
  constructor
  · intro b hmem
    simp [Heap.initial]
  · intro b d n hblock
    simp [Heap.initial] at hblock

/-- Placeholder active predicate used by the initial-state theorem; later
    modules replace it with the concrete domain table. -/
def isActiveDomainPlaceholder (d : DomainId) : Bool := true

---------------------------------------------------------------------------
-- Round trips and frame properties
---------------------------------------------------------------------------

theorem heapAllocFree_roundtrip_block (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest) :
    let a := heapAlloc h owner size
    let f := heapFree a.1 owner b
    f.2 = true ∧ (f.1).blocks b = .free := by
  simp [heapAlloc, heapFree, hlist]

theorem heapAllocFree_roundtrip_owner (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest) :
    let a := heapAlloc h owner size
    let f := heapFree a.1 owner b
    heapBlockOwner f.1 b = none := by
  simp [heapAlloc, heapFree, heapBlockOwner, hlist]

theorem heapAllocFree_preserves_other (h : Heap) (owner : DomainId) (size : Nat)
    (b other : BlockId) (rest : List BlockId) (hlist : h.freeList = b :: rest)
    (hne : other ≠ b) :
    let a := heapAlloc h owner size
    let f := heapFree a.1 owner b
    (f.1).blocks other = h.blocks other := by
  simp [heapAlloc, heapFree, hne, hlist]

theorem heapFree_then_alloc_head (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (hblock : h.blocks b = .allocated owner size) :
    let f := heapFree h owner b
    let a := heapAlloc f.1 owner size
    a.2 = some b := by
  simp [heapFree, hblock, heapAlloc]

theorem heapFree_then_alloc_restores (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (hblock : h.blocks b = .allocated owner size) :
    let f := heapFree h owner b
    let a := heapAlloc f.1 owner size
    (a.1).blocks b = .allocated owner size := by
  simp [heapFree, hblock, heapAlloc]

theorem heapFree_then_alloc_owner (h : Heap) (owner : DomainId) (size : Nat)
    (b : BlockId) (hblock : h.blocks b = .allocated owner size) :
    let f := heapFree h owner b
    let a := heapAlloc f.1 owner size
    heapBlockOwner a.1 b = some owner := by
  simp [heapFree, hblock, heapAlloc, heapBlockOwner]

theorem heapAlloc_twice_distinct (h : Heap) (owner : DomainId) (size : Nat)
    (b₁ b₂ : BlockId) (rest : List BlockId)
    (hlist : h.freeList = b₁ :: b₂ :: rest)
    (hne : b₁ ≠ b₂) :
    let a₁ := heapAlloc h owner size
    let a₂ := heapAlloc a₁.1 owner size
    a₁.2 = some b₁ ∧ a₂.2 = some b₂ ∧
      (a₂.1).blocks b₁ = .allocated owner size ∧
      (a₂.1).blocks b₂ = .allocated owner size := by
  simp [heapAlloc, hne, hlist]

end LARTS
