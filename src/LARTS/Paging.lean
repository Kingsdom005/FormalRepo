import LARTS.Machine
import LARTS.Core

/-!
# Paging: page tables, permissions and address-space isolation

This module models the concrete page-table layer used by the kernel slice.
A page-table entry is an algebraic value carrying a permission mode and an
owner domain, so an entry is always in exactly one_access state.  Mapping,
unmapping and protection changes are executable functions with explicit
rejection; the isolation theorem shows that a user access to a page owned by
another domain is false by construction.

The module also models context save and restore: a `CpuContext` carries a
register file and a memory reference, and switching saves the outgoing
context and installs the incoming one.  Round-trip and frame theorems are
proved.

All proofs use only `simp`, `rw`, function extensionality and case analysis,
matching the minimal Lean 4.3 environment.
-/

namespace LARTS

---------------------------------------------------------------------------
-- Page table entries
---------------------------------------------------------------------------

/-- Access mode: user and kernel are disjoint, so a page cannot be both. -/
inductive AccessMode where
  | userReadOnly
  | userReadWrite
  | kernelOnly
deriving DecidableEq, Repr

def AccessMode.userAccessible : AccessMode -> Bool
  | .userReadOnly => true
  | .userReadWrite => true
  | .kernelOnly => false

theorem userReadOnly_accessible : AccessMode.userAccessible .userReadOnly = true := by rfl
theorem userReadWrite_accessible : AccessMode.userAccessible .userReadWrite = true := by rfl
theorem kernelOnly_not_accessible : AccessMode.userAccessible .kernelOnly = false := by simp [AccessMode.userAccessible]

/-- A page-table entry is either absent, or present with one mode and one
    owner.  The single constructor per state makes ambiguous ownership
    unrepresentable. -/
inductive PTE where
  | absent
  | present (mode : AccessMode) (owner : DomainId)
deriving DecidableEq, Repr

def PTE.owner : PTE -> Option DomainId
  | .absent => none
  | .present _ owner => some owner

def PTE.mode : PTE -> Option AccessMode
  | .absent => none
  | .present mode _ => some mode

def PTE.userAccessible (e : PTE) (domain : DomainId) : Bool :=
  match e with
  | .absent => false
  | .present mode owner =>
      decide (owner = domain) && AccessMode.userAccessible mode

@[simp] theorem pte_absent_owner_none : PTE.absent.owner = none := by rfl
@[simp] theorem pte_present_owner_some (m : AccessMode) (d : DomainId) :
    (PTE.present m d).owner = some d := by rfl

theorem pte_absent_not_accessible (d : DomainId) :
    PTE.userAccessible .absent d = false := by rfl

theorem pte_kernel_not_accessible (d : DomainId) :
    PTE.userAccessible (.present .kernelOnly d) d = false := by
  simp [PTE.userAccessible, AccessMode.userAccessible]

theorem pte_user_accessible_owner (m : AccessMode) (d : DomainId)
    (hm : AccessMode.userAccessible m = true) :
    PTE.userAccessible (.present m d) d = true := by
  simp [PTE.userAccessible, hm]

theorem pte_user_not_accessible_other (m : AccessMode) (d other : DomainId)
    (hne : other ≠ d) :
    PTE.userAccessible (.present m d) other = false := by
  simp [PTE.userAccessible, Ne.symm hne, hne]

---------------------------------------------------------------------------
-- Page table operations
---------------------------------------------------------------------------

abbrev PageTable := PageId -> PTE

def PageTable.initial : PageTable := fun _ => .absent

def ptLookup (pt : PageTable) (p : PageId) : PTE := pt p

def ptMap (pt : PageTable) (p : PageId) (m : AccessMode) (d : DomainId) : PageTable :=
  update pt p (.present m d)

def ptUnmap (pt : PageTable) (p : PageId) : PageTable :=
  update pt p .absent

def ptProtect (pt : PageTable) (p : PageId) (m : AccessMode) : PageTable × Bool :=
  match pt p with
  | .absent => (pt, false)
  | .present _ d => (update pt p (.present m d), true)

theorem ptLookup_initial (p : PageId) : ptLookup PageTable.initial p = .absent := by rfl

theorem ptMap_lookup_same (pt : PageTable) (p : PageId) (m : AccessMode) (d : DomainId) :
    ptLookup (ptMap pt p m d) p = .present m d := by
  simp [ptLookup, ptMap]

theorem ptMap_lookup_other (pt : PageTable) (p other : PageId) (m : AccessMode) (d : DomainId)
    (hne : other ≠ p) : ptLookup (ptMap pt p m d) other = ptLookup pt other := by
  simp [ptLookup, ptMap, hne]

theorem ptUnmap_lookup_same (pt : PageTable) (p : PageId) :
    ptLookup (ptUnmap pt p) p = .absent := by
  simp [ptLookup, ptUnmap]

theorem ptUnmap_lookup_other (pt : PageTable) (p other : PageId)
    (hne : other ≠ p) : ptLookup (ptUnmap pt p) other = ptLookup pt other := by
  simp [ptLookup, ptUnmap, hne]

theorem ptMap_owner (pt : PageTable) (p : PageId) (m : AccessMode) (d : DomainId) :
    (ptLookup (ptMap pt p m d) p).owner = some d := by
  simp [ptLookup, ptMap]

theorem ptUnmap_owner_none (pt : PageTable) (p : PageId) :
    (ptLookup (ptUnmap pt p) p).owner = none := by
  simp [ptLookup, ptUnmap]

theorem ptMap_isUserPage (pt : PageTable) (p : PageId) (d : DomainId)
    (m : AccessMode) (hm : AccessMode.userAccessible m = true) :
    PTE.userAccessible (ptLookup (ptMap pt p m d) p) d = true := by
  simp [ptLookup, ptMap, PTE.userAccessible, hm]

theorem ptMap_isolation (pt : PageTable) (p : PageId) (d other : DomainId)
    (m : AccessMode) (hne : other ≠ d) :
    PTE.userAccessible (ptLookup (ptMap pt p m d) p) other = false := by
  simp [ptLookup, ptMap, PTE.userAccessible, Ne.symm hne, hne]

theorem ptMap_kernel_only_inaccessible (pt : PageTable) (p : PageId) (d : DomainId) :
    PTE.userAccessible (ptLookup (ptMap pt p .kernelOnly d) p) d = false := by
  simp [ptLookup, ptMap, PTE.userAccessible, AccessMode.userAccessible]

theorem ptMap_idempotent (pt : PageTable) (p : PageId) (m : AccessMode) (d : DomainId) :
    ptMap (ptMap pt p m d) p m d = ptMap pt p m d := by
  apply funext
  intro x
  by_cases h : x = p
  · simp [ptMap, h]
  · simp [ptMap, h]

theorem ptMap_commute (pt : PageTable) (p₁ p₂ : PageId)
    (m₁ m₂ : AccessMode) (d₁ d₂ : DomainId) (hne : p₁ ≠ p₂) :
    ptMap (ptMap pt p₁ m₁ d₁) p₂ m₂ d₂ = ptMap (ptMap pt p₂ m₂ d₂) p₁ m₁ d₁ := by
  apply funext
  intro x
  by_cases h1 : x = p₁
  · subst x
    simp [ptMap, hne]
  · by_cases h2 : x = p₂
    · subst x
      simp [ptMap, Ne.symm hne]
    · simp [ptMap, h1, h2]

theorem ptUnmap_idempotent (pt : PageTable) (p : PageId) :
    ptUnmap (ptUnmap pt p) p = ptUnmap pt p := by
  apply funext
  intro x
  by_cases h : x = p
  · simp [ptUnmap, h]
  · simp [ptUnmap, h]

theorem ptMapUnmap_roundtrip (pt : PageTable) (p : PageId) (m : AccessMode) (d : DomainId) :
    ptLookup (ptUnmap (ptMap pt p m d) p) p = .absent := by
  simp [ptLookup, ptUnmap, ptMap]

theorem ptUnmapMap_roundtrip (pt : PageTable) (p : PageId) (m : AccessMode) (d : DomainId) :
    ptLookup (ptMap (ptUnmap pt p) p m d) p = .present m d := by
  simp [ptLookup, ptUnmap, ptMap]

theorem ptProtect_absent_rejects (pt : PageTable) (p : PageId) (m : AccessMode)
    (habs : pt p = .absent) : ptProtect pt p m = (pt, false) := by
  simp [ptProtect, habs]

theorem ptProtect_present_accepts (pt : PageTable) (p : PageId) (m old : AccessMode)
    (d : DomainId) (hp : pt p = .present old d) : (ptProtect pt p m).2 = true := by
  simp [ptProtect, hp]

theorem ptProtect_preserves_owner (pt : PageTable) (p : PageId) (m old : AccessMode)
    (d : DomainId) (hp : pt p = .present old d) :
    let result := ptProtect pt p m
    (result.1 p).owner = some d := by
  simp [ptProtect, hp]

theorem ptProtect_changes_mode (pt : PageTable) (p : PageId) (m old : AccessMode)
    (d : DomainId) (hp : pt p = .present old d) :
    let result := ptProtect pt p m
    result.1 p = .present m d := by
  simp [ptProtect, hp]

theorem ptProtect_reject_unchanged (pt : PageTable) (p : PageId) (m : AccessMode)
    (hres : (ptProtect pt p m).2 = false) : (ptProtect pt p m).1 = pt := by
  cases hp : pt p with
  | absent => simp [ptProtect, hp]
  | present old d => simp [ptProtect, hp] at hres

theorem ptProtect_frames_other (pt : PageTable) (p other : PageId) (m : AccessMode)
    (hne : other ≠ p) :
    let result := ptProtect pt p m
    result.1 other = pt other := by
  cases hp : pt p with
  | absent => simp [ptProtect, hp]
  | present old d => simp [ptProtect, hp, update, hne]

---------------------------------------------------------------------------
-- Page-table well-formedness
---------------------------------------------------------------------------

/-- A page table is well formed when every user-accessible page is owned by
    an active domain.  The active predicate is a parameter so the table can
    be composed with the semantic core's domain state. -/
def PageTableWellFormed (pt : PageTable) (isActive : DomainId -> Bool) : Prop :=
  ∀ p m d, pt p = .present m d ->
    AccessMode.userAccessible m = true -> isActive d = true

theorem ptInitial_wellFormed (isActive : DomainId -> Bool) :
    PageTableWellFormed PageTable.initial isActive := by
  intro p m d hp
  simp [PageTable.initial] at hp

theorem ptMap_preserves_wellFormed (pt : PageTable) (isActive : DomainId -> Bool)
    (hwf : PageTableWellFormed pt isActive)
    (p : PageId) (m : AccessMode) (d : DomainId)
    (hactive : isActive d = true) :
    PageTableWellFormed (ptMap pt p m d) isActive := by
  intro q mq dq hq hacc
  by_cases h : q = p
  · subst q
    simp [ptLookup, ptMap] at hq
    rw [← hq.2]
    exact hactive
  · simp [ptLookup, ptMap, h] at hq
    exact hwf q mq dq hq hacc

theorem ptUnmap_preserves_wellFormed (pt : PageTable) (isActive : DomainId -> Bool)
    (hwf : PageTableWellFormed pt isActive) (p : PageId) :
    PageTableWellFormed (ptUnmap pt p) isActive := by
  intro q mq dq hq hacc
  by_cases h : q = p
  · subst q
    simp [ptUnmap] at hq
  · simp [ptUnmap, h] at hq
    exact hwf q mq dq hq hacc

---------------------------------------------------------------------------
-- CPU context: register save and restore
---------------------------------------------------------------------------

/-- A saved CPU context records the register file and the page table that
    were active at the moment of a switch. -/
structure SavedContext where
  regs : Regs
  pageTable : PageTable
  pc : Word

def SavedContext.initial : SavedContext :=
  { regs := Regs.initial
    pageTable := PageTable.initial
    pc := 0 }

def saveContext (regs : Regs) (pt : PageTable) (pc : Word) : SavedContext :=
  { regs := regs, pageTable := pt, pc := pc }

def restoreRegs (c : SavedContext) : Regs := c.regs

def restorePageTable (c : SavedContext) : PageTable := c.pageTable

theorem restoreRegs_of_save (regs : Regs) (pt : PageTable) (pc : Word) :
    restoreRegs (saveContext regs pt pc) = regs := by rfl

theorem restorePageTable_of_save (regs : Regs) (pt : PageTable) (pc : Word) :
    restorePageTable (saveContext regs pt pc) = pt := by rfl

theorem savedContext_pc (regs : Regs) (pt : PageTable) (pc : Word) :
    (saveContext regs pt pc).pc = pc := by rfl

theorem restoreRegs_initial : restoreRegs SavedContext.initial = Regs.initial := by rfl

theorem restorePageTable_initial : restorePageTable SavedContext.initial = PageTable.initial := by rfl

theorem savedContext_reg_read (regs : Regs) (pt : PageTable) (pc : Word) (id : RegId) :
    regRead (restoreRegs (saveContext regs pt pc)) id = regRead regs id := by rfl

theorem savedContext_pt_lookup (regs : Regs) (pt : PageTable) (pc : Word) (p : PageId) :
    ptLookup (restorePageTable (saveContext regs pt pc)) p = ptLookup pt p := by rfl

/-- A context switch installs a new context and returns the previously saved
    one, so the operation is a pure exchange. -/
def switchContext (current : SavedContext) (next : SavedContext) :
    SavedContext × SavedContext := (next, current)

theorem switchContext_new (current next : SavedContext) :
    (switchContext current next).1 = next := by rfl

theorem switchContext_old (current next : SavedContext) :
    (switchContext current next).2 = current := by rfl

theorem switchContext_roundtrip (current next : SavedContext) :
    switchContext (switchContext current next).1 (switchContext current next).2 =
      (current, next) := by
  rfl

theorem switchContext_preserves_regs (current next : SavedContext) :
    restoreRegs (switchContext current next).2 = restoreRegs current := by rfl

theorem switchContext_preserves_pt (current next : SavedContext) :
    restorePageTable (switchContext current next).2 = restorePageTable current := by rfl

---------------------------------------------------------------------------
-- Address-space isolation through the page table
---------------------------------------------------------------------------

/-- An address space is determined by a page table and a domain.  A user
    access is permitted exactly when the entry is user-accessible and owned
    by that domain. -/
def userMayAccess (pt : PageTable) (d : DomainId) (p : PageId) : Bool :=
  PTE.userAccessible (ptLookup pt p) d

theorem userMayAccess_initial (d : DomainId) (p : PageId) :
    userMayAccess PageTable.initial d p = false := by
  simp [userMayAccess, ptLookup, PageTable.initial, PTE.userAccessible]

theorem userMayAccess_owner (pt : PageTable) (p : PageId) (d : DomainId)
    (m : AccessMode) (hm : AccessMode.userAccessible m = true) :
    userMayAccess (ptMap pt p m d) d p = true := by
  simp [userMayAccess, ptLookup, ptMap, PTE.userAccessible, hm]

theorem userMayAccess_isolates (pt : PageTable) (p : PageId) (d other : DomainId)
    (m : AccessMode) (hne : other ≠ d) :
    userMayAccess (ptMap pt p m d) other p = false := by
  simp [userMayAccess, ptLookup, ptMap, PTE.userAccessible, Ne.symm hne, hne]

theorem userMayAccess_after_unmap (pt : PageTable) (p : PageId) (d : DomainId) :
    userMayAccess (ptUnmap pt p) d p = false := by
  simp [userMayAccess, ptLookup, ptUnmap, PTE.userAccessible]

theorem userMayAccess_kernel_only (pt : PageTable) (p : PageId) (d : DomainId) :
    userMayAccess (ptMap pt p .kernelOnly d) d p = false := by
  simp [userMayAccess, ptLookup, ptMap, PTE.userAccessible, AccessMode.userAccessible]

theorem userMayAccess_frames_other_page (pt : PageTable) (p other : PageId)
    (d : DomainId) (m : AccessMode) (hne : other ≠ p) :
    userMayAccess (ptMap pt p m d) d other = userMayAccess pt d other := by
  simp [userMayAccess, ptLookup, ptMap, hne]

end LARTS
