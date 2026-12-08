import PACT.MiniC

/-!
# Fault-shape negatives from public isolation incidents

This module models no vendor kernel.  It encodes the abstract *shape* of three
publicly reported isolation faults as guard-bypass patterns, and proves that a
correct PACT rule rejects the very input that the faulty implementation
accepts, while the bypassed successor violates a stated invariant.  The
purpose is a negative control: the preservation guards are shown to be
non-vacuous against fault patterns with independent, public provenance.

The three shapes are:

* inverted permission check (Zephyr RTIO submission-queue verifier);
* forged kernel-object ownership (ThreadX kernel-object masquerading);
* mapping a non-free page (isolation faults found while verifying Tock).
-/

namespace PACT

/-! ## Fault 1: inverted syscall permission check.

A verifier that accumulates a failure-nonzero permission predicate with a
bitwise-and accepts exactly the buffers it should reject.  At the contract
level this is polarity inversion of an access check. -/

def invertedAccess (s : State) (domain : DomainId) (page : PageId) : Bool :=
  !canUserAccess s domain page

theorem inverted_accepts_kernel_page {s : State} {domain : DomainId} {page : PageId}
    (hpage : s.pages page = .kernel) :
    invertedAccess s domain page = true := by
  simp [invertedAccess, kernel_page_inaccessible hpage]

/-! The mapping requested by the inverted check makes a kernel page
    user-visible, contradicting the isolation observation for that page. -/

theorem inverted_yields_user_visible_kernel_page {s : State} {domain : DomainId}
    {page : PageId} :
    canUserAccess { s with pages := update s.pages page (.privatePage domain) }
      domain page = true := by
  simp [canUserAccess, update]

/-! ## Fault 2: forged kernel-object ownership.

A masqueraded handle reaches fields of an object the caller does not own.  At
the contract level the send guard `s.slots slot = .held sender` is the
ownership check; a forged header naming another owner cannot satisfy it. -/

theorem forged_owner_rejected {s : State} {slot : SlotId} {sender receiver : DomainId}
    {forged : DomainId} (hforged : forged ≠ sender)
    (hslot : s.slots slot = .held forged) :
    sendEnabled s slot sender receiver = false := by
  simp [sendEnabled, SendGuardProp, hslot, hforged]

/-! ## Fault 3: mapping a non-free page.

Isolation faults in process address-space configuration correspond, at the
contract level, to `mapPrivate` applied to a page that is not free.  Both a
kernel page and a page owned by another domain are rejected. -/

theorem nonfree_map_rejected {s : State} {domain : DomainId} {page : PageId}
    (hpage : s.pages page ≠ .free) :
    exec s (.mapPrivate domain page) = .rejected := by
  simp [exec, hpage]

theorem foreign_page_map_rejected {s : State} {domain owner : DomainId} {page : PageId}
    (hpage : s.pages page = .privatePage owner) :
    exec s (.mapPrivate domain page) = .rejected := by
  apply nonfree_map_rejected
  simp [hpage]

/-! ## Fault 4: forged-object admission (CVE-2026-9771).

In Zephyr's `flash_copy()` the syscall verifier checked the output buffer but
omitted the device-object validation that every sibling flash syscall performs,
so a user thread could pass a forged `struct device` whose function table was
executed in supervisor mode.  Abstract shape: an admission check that trusts a
caller-supplied object and admits a domain the contract must treat as absent.
PACT admits only `.absent`; a forged active or dead state is rejected on both
sides of `R_C`. -/

theorem forged_admission_rejected {c : CState} {s : State}
    {domain : DomainId} {limit : Nat}
    (hrc : R_C c s) (hforged : c.domains domain ≠ .absent) :
    cadmit c domain limit = (c, false) ∧
    exec s (.admit domain limit) = .rejected := by
  let ⟨_hrHdr, _hrQueue, _hrBudget, _hrPages, _hrThreads, hrDomains, _hrCtx⟩ := hrc
  constructor
  · cases hdom : c.domains domain with
    | absent => exact False.elim (hforged hdom)
    | active _ _ _ _ _ => simp [cadmit, hdom]
    | dead => simp [cadmit, hdom]
  · cases hdom : c.domains domain with
    | absent => exact False.elim (hforged hdom)
    | active l r u hrl hur =>
        have hsdom : s.domains domain = .active l r u hrl hur := by
          rw [← hrDomains]
          exact hdom
        simp [exec, hsdom]
    | dead =>
        have hsdom : s.domains domain = .dead := by
          rw [← hrDomains]
          exact hdom
        simp [exec, hsdom]

/-! ## Fault 5: dangling-thread switch (CVE-2026-94192, GHSA-57mf-w87f-rq7m).

A ThreadX module could deallocate a kernel-object control block by address
while the kernel still used it: the thread stayed on the ready or suspension
lists and remained schedulable after its backing object was freed.  Abstract
shape: a context switch into a thread whose domain binding has been cleared.
PACT's switch guard requires a live binding on both sides. -/

theorem dangling_thread_switch_rejected {c : CState} {s : State}
    {thread : ThreadId} {domain : DomainId}
    (hrc : R_C c s) (hcleared : c.threads thread = none) :
    cswitch c thread domain = (c, false) ∧
    exec s (.switchTo thread domain) = .rejected := by
  let ⟨_hrHdr, _hrQueue, _hrBudget, _hrPages, hrThreads, _hrDomains, _hrCtx⟩ := hrc
  constructor
  · simp [cswitch, CSwitchGuard, hcleared]
  · have hsthread : s.threads thread = none := by
      rw [← hrThreads]
      exact hcleared
    simp [exec, hsthread]

/-! ## Fault 6: incomplete reclamation (CVE-2026-95108, GHSA-9hhf-6357-hpgq).

ThreadX's module thread-delete dispatcher released the `TX_THREAD` control
block but not the privileged kernel stack allocated for that thread, so a
valid create/delete loop exhausted a pool shared by all modules.  Abstract
shape: a domain is dead while a thread still names it, which violates
`ThreadsActive`.  PACT's destruction clears every binding. -/

theorem incomplete_reclaim_breaks_threadsActive {s : State} {domain thread : Nat}
    (hdead : s.domains domain = .dead)
    (hthread : s.threads thread = some domain) :
    ¬ ThreadsActive s := by
  intro hwf
  have hact : isActive (s.domains domain) = true := hwf thread domain hthread
  simp [hdead, isActive] at hact

theorem pact_destroy_clears_binding {s s' : State} {domain : Nat}
    (hstep : exec s (.destroy domain) = .accepted s') :
    ∀ thread, s'.threads thread ≠ some domain := by
  intro thread
  simp [exec] at hstep
  cases hstep
  exact destroy_reclaims_threads s domain thread

end PACT
