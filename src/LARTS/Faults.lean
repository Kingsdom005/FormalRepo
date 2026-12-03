import LARTS.Safety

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

namespace LARTS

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

end LARTS
