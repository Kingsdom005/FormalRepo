(**
  LARTS UEM semantic kernel in Coq 8.18.

  This development independently checks the resource-contract and ownership
  arguments also modeled in Lean.  It deliberately does not import extracted
  Lean code: agreement is checked at the theorem and transition-contract level.
*)

From Coq Require Import Arith Bool Lia List.
Import ListNotations.

Module LARTS_UEM.

Definition domain_id := nat.
Definition page_id := nat.
Definition slot_id := nat.

Record budget := Budget {
  limit : nat;
  reserved : nat;
  used : nat
}.

Definition budget_ok (b : budget) : Prop :=
  used b <= reserved b /\ reserved b <= limit b.

Definition allocate_budget (b : budget) (amount : nat) : option budget :=
  if Nat.leb (used b + amount) (reserved b)
  then Some (Budget (limit b) (reserved b) (used b + amount))
  else None.

Definition release_budget (b : budget) (amount : nat) : option budget :=
  if Nat.leb amount (used b)
  then Some (Budget (limit b) (reserved b) (used b - amount))
  else None.

Theorem allocate_budget_preserves :
  forall b amount b',
    budget_ok b ->
    allocate_budget b amount = Some b' ->
    budget_ok b'.
Proof.
  intros [max reserved0 used0] amount b' [Hused Hreserved] Hstep.
  unfold allocate_budget in Hstep.
  simpl in Hstep.
  destruct (Nat.leb (used0 + amount) reserved0) eqn:Hcap;
    inversion Hstep; subst; clear Hstep.
  apply Nat.leb_le in Hcap. unfold budget_ok. simpl. split; assumption.
Qed.

Theorem release_budget_preserves :
  forall b amount b',
    budget_ok b ->
    release_budget b amount = Some b' ->
    budget_ok b'.
Proof.
  intros [max reserved0 used0] amount b' [Hused Hreserved] Hstep.
  unfold release_budget in Hstep.
  simpl in Hstep.
  simpl in Hused, Hreserved.
  destruct (Nat.leb amount used0) eqn:Hamount;
    inversion Hstep; subst; clear Hstep.
  apply Nat.leb_le in Hamount. unfold budget_ok. simpl. lia.
Qed.

Inductive page_owner :=
  | PageFree
  | PageKernel
  | PagePrivate (owner : domain_id)
  | PageShared (members : list domain_id).

Definition can_access (domain : domain_id) (owner : page_owner) : bool :=
  match owner with
  | PagePrivate actual => Nat.eqb actual domain
  | PageShared members => existsb (Nat.eqb domain) members
  | PageFree | PageKernel => false
  end.

Theorem private_page_isolation :
  forall owner intruder,
    owner <> intruder ->
    can_access intruder (PagePrivate owner) = false.
Proof.
  intros owner intruder Hneq. simpl.
  apply Nat.eqb_neq. lia.
Qed.

Theorem kernel_page_inaccessible :
  forall domain, can_access domain PageKernel = false.
Proof. reflexivity. Qed.

Inductive slot_owner :=
  | SlotFree
  | SlotHeld (owner : domain_id)
  | SlotTransit (sender receiver : domain_id).

Definition send_slot (slot : slot_owner) (sender receiver : domain_id) :
    option slot_owner :=
  match slot with
  | SlotHeld owner =>
      if Nat.eqb owner sender
      then Some (SlotTransit sender receiver)
      else None
  | _ => None
  end.

Definition receive_slot (slot : slot_owner) (sender receiver : domain_id) :
    option slot_owner :=
  match slot with
  | SlotTransit actualSender actualReceiver =>
      if Nat.eqb actualSender sender && Nat.eqb actualReceiver receiver
      then Some (SlotHeld receiver)
      else None
  | _ => None
  end.

Definition recycle_slot (slot : slot_owner) (domain : domain_id) :
    option slot_owner :=
  match slot with
  | SlotHeld owner => if Nat.eqb owner domain then Some SlotFree else None
  | _ => None
  end.

Theorem send_records_unique_transfer :
  forall slot sender receiver next,
    send_slot slot sender receiver = Some next ->
    next = SlotTransit sender receiver.
Proof.
  intros slot sender receiver next Hstep.
  destruct slot; simpl in Hstep; try discriminate.
  destruct (Nat.eqb owner sender); inversion Hstep; reflexivity.
Qed.

Theorem receive_delivers_only_to_receiver :
  forall slot sender receiver next,
    receive_slot slot sender receiver = Some next ->
    next = SlotHeld receiver.
Proof.
  intros slot sender receiver next Hstep.
  destruct slot; simpl in Hstep; try discriminate.
  destruct (Nat.eqb sender0 sender && Nat.eqb receiver0 receiver);
    inversion Hstep; reflexivity.
Qed.

Definition clear_page (domain : domain_id) (owner : page_owner) : page_owner :=
  match owner with
  | PagePrivate actual =>
      if Nat.eqb actual domain then PageFree else owner
  | PageShared members =>
      if existsb (Nat.eqb domain) members then PageFree else owner
  | PageFree | PageKernel => owner
  end.

Definition page_mentions (domain : domain_id) (owner : page_owner) : Prop :=
  match owner with
  | PagePrivate actual => actual = domain
  | PageShared members => In domain members
  | PageFree | PageKernel => False
  end.

Theorem clear_page_reclaims :
  forall domain owner,
    ~ page_mentions domain (clear_page domain owner).
Proof.
  intros domain owner. destruct owner as [| |actual|members]; simpl.
  - tauto.
  - tauto.
  - destruct (Nat.eqb actual domain) eqn:Heq; simpl.
    + tauto.
    + apply Nat.eqb_neq in Heq. exact Heq.
  - destruct (existsb (Nat.eqb domain) members) eqn:Hmem; simpl.
    + tauto.
    + intro Hin.
      assert (Hex : existsb (Nat.eqb domain) members = true).
      { apply existsb_exists. exists domain. split; [assumption |].
        apply Nat.eqb_refl. }
      rewrite Hex in Hmem. discriminate.
Qed.

Definition clear_slot (domain : domain_id) (owner : slot_owner) : slot_owner :=
  match owner with
  | SlotHeld actual =>
      if Nat.eqb actual domain then SlotFree else owner
  | SlotTransit sender receiver =>
      if Nat.eqb sender domain || Nat.eqb receiver domain
      then SlotFree else owner
  | SlotFree => SlotFree
  end.

Definition slot_mentions (domain : domain_id) (owner : slot_owner) : Prop :=
  match owner with
  | SlotHeld actual => actual = domain
  | SlotTransit sender receiver => sender = domain \/ receiver = domain
  | SlotFree => False
  end.

Theorem clear_slot_reclaims :
  forall domain owner,
    ~ slot_mentions domain (clear_slot domain owner).
Proof.
  intros domain owner. destruct owner as [|actual|sender receiver]; simpl.
  - tauto.
  - destruct (Nat.eqb actual domain) eqn:Heq; simpl.
    + tauto.
    + apply Nat.eqb_neq in Heq. exact Heq.
  - destruct (Nat.eqb sender domain) eqn:Hsender;
      destruct (Nat.eqb receiver domain) eqn:Hreceiver; simpl.
    + tauto.
    + tauto.
    + tauto.
    + apply Nat.eqb_neq in Hsender.
      apply Nat.eqb_neq in Hreceiver.
      tauto.
Qed.

Record state := State {
  budgets : domain_id -> option budget;
  pages : page_id -> page_owner;
  slots : slot_id -> slot_owner
}.

Definition update {A : Type} (f : nat -> A) (key : nat) (value : A) : nat -> A :=
  fun candidate => if Nat.eqb candidate key then value else f candidate.

Definition budget_invariant (s : state) : Prop :=
  forall domain b, budgets s domain = Some b -> budget_ok b.

Inductive event :=
  | Admit (domain limit : nat)
  | Allocate (domain amount : nat)
  | Release (domain amount : nat)
  | MapPrivate (domain page : nat)
  | Send (slot sender receiver : nat)
  | Receive (slot sender receiver : nat)
  | Recycle (slot domain : nat)
  | Destroy (domain : nat).

Inductive outcome := Accepted (next : state) | Rejected.

Definition next_state (prior : state) (result : outcome) : state :=
  match result with Accepted next => next | Rejected => prior end.

Definition exec (s : state) (action : event) : outcome :=
  match action with
  | Admit domain max =>
      match budgets s domain with
      | None => Accepted (State (update (budgets s) domain
          (Some (Budget max max 0))) (pages s) (slots s))
      | Some _ => Rejected
      end
  | Allocate domain amount =>
      match budgets s domain with
      | Some b =>
          match allocate_budget b amount with
          | Some b' => Accepted (State (update (budgets s) domain (Some b'))
              (pages s) (slots s))
          | None => Rejected
          end
      | None => Rejected
      end
  | Release domain amount =>
      match budgets s domain with
      | Some b =>
          match release_budget b amount with
          | Some b' => Accepted (State (update (budgets s) domain (Some b'))
              (pages s) (slots s))
          | None => Rejected
          end
      | None => Rejected
      end
  | MapPrivate domain page =>
      match pages s page with
      | PageFree => Accepted (State (budgets s)
          (update (pages s) page (PagePrivate domain)) (slots s))
      | _ => Rejected
      end
  | Send slot sender receiver =>
      match send_slot (slots s slot) sender receiver with
      | Some owner => Accepted (State (budgets s) (pages s)
          (update (slots s) slot owner))
      | None => Rejected
      end
  | Receive slot sender receiver =>
      match receive_slot (slots s slot) sender receiver with
      | Some owner => Accepted (State (budgets s) (pages s)
          (update (slots s) slot owner))
      | None => Rejected
      end
  | Recycle slot domain =>
      match recycle_slot (slots s slot) domain with
      | Some owner => Accepted (State (budgets s) (pages s)
          (update (slots s) slot owner))
      | None => Rejected
      end
  | Destroy domain => Accepted (State (update (budgets s) domain None)
      (fun page => clear_page domain (pages s page))
      (fun slot => clear_slot domain (slots s slot)))
  end.

Theorem rejected_is_noop :
  forall s action,
    exec s action = Rejected -> next_state s (exec s action) = s.
Proof. intros s action Hreject. rewrite Hreject. reflexivity. Qed.

Theorem accepted_preserves_budget_invariant :
  forall s action s',
    budget_invariant s ->
    exec s action = Accepted s' ->
    budget_invariant s'.
Proof.
  intros s action s' Hinv Hstep.
  destruct action; simpl in Hstep.
  - destruct (budgets s domain) eqn:Hdomain; try discriminate.
    inversion Hstep; subst; clear Hstep.
    intros observed b Hlookup. unfold update in Hlookup. simpl in Hlookup.
    destruct (Nat.eqb observed domain) eqn:Heq.
    + inversion Hlookup; subst. unfold budget_ok. simpl.
      split; [apply Nat.le_0_l | apply Nat.le_refl].
    + apply Hinv with observed. exact Hlookup.
  - destruct (budgets s domain) as [current|] eqn:Hdomain; try discriminate.
    destruct (allocate_budget current amount) as [next|] eqn:Halloc; try discriminate.
    inversion Hstep; subst; clear Hstep.
    intros observed b Hlookup. unfold update in Hlookup. simpl in Hlookup.
    destruct (Nat.eqb observed domain) eqn:Heq.
    + inversion Hlookup; subst. apply allocate_budget_preserves with current amount;
        [apply Hinv with domain; assumption | assumption].
    + apply Hinv with observed. exact Hlookup.
  - destruct (budgets s domain) as [current|] eqn:Hdomain; try discriminate.
    destruct (release_budget current amount) as [next|] eqn:Hrelease; try discriminate.
    inversion Hstep; subst; clear Hstep.
    intros observed b Hlookup. unfold update in Hlookup. simpl in Hlookup.
    destruct (Nat.eqb observed domain) eqn:Heq.
    + inversion Hlookup; subst. apply release_budget_preserves with current amount;
        [apply Hinv with domain; assumption | assumption].
    + apply Hinv with observed. exact Hlookup.
  - destruct (pages s page); inversion Hstep; subst; exact Hinv.
  - destruct (send_slot (slots s slot) sender receiver); inversion Hstep; subst; exact Hinv.
  - destruct (receive_slot (slots s slot) sender receiver); inversion Hstep; subst; exact Hinv.
  - destruct (recycle_slot (slots s slot) domain); inversion Hstep; subst; exact Hinv.
  - inversion Hstep; subst; clear Hstep.
    intros observed b Hlookup. unfold update in Hlookup. simpl in Hlookup.
    destruct (Nat.eqb observed domain) eqn:Heq.
    + discriminate.
    + apply Hinv with observed. exact Hlookup.
Qed.

Fixpoint run (s : state) (events : list event) : state :=
  match events with
  | [] => s
  | action :: rest => run (next_state s (exec s action)) rest
  end.

Theorem step_preserves_budget_invariant :
  forall s action,
    budget_invariant s -> budget_invariant (next_state s (exec s action)).
Proof.
  intros s action Hinv. destruct (exec s action) eqn:Hstep; simpl.
  - apply accepted_preserves_budget_invariant with s action; assumption.
  - exact Hinv.
Qed.

Theorem trace_preserves_budget_invariant :
  forall events s,
    budget_invariant s -> budget_invariant (run s events).
Proof.
  induction events as [|action rest IH]; intros s Hinv; simpl.
  - exact Hinv.
  - apply IH. apply step_preserves_budget_invariant. exact Hinv.
Qed.

(** Local frame results.  These expose the write footprint of representative
    resource, memory, and channel transitions and are useful as refinement
    obligations for a concrete implementation. *)

Theorem allocate_other_budget_unchanged :
  forall s target observed amount s',
    observed <> target ->
    exec s (Allocate target amount) = Accepted s' ->
    budgets s' observed = budgets s observed.
Proof.
  intros s target observed amount s' Hneq Hstep.
  simpl in Hstep.
  destruct (budgets s target) as [current|] eqn:Hcurrent; try discriminate.
  destruct (allocate_budget current amount) as [next|] eqn:Halloc;
    try discriminate.
  inversion Hstep; subst; clear Hstep.
  simpl. unfold update. destruct (Nat.eqb observed target) eqn:Heq.
  - apply Nat.eqb_eq in Heq. contradiction.
  - reflexivity.
Qed.

Theorem map_other_page_unchanged :
  forall s domain target observed s',
    observed <> target ->
    exec s (MapPrivate domain target) = Accepted s' ->
    pages s' observed = pages s observed.
Proof.
  intros s domain target observed s' Hneq Hstep.
  simpl in Hstep. destruct (pages s target); try discriminate.
  inversion Hstep; subst; clear Hstep.
  simpl. unfold update. destruct (Nat.eqb observed target) eqn:Heq.
  - apply Nat.eqb_eq in Heq. contradiction.
  - reflexivity.
Qed.

Theorem send_other_slot_unchanged :
  forall s target observed sender receiver s',
    observed <> target ->
    exec s (Send target sender receiver) = Accepted s' ->
    slots s' observed = slots s observed.
Proof.
  intros s target observed sender receiver s' Hneq Hstep.
  simpl in Hstep.
  destruct (send_slot (slots s target) sender receiver) as [next|] eqn:Hsend;
    try discriminate.
  inversion Hstep; subst; clear Hstep.
  simpl. unfold update. destruct (Nat.eqb observed target) eqn:Heq.
  - apply Nat.eqb_eq in Heq. contradiction.
  - reflexivity.
Qed.

End LARTS_UEM.
