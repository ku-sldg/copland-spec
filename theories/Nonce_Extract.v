(* The nonce slot of a ledger package: the two convention shapes, and where
   the denotation's sizes put the nonce within the raw evidence. Extension
   slots precede the input (bundle_asp) and a split's left precedes its right
   (as the appraisal summary slices), so the slot index is fixed per shape. *)
From RocqCandy Require Import All.
From CoplandSpec Require Import Term_Defs Built_In_Params TypeSys ErrorMessages.

Local Open Scope map_scope.
Local Open Scope string_scope.

Definition is_extend_1 (s : option EvSig) : bool :=
  match s with
  | Some (ev_arrow (EXTEND (exist _ 1 _) _) _) => true
  | _ => false
  end.

(* Measurement: sig over (nonce beside the measurements), slot 1.
   Appraisal: sig over (L beside (check_nonce over the appraiser's nonce
   beside the rest)), slot 2 + |L|, where L is the appraiser's provenance
   block over the binding digest and |L| its denotation size. *)
Local Opaque evt_stack_denotation_size.

Definition nonce_shape (G : GlobalContext) (et : EvidenceT) : option (N_ID * nat) :=
  match normalize_ev G et with
  | asp_evt _ (asp_paramsC sid _) (split_evt (nonce_evt n) _) =>
      if dec_eq sid sig_aspid
      then if is_extend_1 ((asp_types G) ![ sig_aspid ]) then Some (n, 1) else None
      else None
  (* appraisal: the left branch L is the appraiser's provenance block over
     the binding digest; its size comes from the denotation, not from its shape *)
  | asp_evt _ (asp_paramsC sid _)
      (split_evt L (split_evt (asp_evt _ (asp_paramsC cid _) (nonce_evt k)) _)) =>
      if dec_eq sid sig_aspid
      then if dec_eq cid check_nonce_aspid
      then if is_extend_1 ((asp_types G) ![ sig_aspid ])
      then if is_extend_1 ((asp_types G) ![ check_nonce_aspid ])
      then match evt_stack_denotation_size G L with
           | inleft (existT _ nL _) => Some (k, S (S nL))
           | inright _ => None
           end
      else None else None else None else None
  | _ => None
  end.

Definition nonce_slot (G : GlobalContext) (et : EvidenceT) (r : RawEv)
    : Result (N_ID * RawEv) string :=
  match evt_stack_denotation_size G et with
  | inleft (existT _ n _) =>
      if dec_eq n (length r)
      then match nonce_shape G et with
           | Some (nid, i) =>
               match nth_error r i with
               | Some b => res (nid, [b])
               | None => err err_str_nonce_slot_size
               end
           | None => err err_str_nonce_slot_shape
           end
      else err err_str_nonce_slot_size
  | inright _ => err err_str_nonce_slot_size
  end.

Lemma extend_1_slot : forall G p aid args e' (r : RawEv),
  is_extend_1 ((asp_types G) ![ aid ]) = true ->
  evt_stack_denotation G (asp_evt p (asp_paramsC aid args) e') (length r) ->
  { s & { rest & ((r = s :: rest) * evt_stack_denotation G e' (length rest))%type } }.
Proof.
  intros G p aid args e' r Hsig Hden.
  invc Hden; unfold is_extend_1 in Hsig; ff.
  destruct r as [| s rest]; simpl in *; try (ltac1:(congruence)).
  exists s; exists rest; split > [ reflexivity | () ].
  ltac1:(assert (n = Datatypes.length rest) by lia); subst; assumption.
Qed.

Lemma nonce_1_slot : forall G n (r : RawEv),
  evt_stack_denotation G (nonce_evt n) (length r) ->
  { b & r = [b] }.
Proof.
  intros G n r Hden; invc Hden; destruct r as [| b [| x rest]]; simpl in *; try (ltac1:(congruence)).
  exists b; reflexivity.
Qed.

Lemma split_slots : forall G l rr (r : RawEv),
  evt_stack_denotation G (split_evt l rr) (length r) ->
  { r1 : RawEv & { r2 : RawEv & ((r = (r1 ++ r2)%list) *
    evt_stack_denotation G l (length r1) * evt_stack_denotation G rr (length r2))%type } }.
Proof.
  intros G l rr r Hden.
  invc Hden.
  destruct (peel_n_rawev s1 r) as [[r1 r2] |] eqn:Hpeel.
  - eapply peel_n_rawev_result_spec in Hpeel as [Hr Hl1]; subst.
    rewrite length_app in *.
    exists r1; exists r2; repeat split; try reflexivity; try assumption.
    ltac1:(assert (s2 = Datatypes.length r2) by lia); subst; assumption.
  - eapply peel_n_rawev_none_spec in Hpeel; ltac1:(lia).
Qed.

Theorem measurement_nonce_slot : forall G p args n X (r : RawEv),
  is_extend_1 ((asp_types G) ![ sig_aspid ]) = true ->
  evt_stack_denotation G
    (asp_evt p (asp_paramsC sig_aspid args) (split_evt (nonce_evt n) X)) (length r) ->
  { s & { b & { rest & ((r = s :: b :: rest) * evt_stack_denotation G X (length rest))%type } } }.
Proof.
  intros G p args n X r Hsig Hden.
  eapply extend_1_slot in Hden as [s [rest [? Hs]]]; eauto; subst.
  eapply split_slots in Hs as [r1 [r2 [[? Hn] HX]]]; subst.
  eapply nonce_1_slot in Hn as [b ?]; subst.
  exists s; exists b; exists r2; split; ff.
Qed.

Lemma nth_error_after : forall A (s v b : A) l rest,
  nth_error (s :: (l ++ v :: b :: rest)%list) (S (S (length l))) = Some b.
Proof.
  intros A s v b l rest.
  change (nth_error (l ++ v :: b :: rest)%list (S (length l)) = Some b).
  rewrite nth_error_app2 > [ | ltac1:(lia) ].
  ltac1:(assert (Hidx : S (Datatypes.length l) - Datatypes.length l = 1) by lia).
  rewrite Hidx; reflexivity.
Qed.

Theorem appraisal_nonce_slot : forall G p pc args argsc L k Y (r : RawEv) nL,
  is_extend_1 ((asp_types G) ![ sig_aspid ]) = true ->
  is_extend_1 ((asp_types G) ![ check_nonce_aspid ]) = true ->
  evt_stack_denotation G L nL ->
  evt_stack_denotation G
    (asp_evt p (asp_paramsC sig_aspid args)
      (split_evt L (split_evt (asp_evt pc (asp_paramsC check_nonce_aspid argsc) (nonce_evt k)) Y)))
    (length r) ->
  { s & { l & { v & { b & { rest &
    ((r = s :: (l ++ v :: b :: rest)%list) * (length l = nL) *
     evt_stack_denotation G Y (length rest))%type } } } } }.
Proof.
  intros G p pc args argsc L k Y r nL Hsig Hchk HL Hden.
  eapply extend_1_slot in Hden as [s [rest [? Hs]]]; eauto; subst.
  eapply split_slots in Hs as [r1 [r2 [[? Hl] Hr]]]; subst.
  eapply split_slots in Hr as [r3 [r4 [[? Hc] HY]]]; subst.
  eapply extend_1_slot in Hc as [v [r5 [? Hn]]]; eauto; subst.
  eapply nonce_1_slot in Hn as [b ?]; subst.
  exists s; exists r1; exists v; exists b; exists r4; repeat split; try assumption; try reflexivity.
  eapply evt_stack_denotation_deterministic > [ eapply Hl | eapply HL ].
Qed.

(* What a result means: the raw evidence has the size the type denotes, the
   normalized type is one of the two shapes, and the bytes returned are the
   slot those shapes assign to the nonce. *)
Theorem nonce_slot_sound : forall G et (r : RawEv) nid bs,
  nonce_slot G et r = res (nid, bs) ->
  evt_stack_denotation G et (length r) *
  ( { p & { args & { X & { s & { b & { rest &
      ((normalize_ev G et = asp_evt p (asp_paramsC sig_aspid args) (split_evt (nonce_evt nid) X)) *
       (r = s :: b :: rest) * (bs = [b]) *
       evt_stack_denotation G X (length rest))%type } } } } } }
  + { p & { pc & { args & { argsc & { L & { Y &
    { s & { l & { v & { b & { rest &
      ((normalize_ev G et = asp_evt p (asp_paramsC sig_aspid args)
          (split_evt L (split_evt (asp_evt pc (asp_paramsC check_nonce_aspid argsc) (nonce_evt nid)) Y))) *
       (r = s :: (l ++ v :: b :: rest)%list) * (bs = [b]) *
       evt_stack_denotation G L (length l) *
       evt_stack_denotation G Y (length rest))%type } } } } } } } } } } } ).
Proof.
  intros G et r nid bs Hslot.
  unfold nonce_slot in Hslot.
  destruct (evt_stack_denotation_size G et) as [[n Hden] | Hno] > [ | ltac1:(congruence) ].
  destruct (dec_eq n (Datatypes.length r)) as [Heq | Hneq] > [ subst | ltac1:(congruence) ].
  split > [ assumption | () ].
  unfold nonce_shape in Hslot.
  eapply equiv_preserves_denotation_size_fwd in Hden as Hden'.
  (* walk the normalized type down to the two live shapes *)
  destruct (normalize_ev G et) as [ | | p [sid args] e0 | | | ] eqn:Hnorm;
    try (simpl in Hslot; ltac1:(congruence)).
  destruct e0 as [ | | | | | e1 e2 ]; try (simpl in Hslot; ltac1:(congruence)).
  (* the left branch: a nonce is the measurement shape, anything else the appraisal's L *)
  destruct e1 as [ | n1 | pd [hid argsd] D | | | ].
  2: {
    destruct (dec_eq sid sig_aspid) > [ subst | simpl in Hslot; ltac1:(congruence) ].
    destruct (is_extend_1 ((asp_types G) ![ sig_aspid ])) eqn:Heq1
      > [ | simpl in Hslot; ltac1:(congruence) ].
    simpl in Hslot.
    eapply measurement_nonce_slot in Hden' as [s [b [rest [Hr HX]]]]; eauto; subst.
    simpl in Hslot; invc Hslot.
    left; repeat eexists; ff; try assumption.
  }
  all: Control.enter (fun () =>
    destruct e2 as [ | | | | | e3 e4 ]; try (simpl in Hslot; ltac1:(congruence));
    destruct e3 as [ | | pc [cid argsc] e5 | | | ]; try (simpl in Hslot; ltac1:(congruence));
    destruct e5 as [ | k | | | | ]; try (simpl in Hslot; ltac1:(congruence));
    destruct (dec_eq sid sig_aspid) > [ subst | simpl in Hslot; ltac1:(congruence) ];
    destruct (dec_eq cid check_nonce_aspid) > [ subst | simpl in Hslot; ltac1:(congruence) ];
    destruct (is_extend_1 ((asp_types G) ![ sig_aspid ])) eqn:Heq1
      > [ | simpl in Hslot; ltac1:(congruence) ];
    destruct (is_extend_1 ((asp_types G) ![ check_nonce_aspid ])) eqn:Heq3
      > [ | simpl in Hslot; ltac1:(congruence) ];
    simpl in Hslot;
    lazy_match! Constr.type (Control.hyp @Hslot) with
    | context [ evt_stack_denotation_size ?g ?l ] =>
        destruct (evt_stack_denotation_size $g $l) as [[nL HL] | Hno] eqn:Hsz
          > [ try (rewrite Hsz in Hslot); cbv beta iota in Hslot
            | try (rewrite Hsz in Hslot); cbv beta iota in Hslot; ltac1:(congruence) ]
    end;
    eapply appraisal_nonce_slot in Hden' as [s [l [v [b [rest [[Hr Hlen] HY]]]]]] > [ | eauto | eauto | eapply HL ]; subst;
    rewrite nth_error_after in Hslot; invc Hslot;
    right; repeat eexists; ff; try assumption).
Qed.
