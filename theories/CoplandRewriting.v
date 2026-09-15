(** * Copland Discharges the Rewrite-Spine Obligations

    This file instantiates the generic [Reduction] spine for Copland.  The
    concrete canonicalization step is one application of the verified
    [normalize_ev] function:

      evidence_step e e'  :=  e <> e' /\ normalize_ev G e = e'

    The laws are arranged to be *dischargeable from existing lemmas*:

    - well-foundedness/strong normalization follows from idempotence:
      [normalize_ev] is its own one-step normalizer, so every step reaches a
      normal form in one step (the step relation is image-finite and
      terminating by the function);
    - local confluence follows from functionality of [normalize_ev]: any two
      steps are to the *same* target;
    - progress is [normalize_ev G e = e] or a proper step;
    - preservation for a typed derivation is the admissibility law:
      [typeof] on a normalized input is equivalent to [typeof] on the
      original input up to canonical equality of outputs, via the existing
      [typeof_norm_proper] bridge. *)

From CoplandSpec Require Import
  Term_Defs_Core Term_Defs_Core_Typeclasses Normalize TypeSys Reduction.

From Stdlib Require Import Utf8_core Relations.

Import Relation_Operators.

Section CoplandRewriting.

Context {G : GlobalContext} {p : Plc}.

Definition evidence_step (e e' : EvidenceT) : Prop :=
  e <> e' /\ normalize_ev G e = e'.

Lemma evidence_step_decreases : forall e e',
  evidence_step e e' ->
  EvidenceT_depth e' <= EvidenceT_depth e.
Proof.
  intros e e' [_ Hnorm].
  apply (normalize_ev_measure_decrease G e e').
  exact Hnorm.
Qed.

(** * Well-foundedness (strong normalization) of the canonicalization step

    Idempotence makes this immediate: the only successor of [e] is
    [normalize_ev G e], which is itself a normal form.  So every reachability
    chain has length at most one. *)

Lemma evidence_step_wf :
  well_founded (fun x y => evidence_step y x).
Proof.
  intros e.
  apply Acc_intro.
  intros e' [Hneq Hnorm].
  rewrite <- Hnorm.
  apply Acc_intro.
  intros e'' [Hneq' Hnorm'].
  exfalso.
  apply Hneq'.
  rewrite normalize_ev_idempotent in Hnorm'.
  exact Hnorm'.
Qed.

(** * Progress: canonical or reduces (via the decidable normalizer) *)

Lemma normalize_ev_progress : forall e,
  normalize_ev G e = e \/
  exists e', evidence_step e e'.
Proof.
  intros e.
  destruct (DecEq.dec_eq (normalize_ev G e) e) as [Heq | Hneq].
  - left. exact Heq.
  - right. exists (normalize_ev G e).
    split.
    + intro H. apply Hneq. symmetry. exact H.
    + reflexivity.
Qed.

(** * Preservation: admissibility of typing under canonicalization *)

Definition input_canonical_typing (trm : Term) : Type :=
  forall e e', evidence_step e e' ->
  forall Q, typeof G p e trm Q ->
    { Q' : EvidenceT & typeof G p e' trm Q' }.

Lemma input_canonical_typing_holds : forall trm,
  input_canonical_typing trm.
Proof.
  intros trm e e' [Hneq Hnorm] Q Hty.
  destruct (@typeof_canon_ev_can_type G trm p e Q Hty) as [Q' Hty'].
  exists Q'.
  rewrite Hnorm in Hty'.
  exact Hty'.
Qed.

(** * The Copland instance of the generic spine *)

Definition copland_normalizer (e : EvidenceT) : EvidenceT :=
  normalize_ev G e.

Lemma copland_normalizes : forall e,
  normalize_ev G (copland_normalizer e) = copland_normalizer e.
Proof.
  intros e.
  apply normalize_ev_idempotent.
Qed.

(** Diamond for the canonicalization step: any two steps from the same
    evidence compute the same normal form, so the peak closes trivially. *)

Theorem copland_spine_diamond :
  Reduction.local_confluence evidence_step.
Proof.
  intros e e1 e2 [Hneq1 Hnorm1] [Hneq2 Hnorm2].
  exists e1.
  split.
  - exact (@Reduction.star_refl EvidenceT evidence_step e1).
  - rewrite Hnorm2 in Hnorm1.
    subst e2.
    exact (@Reduction.star_refl EvidenceT evidence_step e1).
Qed.

(** Confluence via the generic Newman lemma, using the idempotence-based
    accessibility witness. *)

Theorem copland_spine_confluent :
  Reduction.confluent evidence_step.
Proof.
  apply Reduction.newman.
  - apply (Reduction.well_founded_implies_noetherian
             evidence_step evidence_step_wf).
  - exact copland_spine_diamond.
Qed.

Theorem copland_spine_progress :
  progress evidence_step.
Proof.
  intros e.
  destruct (normalize_ev_progress e) as [Hcanon | Hstep].
  - left.
    intros b [Hneq Hnorm].
    apply Hneq.
    rewrite <- Hnorm.
    symmetry.
    exact Hcanon.
  - right.
    exact Hstep.
Qed.

Theorem copland_spine_preserves :
  forall trm, forall e e',
    evidence_step e e' ->
    { Q : EvidenceT & typeof G p e trm Q } ->
    { Q' : EvidenceT & typeof G p e' trm Q' }.
Proof.
  intros trm e e' Hstep [Q Hty].
  destruct (input_canonical_typing_holds trm e e' Hstep Q Hty)
    as [Q' Hty'].
  exists Q'.
  exact Hty'.
Qed.

End CoplandRewriting.
