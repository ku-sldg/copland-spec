(** * Ordered Provenance Type Systems

    This module isolates the small algebraic structure used by the Copland
    provenance proofs.  A context contains one distinguished provenance input;
    an instance may allow that input to occur more than once (controlled
    contraction), once, or not at all (weakening).  Those policies belong to
    the concrete context grammar rather than this core interface. *)

From Stdlib Require Import Lia List.

Record ProvenanceStructure := {
  provenance_type : Type;
  context_type : Type;

  context_hole : context_type;
  context_plug : context_type -> provenance_type -> provenance_type;
  context_compose : context_type -> context_type -> context_type;

  context_plug_hole :
    forall P, context_plug context_hole P = P;
  context_plug_compose :
    forall outer inner P,
      context_plug (context_compose outer inner) P =
      context_plug outer (context_plug inner P)
}.

Arguments provenance_type _ : clear implicits.
Arguments context_type _ : clear implicits.
Arguments context_hole _ : assert.
Arguments context_plug _ _ _ : assert.
Arguments context_compose _ _ _ : assert.

(** The constructive view retains the context witnessing preservation.  This
    is the form used by Copland's existing [ordered_provenance] theorem. *)
Definition preservation_witness (S : ProvenanceStructure)
    (P Q : provenance_type S) : Type :=
  { C : context_type S | context_plug S C P = Q }.

(** The propositional view is convenient for ordinary relation-theoretic
    statements.  It is intentionally only an erasure of the stronger witness. *)
Definition preserves (S : ProvenanceStructure)
    (P Q : provenance_type S) : Prop :=
  exists C : context_type S, context_plug S C P = Q.

Definition witness_preserves (S : ProvenanceStructure)
    (P Q : provenance_type S)
    (H : preservation_witness S P Q) : preserves S P Q.
Proof.
  destruct H as [C HC].
  exists C.
  exact HC.
Defined.

Definition preservation_witness_refl (S : ProvenanceStructure)
    (P : provenance_type S) : preservation_witness S P P.
Proof.
  exists (context_hole S).
  apply context_plug_hole.
Defined.

Definition preservation_witness_trans (S : ProvenanceStructure)
    (P Q R : provenance_type S) :
    preservation_witness S P Q ->
    preservation_witness S Q R ->
    preservation_witness S P R.
Proof.
  intros [inner Hinner] [outer Houter].
  exists (context_compose S outer inner).
  rewrite context_plug_compose.
  rewrite Hinner.
  exact Houter.
Defined.

Theorem preserves_refl : forall S P, preserves S P P.
Proof.
  intros S P.
  apply witness_preserves.
  apply preservation_witness_refl.
Qed.

Theorem preserves_trans : forall S P Q R,
  preserves S P Q -> preserves S Q R -> preserves S P R.
Proof.
  intros S P Q R [inner Hinner] [outer Houter].
  exists (context_compose S outer inner).
  rewrite context_plug_compose.
  rewrite Hinner.
  exact Houter.
Qed.

(** An OPTS adds only a program language, a typing relation, and the central
    guarantee that every typing derivation constructs a provenance context. *)
Record OPTS (S : ProvenanceStructure) := {
  program_type : Type;
  opts_typed : provenance_type S -> program_type -> provenance_type S -> Type;
  opts_typing_preservation :
    forall P t Q,
      opts_typed P t Q -> preservation_witness S P Q
}.

Arguments program_type {_} _.
Arguments opts_typed {_} _ _ _ _.
Arguments opts_typing_preservation {_} _ _ _ _ _.

Theorem opts_typed_preserves : forall S (T : OPTS S) P t Q,
  opts_typed T P t Q -> preserves S P Q.
Proof.
  intros S T P t Q Htyped.
  apply witness_preserves.
  exact (opts_typing_preservation T P t Q Htyped).
Qed.

(** Optional relevance law.  It rules out contexts whose result is insensitive
    to the distinguished input, but is deliberately not required by [OPTS]. *)
Definition context_faithful (S : ProvenanceStructure) : Prop :=
  forall (C : context_type S) (P Q : provenance_type S),
    context_plug S C P = context_plug S C Q -> P = Q.

Theorem faithful_plug_distinct : forall S,
  context_faithful S ->
  forall (C : context_type S) (P Q : provenance_type S),
    P <> Q -> context_plug S C P <> context_plug S C Q.
Proof.
  intros S Hfaithful C P Q Hneq Heq.
  apply Hneq.
  exact (Hfaithful C P Q Heq).
Qed.

(** Optional accounting for uses of the distinguished provenance input.
    The multiplication law reflects substitution: composing [inner] into
    every use made by [outer] multiplies their use counts.  Positivity rules
    out weakening at the level of this accounting, while counts greater than
    one expose contraction.  The core [OPTS] record does not require either
    policy. *)
Record ContextUseAlgebra (S : ProvenanceStructure) := {
  context_uses : context_type S -> nat;
  context_uses_hole : context_uses (context_hole S) = 1;
  context_uses_compose :
    forall outer inner,
      context_uses (context_compose S outer inner) =
      context_uses outer * context_uses inner;
  context_uses_positive :
    forall C, 0 < context_uses C
}.

Arguments context_uses {_} _ _.
Arguments context_uses_hole {_} _.
Arguments context_uses_compose {_} _ _ _.
Arguments context_uses_positive {_} _ _.

Definition linear_context {S : ProvenanceStructure}
    (U : ContextUseAlgebra S) (C : context_type S) : Prop :=
  context_uses U C = 1.

Definition contracting_context {S : ProvenanceStructure}
    (U : ContextUseAlgebra S) (C : context_type S) : Prop :=
  1 < context_uses U C.

Theorem linear_context_compose_iff : forall S (U : ContextUseAlgebra S)
    outer inner,
  linear_context U (context_compose S outer inner) <->
  linear_context U outer /\ linear_context U inner.
Proof.
  intros S U outer inner.
  unfold linear_context.
  rewrite context_uses_compose.
  pose proof (context_uses_positive U outer).
  pose proof (context_uses_positive U inner).
  nia.
Qed.

Theorem contracting_context_compose_iff : forall S
    (U : ContextUseAlgebra S) outer inner,
  contracting_context U (context_compose S outer inner) <->
  contracting_context U outer \/ contracting_context U inner.
Proof.
  intros S U outer inner.
  unfold contracting_context.
  rewrite context_uses_compose.
  pose proof (context_uses_positive U outer).
  pose proof (context_uses_positive U inner).
  nia.
Qed.

Definition typing_relevance_witness {S : ProvenanceStructure}
    (U : ContextUseAlgebra S) (P Q : provenance_type S) : Type :=
  { C : context_type S |
      context_plug S C P = Q /\ 0 < context_uses U C }.

Definition opts_typed_relevance_witness : forall S (T : OPTS S)
    (U : ContextUseAlgebra S) P t Q,
  opts_typed T P t Q -> typing_relevance_witness U P Q.
Proof.
  intros S T U P t Q Htyped.
  destruct (opts_typing_preservation T P t Q Htyped) as [C HC].
  exists C.
  split.
  - exact HC.
  - apply context_uses_positive.
Defined.

(** Exchange is not prohibited by the core.  It can, however, be tested
    semantically for any pair of concrete contexts without adding an action
    language to the generic interface.  [first] followed by [second] is
    represented by [second] composed with [first]. *)
Definition contexts_commute (S : ProvenanceStructure)
    (first second : context_type S) : Prop :=
  forall P,
    context_plug S (context_compose S second first) P =
    context_plug S (context_compose S first second) P.

Definition contexts_noncommute (S : ProvenanceStructure)
    (first second : context_type S) : Prop :=
  exists P,
    context_plug S (context_compose S second first) P <>
    context_plug S (context_compose S first second) P.

Theorem contexts_noncommute_not_commute : forall S first second,
  contexts_noncommute S first second ->
  ~ contexts_commute S first second.
Proof.
  intros S first second [P Hneq] Hcommute.
  apply Hneq.
  apply Hcommute.
Qed.

(** Optional ranked capability.  A context may be observationally the identity;
    otherwise it must strictly grow the chosen structural rank.  This single
    law is enough for monotonicity and absence of provenance cycles. *)
Record RankedProvenance (S : ProvenanceStructure) := {
  provenance_rank : provenance_type S -> nat;
  context_rank_growth :
    forall (C : context_type S) (P : provenance_type S),
      context_plug S C P = P \/
      provenance_rank P < provenance_rank (context_plug S C P)
}.

Arguments provenance_rank {_} _ _.
Arguments context_rank_growth {_} _ _ _.

Theorem preserves_rank_monotone : forall S (R : RankedProvenance S) P Q,
  preserves S P Q -> provenance_rank R P <= provenance_rank R Q.
Proof.
  intros S R P Q [C HC].
  destruct (context_rank_growth R C P) as [Hsame | Hgrowth].
  - rewrite <- HC.
    rewrite Hsame.
    lia.
  - rewrite <- HC.
    lia.
Qed.

Theorem preserves_rank_positive : forall S (R : RankedProvenance S) P Q,
  preserves S P Q ->
  0 < provenance_rank R P ->
  0 < provenance_rank R Q.
Proof.
  intros S R P Q Hpres Hpositive.
  pose proof (preserves_rank_monotone S R P Q Hpres).
  lia.
Qed.

Theorem preserves_antisymmetric : forall S (R : RankedProvenance S) P Q,
  preserves S P Q -> preserves S Q P -> P = Q.
Proof.
  intros S R P Q HPQ HQP.
  destruct HPQ as [C HC].
  destruct (context_rank_growth R C P) as [Hsame | Hgrowth].
  - transitivity (context_plug S C P).
    + symmetry. exact Hsame.
    + exact HC.
  - rewrite HC in Hgrowth.
    pose proof (preserves_rank_monotone S R Q P HQP).
    lia.
Qed.

(** Optional algorithmic layer.  [FiniteAncestry] says that every source of
    an output under contextual preservation occurs in a finite, computable
    candidate list.  Together with decidability of an exact typing triple,
    this yields constructive backward typechecking. *)
Record FiniteAncestry (S : ProvenanceStructure) := {
  source_candidates : provenance_type S -> list (provenance_type S);
  source_candidates_complete :
    forall P Q,
      preserves S P Q -> In P (source_candidates Q)
}.

Arguments source_candidates {_} _ _.
Arguments source_candidates_complete {_} _ _ _ _.

Record DecidableTyping {S : ProvenanceStructure} (T : OPTS S) := {
  decide_typed :
    forall P t Q,
      opts_typed T P t Q + (opts_typed T P t Q -> False)
}.

Arguments decide_typed {_ _} _ _ _ _.

Fixpoint search_source_candidates {S : ProvenanceStructure}
    (T : OPTS S) (D : DecidableTyping T)
    (Q : provenance_type S) (t : program_type T)
    (candidates : list (provenance_type S))
    : { P : provenance_type S & opts_typed T P t Q }
      + (forall P,
          In P candidates -> opts_typed T P t Q -> False).
Proof.
  destruct candidates as [| candidate rest].
  - right.
    intros P Hin.
    inversion Hin.
  - destruct (decide_typed D candidate t Q) as [Htyped | Hnot_typed].
    + left.
      exists candidate.
      exact Htyped.
    + destruct (@search_source_candidates S T D Q t rest)
        as [Hfound | Hnot_found].
      * left. exact Hfound.
      * right.
        intros P [Heq | Hin] Htyped.
        -- subst P. exact (Hnot_typed Htyped).
        -- exact (Hnot_found P Hin Htyped).
Defined.

Definition opts_reverse_typecheck : forall S (T : OPTS S),
    FiniteAncestry S -> DecidableTyping T ->
    forall Q t,
      { P : provenance_type S & opts_typed T P t Q }
      + (forall P, opts_typed T P t Q -> False).
Proof.
  intros S T F D Q t.
  destruct
    (search_source_candidates T D Q t (source_candidates F Q))
    as [Hfound | Hnot_found].
  - left. exact Hfound.
  - right.
    intros P Htyped.
    apply (Hnot_found P).
    + apply (source_candidates_complete F P Q).
      eapply opts_typed_preserves.
      exact Htyped.
    + exact Htyped.
Defined.
