(** * Copland as an Ordered Provenance Type System

    This file is deliberately an adapter.  The existing Copland evidence,
    context, typing, normalization, and executable definitions remain
    unchanged in [TypeSys], [Normalize], and [Term_Defs]. *)

From CoplandSpec Require Import
  OrderedProvenance ProvenanceDirectedVerification Term_Defs_Core
  Term_Defs TypeSys TypeSys_Eval.

Definition CoplandProvenanceStructure : ProvenanceStructure :=
  {| provenance_type := EvidenceT;
     context_type := EvContext;
     context_hole := Hole;
     context_plug := plug;
     context_compose := compose;
     context_plug_hole := fun P => eq_refl;
     context_plug_compose := plug_compose |}.

(** The generic constructive witness is exactly Copland's existing ordered
    provenance relation; these conversions are lossless. *)
Definition copland_witness_to_ordered : forall P Q,
  preservation_witness CoplandProvenanceStructure P Q ->
  ordered_provenance P Q.
Proof.
  intros P Q H.
  exact H.
Defined.

Definition copland_ordered_to_witness : forall P Q,
  ordered_provenance P Q ->
  preservation_witness CoplandProvenanceStructure P Q.
Proof.
  intros P Q H.
  exact H.
Defined.

Theorem copland_preserves_iff_ordered_inhabited : forall P Q,
  preserves CoplandProvenanceStructure P Q <->
  inhabited (ordered_provenance P Q).
Proof.
  intros P Q.
  split.
  - intros [C HC].
    constructor.
    exists C.
    exact HC.
  - intros [[C HC]].
    exists C.
    exact HC.
Qed.

(** [str_provenance] is the concrete inductive presentation of the same
    relation.  Its unused [G] parameter is retained for compatibility. *)
Theorem copland_preserves_iff_structural : forall G P Q,
  preserves CoplandProvenanceStructure P Q <->
  inhabited (str_provenance G P Q).
Proof.
  intros G P Q.
  split.
  - intros [C HC].
    constructor.
    apply ordered_provenance_impl_str_provenance.
    exists C.
    exact HC.
  - intros [Hstruct].
    destruct (str_provenance_impl_ordered_provenance G P Q Hstruct)
      as [C HC].
    exists C.
    exact HC.
Qed.

Definition CoplandOPTS (G : GlobalContext) (p : Plc)
    : OPTS CoplandProvenanceStructure :=
  @Build_OPTS CoplandProvenanceStructure Term (typeof G p)
    (fun P t Q Htyped =>
       copland_ordered_to_witness P Q
         (typeof_ordered_provenance G p P t Q Htyped)).

Arguments CoplandOPTS G p : clear implicits.

Theorem copland_typing_preserves : forall G p P t Q,
  typeof G p P t Q -> preserves CoplandProvenanceStructure P Q.
Proof.
  intros G p P t Q Htyped.
  eapply
    (@opts_typed_preserves CoplandProvenanceStructure
       (CoplandOPTS G p)).
  exact Htyped.
Qed.

(** Every Copland context either acts as the identity or strictly increases
    structural depth.  In particular, there are no provenance cycles. *)
Lemma copland_context_depth_growth : forall C P,
  plug C P = P \/ EvidenceT_depth P < EvidenceT_depth (plug C P).
Proof.
  ltac1:(induction C as
    [
    | C IH
    | C IH
    | C1 IH1 C2 IH2
    | C IH fixed
    | fixed C IH
    | p params C IH
    ]); intros P; cbn.
  - left. reflexivity.
  - right.
    destruct (IH P) as [Heq | Hlt].
    + rewrite Heq. lia.
    + lia.
  - right.
    destruct (IH P) as [Heq | Hlt].
    + rewrite Heq. lia.
    + lia.
  - right.
    destruct (IH1 P) as [Heq | Hlt].
    + rewrite Heq.
      pose proof
        (Nat.le_max_l (EvidenceT_depth P) (EvidenceT_depth (plug C2 P))).
      lia.
    + pose proof
        (Nat.le_max_l
           (EvidenceT_depth (plug C1 P)) (EvidenceT_depth (plug C2 P))).
      lia.
  - right.
    destruct (IH P) as [Heq | Hlt].
    + rewrite Heq.
      pose proof
        (Nat.le_max_l (EvidenceT_depth P) (EvidenceT_depth fixed)).
      lia.
    + pose proof
        (Nat.le_max_l (EvidenceT_depth (plug C P)) (EvidenceT_depth fixed)).
      lia.
  - right.
    destruct (IH P) as [Heq | Hlt].
    + rewrite Heq.
      pose proof
        (Nat.le_max_r (EvidenceT_depth fixed) (EvidenceT_depth P)).
      lia.
    + pose proof
        (Nat.le_max_r (EvidenceT_depth fixed) (EvidenceT_depth (plug C P))).
      lia.
  - right.
    destruct (IH P) as [Heq | Hlt].
    + rewrite Heq. lia.
    + lia.
Qed.

Definition CoplandRankedProvenance :
    RankedProvenance CoplandProvenanceStructure :=
  @Build_RankedProvenance CoplandProvenanceStructure
    EvidenceT_depth copland_context_depth_growth.

Theorem copland_preserves_depth : forall P Q,
  preserves CoplandProvenanceStructure P Q ->
  EvidenceT_depth P <= EvidenceT_depth Q.
Proof.
  intros P Q Hpres.
  exact
    (@preserves_rank_monotone CoplandProvenanceStructure
       CoplandRankedProvenance P Q Hpres).
Qed.

Theorem copland_preserves_antisymmetric : forall P Q,
  preserves CoplandProvenanceStructure P Q ->
  preserves CoplandProvenanceStructure Q P ->
  P = Q.
Proof.
  intros P Q HPQ HQP.
  exact
    (@preserves_antisymmetric CoplandProvenanceStructure
       CoplandRankedProvenance P Q HPQ HQP).
Qed.

Theorem copland_context_faithful :
  context_faithful CoplandProvenanceStructure.
Proof.
  unfold context_faithful.
  cbn.
  intros C.
  ltac1:(induction C as
    [
    | C IH
    | C IH
    | C1 IH1 C2 IH2
    | C IH fixed
    | fixed C IH
    | p params C IH
    ]); intros P Q Heq; cbn in Heq.
  - exact Heq.
  - inversion Heq. apply IH. assumption.
  - inversion Heq. apply IH. assumption.
  - inversion Heq. apply IH1. assumption.
  - inversion Heq. apply IH. assumption.
  - inversion Heq. apply IH. assumption.
  - inversion Heq. apply IH. assumption.
Qed.

(** Multiplicity is deliberately instance-local: it counts occurrences of the
    distinguished input variable in a Copland context. *)
Fixpoint copland_context_holes (C : EvContext) : nat :=
  match C with
  | Hole => 1
  | Ctx_Left C' => copland_context_holes C'
  | Ctx_Right C' => copland_context_holes C'
  | Ctx_Split_Branch C1 C2 =>
      copland_context_holes C1 + copland_context_holes C2
  | Ctx_Split_Left C' _ => copland_context_holes C'
  | Ctx_Split_Right _ C' => copland_context_holes C'
  | Ctx_Asp _ _ C' => copland_context_holes C'
  end.

Fixpoint copland_context_contracts (C : EvContext) : bool :=
  match C with
  | Hole => false
  | Ctx_Left C' => copland_context_contracts C'
  | Ctx_Right C' => copland_context_contracts C'
  | Ctx_Split_Branch _ _ => true
  | Ctx_Split_Left C' _ => copland_context_contracts C'
  | Ctx_Split_Right _ C' => copland_context_contracts C'
  | Ctx_Asp _ _ C' => copland_context_contracts C'
  end.

Lemma copland_context_holes_compose : forall outer inner,
  copland_context_holes (compose outer inner) =
  copland_context_holes outer * copland_context_holes inner.
Proof.
  induction outer; intros inner; cbn;
    rewrite ?IHouter, ?IHouter1, ?IHouter2; lia.
Qed.

Lemma copland_context_holes_positive : forall C,
  1 <= copland_context_holes C.
Proof.
  induction C; cbn; lia.
Qed.

Definition CoplandContextUseAlgebra :
    ContextUseAlgebra CoplandProvenanceStructure :=
  @Build_ContextUseAlgebra CoplandProvenanceStructure
    copland_context_holes eq_refl copland_context_holes_compose
    copland_context_holes_positive.

(** A typing derivation therefore supplies a context in which the input occurs
    at least once.  This is the syntactic, context-grammar form of relevance. *)
Theorem copland_typing_has_relevant_context : forall G p P t Q,
  typeof G p P t Q ->
  { C : EvContext |
      plug C P = Q /\ 1 <= copland_context_holes C }.
Proof.
  intros G p P t Q Htyped.
  assert (Hordered : ordered_provenance P Q).
  { eapply typeof_ordered_provenance. exact Htyped. }
  destruct Hordered as [C HC].
  exists C. split.
  - exact HC.
  - apply copland_context_holes_positive.
Defined.

Theorem copland_contraction_is_explicit : forall C,
  1 < copland_context_holes C <-> copland_context_contracts C = true.
Proof.
  ltac1:(induction C as
    [
    | C IH
    | C IH
    | C1 IH1 C2 IH2
    | C IH fixed
    | fixed C IH
    | p params C IH
    ]); cbn.
  - split.
    + lia.
    + discriminate.
  - exact IH.
  - exact IH.
  - split.
    + intros _. reflexivity.
    + intros _.
      pose proof (copland_context_holes_positive C1).
      pose proof (copland_context_holes_positive C2).
      lia.
  - exact IH.
  - exact IH.
  - exact IH.
Qed.

(** Two distinct ASP contexts provide a concrete failure of exchange.  This
    connects Copland's constructor-level order sensitivity to the generic
    semantic notion without putting ASP identifiers in the OPTS core. *)
Theorem copland_asp_contexts_noncommute : forall p ps1 ps2,
  ps1 <> ps2 ->
  contexts_noncommute CoplandProvenanceStructure
    (Ctx_Asp p ps1 Hole) (Ctx_Asp p ps2 Hole).
Proof.
  intros p ps1 ps2 Hneq.
  exists mt_evt.
  cbn.
  congruence.
Qed.

Lemma evt_stack_denotation_positive_depth : forall G P n,
  evt_stack_denotation G P n ->
  1 <= n ->
  0 < EvidenceT_depth P.
Proof.
  intros G P n Hden Hpositive.
  destruct P; cbn; try lia.
  inversion Hden.
  lia.
Qed.

Corollary copland_no_weakening : forall G p P t Q n,
  typeof G p P t Q ->
  evt_stack_denotation G P n ->
  1 <= n ->
  Q <> mt_evt.
Proof.
  intros G p P t Q n Htyped Hden Hpositive Heq.
  assert (Hpres : preserves CoplandProvenanceStructure P Q).
  { eapply copland_typing_preserves. exact Htyped. }
  pose proof
    (evt_stack_denotation_positive_depth G P n Hden Hpositive) as HPpositive.
  pose proof
    (@preserves_rank_positive CoplandProvenanceStructure
       CoplandRankedProvenance P Q Hpres HPpositive) as HQpositive.
  subst Q.
  cbn in HQpositive.
  lia.
Qed.

Theorem copland_null_untypeable : forall G p P Q,
  typeof G p P (asp NULL) Q -> False.
Proof.
  intros G p P Q Htyped.
  inversion Htyped.
Qed.

(** Copland's existing [all_prov_sources] lemma is exactly the finite-ancestry
    condition needed for generic backward typechecking. *)
Lemma copland_source_candidates_complete : forall (G : GlobalContext) P Q,
  preserves CoplandProvenanceStructure P Q ->
  In P (all_prov_sources Q).
Proof.
  intros G P Q [C HC].
  apply (in_all_prov_sources G P Q).
  apply ordered_provenance_impl_str_provenance.
  exists C.
  exact HC.
Qed.

Definition CoplandFiniteAncestry (G : GlobalContext) :
    FiniteAncestry CoplandProvenanceStructure :=
  @Build_FiniteAncestry CoplandProvenanceStructure all_prov_sources
    (copland_source_candidates_complete G).

Definition copland_decide_typed (G : GlobalContext) (p : Plc) :
  forall P trm Q,
    typeof G p P trm Q + (typeof G p P trm Q -> False).
Proof.
  intros P trm Q.
  destruct (typeof_fix G p trm P) as [[Q' Htyped] | Hnot_typed].
  - destruct (dec_eq Q' Q) as [Heq | Hneq].
    + subst Q'. left. exact Htyped.
    + right. intros Htyped'.
      apply Hneq.
      symmetry.
      exact (typeof_deterministic G trm p P Q Q' Htyped' Htyped).
  - right. intros Htyped.
    exact (Hnot_typed Q Htyped).
Defined.

Definition CoplandDecidableTyping (G : GlobalContext) (p : Plc) :
    DecidableTyping (CoplandOPTS G p) :=
  @Build_DecidableTyping CoplandProvenanceStructure (CoplandOPTS G p)
    (copland_decide_typed G p).

Definition copland_reverse_typecheck : forall G p Q t,
  { P : EvidenceT & typeof G p P t Q }
  + (forall P, typeof G p P t Q -> False) :=
  fun G p Q t =>
    @opts_reverse_typecheck CoplandProvenanceStructure
      (CoplandOPTS G p) (CoplandFiniteAncestry G)
      (CoplandDecidableTyping G p) Q t.

(** Small regression cases exercise both outcomes of the generic search. *)
Definition copland_reverse_appr_mt_finds_source : forall G p,
  { P : EvidenceT & typeof G p P (asp APPR) mt_evt }.
Proof.
  intros G p.
  destruct (copland_reverse_typecheck G p mt_evt (asp APPR))
    as [Hfound | Hnot_found].
  - exact Hfound.
  - apply False_rect.
    apply (Hnot_found mt_evt).
    apply tc_appr_mt.
    reflexivity.
Defined.

Definition copland_reverse_null_refutes : forall G p Q P,
  typeof G p P (asp NULL) Q -> False.
Proof.
  intros G p Q.
  destruct (copland_reverse_typecheck G p Q (asp NULL))
    as [[source Htyped] | Hnot_found].
  - inversion Htyped.
  - exact Hnot_found.
Defined.

(** CSA/APPR form the optional provenance-directed verification layer. *)
Definition CoplandPDV (G : GlobalContext) (p : Plc) :
    ProvenanceDirectedVerification (CoplandOPTS G p) :=
  @Build_ProvenanceDirectedVerification
    CoplandProvenanceStructure (CoplandOPTS G p)
    (ContextSupportsAppr G) (asp APPR)
    (fun P Q Htyped => CSA_appraisal_sound G p P Q Htyped)
    (fun P Hsupports => CSA_appraisal_complete G P Hsupports p).

Arguments CoplandPDV G p : clear implicits.

Definition copland_decide_verification_support (G : GlobalContext) :
  forall P,
    ContextSupportsAppr G P
    + (ContextSupportsAppr G P -> False).
Proof.
  intros P.
  destruct (CSA_dec G P) as [Hsupports | Hunsupported].
  - left. exact Hsupports.
  - right. exact Hunsupported.
Defined.

Definition CoplandDecidableVerificationSupport
    (G : GlobalContext) (p : Plc) :
    DecidableVerificationSupport (CoplandPDV G p) :=
  @Build_DecidableVerificationSupport
    CoplandProvenanceStructure (CoplandOPTS G p) (CoplandPDV G p)
    (copland_decide_verification_support G).

Definition copland_synthesize_appr_typing : forall G p P,
  { Q : EvidenceT & typeof G p P (asp APPR) Q }
  + (forall Q, typeof G p P (asp APPR) Q -> False) :=
  fun G p P =>
    @synthesize_verifier_typing CoplandProvenanceStructure
      (CoplandOPTS G p) (CoplandPDV G p)
      (CoplandDecidableVerificationSupport G p) P.

Definition copland_synthesize_appr_mt : forall G p,
  { Q : EvidenceT & typeof G p mt_evt (asp APPR) Q }.
Proof.
  intros G p.
  destruct (copland_synthesize_appr_typing G p mt_evt)
    as [Htyped | Hnot_typed].
  - exact Htyped.
  - apply False_rect.
    apply (Hnot_typed mt_evt).
    apply tc_appr_mt.
    reflexivity.
Defined.

Definition CoplandExecutablePDV (G : GlobalContext) (p : Plc) :
    ExecutablePDV (CoplandPDV G p) :=
  @Build_ExecutablePDV
    CoplandProvenanceStructure (CoplandOPTS G p) (CoplandPDV G p)
    (Result EvidenceT string) (fun Q => res Q) (appr_procedure G p)
    (fun P Q Htyped => typeof_appr_sound G p P Q Htyped).

Arguments CoplandExecutablePDV G p : clear implicits.

Corollary copland_supported_verification_runs : forall G p P,
  ContextSupportsAppr G P ->
  { Q : EvidenceT & appr_procedure G p P = res Q }.
Proof.
  intros G p P Hsupports.
  exact
    (@supported_verification_runs
       CoplandProvenanceStructure (CoplandOPTS G p)
       (CoplandPDV G p) (CoplandExecutablePDV G p) P Hsupports).
Qed.
