(** * Provenance-directed verification

    Verification is an optional layer over an OPTS.  The base provenance
    structure says nothing about which histories are verifiable or how a
    verifier executes. *)

From CoplandSpec Require Import OrderedProvenance.

Record ProvenanceDirectedVerification
    {S : ProvenanceStructure} (T : OPTS S) := {
  supports_verification : provenance_type S -> Type;
  verifier_program : program_type T;

  verification_sound :
    forall P Q,
      opts_typed T P verifier_program Q -> supports_verification P;

  verification_complete :
    forall P,
      supports_verification P ->
      { Q : provenance_type S &
        opts_typed T P verifier_program Q }
}.

Arguments supports_verification {_ _} _ _.
Arguments verifier_program {_ _} _.
Arguments verification_sound {_ _} _ _ _ _.
Arguments verification_complete {_ _} _ _ _.

(** An executable verifier may use any result/error representation.  [success]
    embeds a successful provenance result into that representation, allowing
    Copland to retain its existing [Result EvidenceT string] interface. *)
Record ExecutablePDV
    {S : ProvenanceStructure} {T : OPTS S}
    (D : ProvenanceDirectedVerification T) := {
  verification_outcome : Type;
  verification_success : provenance_type S -> verification_outcome;
  verify : provenance_type S -> verification_outcome;

  verification_agrees :
    forall P Q,
      opts_typed T P (verifier_program D) Q ->
      verify P = verification_success Q
}.

Arguments verification_outcome {_ _ _} _.
Arguments verification_success {_ _ _} _ _.
Arguments verify {_ _ _} _ _.
Arguments verification_agrees {_ _ _} _ _ _ _.

Theorem supported_verification_runs :
  forall S (T : OPTS S) (D : ProvenanceDirectedVerification T)
         (E : ExecutablePDV D) P,
    supports_verification D P ->
    { Q : provenance_type S &
      verify E P = verification_success E Q }.
Proof.
  intros S T D E P Hsupports.
  destruct (verification_complete D P Hsupports) as [Q Htyped].
  exists Q.
  exact (verification_agrees E P Q Htyped).
Qed.

(** Decidability of support is an optional algorithmic capability.  Combined
    with the PDV soundness/completeness characterization, it synthesizes the
    statically typed verifier output or refutes every such typing derivation.
    It remains separate from executable agreement. *)
Record DecidableVerificationSupport
    {S : ProvenanceStructure} {T : OPTS S}
    (D : ProvenanceDirectedVerification T) := {
  decide_verification_support :
    forall P,
      supports_verification D P
      + (supports_verification D P -> False)
}.

Arguments decide_verification_support {_ _ _} _ _.

Definition synthesize_verifier_typing :
  forall S (T : OPTS S) (D : ProvenanceDirectedVerification T),
    DecidableVerificationSupport D ->
    forall P,
      { Q : provenance_type S &
        opts_typed T P (verifier_program D) Q }
      + (forall Q,
          opts_typed T P (verifier_program D) Q -> False).
Proof.
  intros S T D V P.
  destruct (decide_verification_support V P) as [Hsupports | Hunsupported].
  - left.
    exact (verification_complete D P Hsupports).
  - right.
    intros Q Htyped.
    apply Hunsupported.
    exact (verification_sound D P Q Htyped).
Defined.
