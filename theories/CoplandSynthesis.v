
From Stdlib Require Import Utf8_core.

(** * Copland Instantiates the Dual-Synthesis Apex

    Copland already has both partial synthesizers required by the generic
    [DualSynthesis] theory:

    - [typeof_fix] decides, for each input evidence and program, either an
      output with a typing witness or a refutation of all outputs;
    - [copland_reverse_typecheck] decides, for each requested output and
      program, either a source with a typing witness or a refutation of all
      sources.

    The two decision procedures are the polarities of the same proof-relevant
    typing relation.  This file exposes them as paper-facing theorems and
    proves the forward deterministic decider. *)

From CoplandSpec Require Import
  Term_Defs_Core Term_Defs_Core_Typeclasses TypeSys CoplandOPTS DualSynthesis.

From Stdlib Require Import Utf8_core.

Section CoplandSynthesis.

Context {G : GlobalContext} {p : Plc}.

Definition copland_synthesis_relation (trm : Term)
    : EvidenceT -> EvidenceT -> Type :=
  fun e Q => typeof G p e trm Q.

Theorem copland_forward_synthesis (trm : Term) (e : EvidenceT) :
  { Q : EvidenceT & copland_synthesis_relation trm e Q }
  + (forall Q, copland_synthesis_relation trm e Q -> False).
Proof.
  intros.
  destruct (typeof_fix G p trm e) as [[Q HQ] | Hno].
  - left. exists Q. unfold copland_synthesis_relation. exact HQ.
  - right. intros Q Hty.
    unfold copland_synthesis_relation in Hty.
    exact (Hno Q Hty).
Qed.

Theorem copland_inverse_synthesis (trm : Term) (Q : EvidenceT) :
  { e : EvidenceT & copland_synthesis_relation trm e Q }
  + (forall e, copland_synthesis_relation trm e Q -> False).
Proof.
  intros.
  destruct (copland_reverse_typecheck G p Q trm) as [[e He] | Hno].
  - left. exists e. unfold copland_synthesis_relation. exact He.
  - right. intros e Hty.
    unfold copland_synthesis_relation in Hty.
    exact (Hno e Hty).
Qed.

(** The apex: typing membership is decidable by the deterministic forward
    synthesis.  The two poles are not made into a record to avoid
    overfitting the generic [InvertibleSynthesis] universe. *)

Theorem copland_decide_typing (trm : Term) (e Q : EvidenceT) :
  typeof G p e trm Q + (typeof G p e trm Q -> False).
Proof.
  intros.
  destruct (copland_forward_synthesis trm e) as [[Q' HQ'] | Hno].
  - destruct (DecEq.dec_eq Q' Q) as [Heq | Hneq].
    + left. rewrite Heq in HQ'. exact HQ'.
    + right. intros Hty.
      apply Hneq. symmetry.
      exact (typeof_deterministic G trm p e Q Q' Hty HQ').
  - right.
    intros Hty.
    exact (Hno Q Hty).
Qed.

End CoplandSynthesis.
