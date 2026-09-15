(** * Progress, Preservation, and Normalization for Provenance Rewrites

    The generic rewrite spine for an OPTS instance.  A provenance structure
    is equipped with a binary reduction relation [step] on provenance values
    plus witnesses of its classical behavior:

    - [progress]: every value is either a normal form or reduces in one step
      (constructively, supplied by an instance via [decide_step]);
    - [preservation]: an admissible typing relation, defined as a
      [step_invariant] family of predicates, is preserved along reduction;
    - [normalization]: local confluence plus a noetherian chain condition
      gives unique normal forms via the standard abstract-rewriting
      Newman lemma (imported from Stdlib, not re-proved here).

    [preserves_reduction] is the OPTS-specific admissibility law: an
    admissible typing family survives reduction.  Copland discharges it
    through its canonical-input typing bridge; the build instance discharges
    it trivially because its step relation is empty. *)

From Stdlib Require Import Relations Relation_Operators.
From Stdlib Require Import Sets.Relations_1 Sets.Relations_2 Sets.Relations_2_facts.
From Stdlib Require Import Sets.Relations_3 Sets.Relations_3_facts.

Import Relation_Operators.

Section Reduction.

Context {Prov : Type}.

Variable step : Prov -> Prov -> Prop.

(** Reflexive-transitive closure on the relation. *)

Definition star := Relations_2.Rstar Prov step.

Lemma star_refl : forall a, star a a.
Proof.
  intros a.
  unfold star.
  exact (@Relations_2.Rstar_0 Prov step a).
Qed.

Lemma star_trans : forall a b c,
  star a b -> star b c -> star a c.
Proof.
  intros a b c Hab Hbc.
  unfold star in *.
  exact (Relations_2_facts.Rstar_transitive Prov step a b c Hab Hbc).
Qed.

Definition joinable (a b : Prov) : Prop :=
  exists c, star a c /\ star b c.

Definition local_confluence : Prop :=
  Sets.Relations_3.Locally_confluent Prov step.

Definition confluent : Prop :=
  Sets.Relations_3.Confluent Prov step.

Definition noetherian_reduction : Prop :=
  Sets.Relations_3.Noetherian Prov step.

Definition well_founded_reduction : Prop :=
  forall a : Prov, Acc (fun x y => step y x) a.

Definition strongly_normalizing := well_founded_reduction.

Definition normal (a : Prov) : Prop :=
  forall b, ~ step a b.

Definition reachable (a b : Prov) : Prop := star a b.

(** Progress: a provenance is either a normal form or reduces.  The
    constructive decider form is stated here and discharged by an instance. *)

Definition progress : Prop :=
  forall a, normal a \/ exists b, step a b.

Definition decidable_progress : Type :=
  forall a, { normal a } + { exists b, step a b }.

Definition preserves_reduction (P : Prov -> Prop) : Prop :=
  forall a b, step a b -> P a -> P b.

(** The imported Newman lemma has exactly the classical shape: noetherian
    plus locally confluent implies confluent. *)

Theorem newman : noetherian_reduction -> local_confluence -> confluent.
Proof.
  exact (@Sets.Relations_3_facts.Newman Prov step).
Qed.

(** Well-foundedness in the [Acc] sense implies the noetherian chain
    condition used by the imported Newman lemma. *)

Theorem well_founded_implies_noetherian :
  well_founded_reduction -> noetherian_reduction.
Proof.
  intros Hwf a.
  induction (Hwf a) as [a _ IHa].
  constructor.
  intros b Hab.
  apply IHa.
  exact Hab.
Qed.

Theorem newman_wf : well_founded_reduction -> local_confluence -> confluent.
Proof.
  intros Hwf Hlc.
  eapply newman.
  - exact (well_founded_implies_noetherian Hwf).
  - exact Hlc.
Qed.

(** A canonical form is a normal form reachable from a given provenance. *)

Definition canonical (a n : Prov) : Prop :=
  star a n /\ normal n.

Theorem canonical_forms_unique :
  confluent ->
  forall a n1 n2,
    canonical a n1 -> canonical a n2 -> n1 = n2.
Proof.
  intros Hconf a n1 n2 [Ha1 Hn1] [Ha2 Hn2].
  destruct (Hconf a n1 n2 Ha1 Ha2) as [w [Hn1w Hn2w]].
  inversion Hn1w as [| y z Hstep Hrest]; subst.
  - inversion Hn2w as [| y' z' Hstep' Hrest']; subst.
    + reflexivity.
    + exfalso. apply (Hn2 y' Hstep').
  - exfalso. apply (Hn1 y Hstep).
Qed.

End Reduction.
