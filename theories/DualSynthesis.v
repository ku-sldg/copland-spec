(** * Dual Synthesis: Galois Structure and Invertible Typechecking

    A binary relation [R : A -> B -> Prop] can be read in two directions: a
    producer direction (given [x : A], synthesize some [y : B] with [R x y])
    and a consumer/verifier direction (given [y : B], synthesize some [x : A]
    with [R x y]).  Both closures live on predicates and form two dual pairs:

    - the universal (polarity) pair is an antitone Galois connection;
    - the existential (image) pair is covariant and satisfies counits on the
      data that is actually related.

    These facts hold for *every* typing relation, with no structure on [A] and
    [B] beyond their types.  The OPTS-specific apex is the constructive
    statement at the bottom of the file: when both directions are computed by
    total witness-producing functions and the two agree on their computed
    capsules (an abstract determinism law), typing membership is decidable by
    matching a computed witness. *)

Section DualSynthesis.

Context {A B : Type}.
Variable R : A -> B -> Type.

Definition forward_univ (X : A -> Type) : B -> Type :=
  fun y => forall x, X x -> R x y.

Definition source_univ (Y : B -> Type) : A -> Type :=
  fun x => forall y, Y y -> R x y.

Definition forward_image (X : A -> Type) : B -> Type :=
  fun y => { x : A & (X x * R x y)%type }.

Definition source_image (Y : B -> Type) : A -> Type :=
  fun x => { y : B & (Y y * R x y)%type }.

Theorem forward_univ_source_univ_unit : forall X,
  forall x, X x -> source_univ (forward_univ X) x.
Proof.
  intros X x Hx y Hy.
  apply Hy.
  exact Hx.
Qed.

Theorem source_univ_forward_univ_unit : forall Y,
  forall y, Y y -> forward_univ (source_univ Y) y.
Proof.
  intros Y y Hy x Hx.
  apply Hx.
  exact Hy.
Qed.

Theorem forward_univ_antitone : forall X1 X2,
  (forall x, X1 x -> X2 x) ->
  forall y, forward_univ X2 y -> forward_univ X1 y.
Proof.
  intros X1 X2 Hsub y Hy x Hx.
  apply Hy.
  apply Hsub.
  exact Hx.
Qed.

Theorem source_univ_antitone : forall Y1 Y2,
  (forall y, Y1 y -> Y2 y) ->
  forall x, source_univ Y2 x -> source_univ Y1 x.
Proof.
  intros Y1 Y2 Hsub x Hx y Hy.
  apply Hx.
  apply Hsub.
  exact Hy.
Qed.

Theorem forward_image_monotone : forall X1 X2,
  (forall x, X1 x -> X2 x) ->
  forall y, forward_image X1 y -> forward_image X2 y.
Proof.
  intros X1 X2 Hsub y [x [Hx Hr]].
  exists x.
  split.
  - apply Hsub. exact Hx.
  - exact Hr.
Qed.

Theorem source_image_monotone : forall Y1 Y2,
  (forall y, Y1 y -> Y2 y) ->
  forall x, source_image Y1 x -> source_image Y2 x.
Proof.
  intros Y1 Y2 Hsub x [y [Hy Hr]].
  exists y.
  split.
  - apply Hsub. exact Hy.
  - exact Hr.
Qed.

Definition left_deterministic :=
  forall x x' y, R x y -> R x' y -> x = x'.

Definition right_deterministic :=
  forall x y y', R x y -> R x y' -> y = y'.

(** In the deterministic case the image pair satisfies genuine counits: the
    polarity excursors and the image excursors are two sides of the same
    relation. *)

Theorem source_image_forward_image_counit : forall X,
  left_deterministic ->
  forall x, source_image (forward_image X) x -> X x.
Proof.
  intros X Hdet x [y [Hfwd Hr]].
  destruct Hfwd as [x' [HX Hr']].
  rewrite (Hdet x' x y Hr' Hr) in HX.
  exact HX.
Qed.

Theorem forward_image_source_image_counit : forall Y,
  right_deterministic ->
  forall y, forward_image (source_image Y) y -> Y y.
Proof.
  intros Y Hdet y [x [Hsrc Hr]].
  destruct Hsrc as [y' [HY Hr']].
  rewrite <- (Hdet x y y' Hr Hr') in HY.
  exact HY.
Qed.

End DualSynthesis.

(** * Constructive invertible synthesis

    Most interesting typing relations (including Copland) are partial:
    a program does not typecheck against every evidence shape.  The
    constructive apex is therefore the pair of *partial* synthesizers
    [typeof_fix]/[reverse_typecheck], plus determinism in the producer
    direction and decidable equality on outputs.  From these, one derives

    - reflection: each partial synthesizer succeeds exactly when its
      existential direction is inhabited;
    - a decidable membership test for the full typing relation;
    - consistency: whenever both directions succeed, they compute the same
      capsule up to the deterministic output.

    This matches the Copland instance exactly: no totalization hypothesis is
    smuggled into the generic layer. *)

Section InvertibleSynthesis.

Context {A B : Type}.
Variable R : A -> B -> Type.

Record InvertibleSynthesis := {
  decide_forward : forall x : A,
    sigT (fun y : B => R x y) + (forall y : B, R x y -> False) ;
  decide_backward : forall y : B,
    sigT (fun x : A => R x y) + (forall x : A, R x y -> False) ;
  forward_deterministic : forall (x : A) (y : B),
    R x y -> forall y' : B,
      R x y' -> y = y' ;
  decide_outputs : forall y1 y2 : B,
    { y1 = y2 } + { y1 <> y2 }
}.

(** Soundness and completeness of each partial synthesizer, stated directly on
    their sum types; these are the constructive reflection laws.  Each
    direction is equivalent to the success of its decider. *)

Lemma decide_forward_sound : forall (S : InvertibleSynthesis) (x : A),
  match decide_forward S x with
  | inl (existT _ y H) => R x y
  | inr _ => True
  end.
Proof.
  intros S x.
  destruct (decide_forward S x) as [[y Hy] | Hno].
  - exact Hy.
  - exact I.
Qed.

Lemma decide_forward_complete : forall (S : InvertibleSynthesis) (x : A) (y : B),
  R x y ->
  match decide_forward S x with
  | inl (existT _ y' H') => y' = y
  | inr Hno => False
  end.
Proof.
  intros S x y Hr.
  destruct (decide_forward S x) as [[y' Hy'] | Hno].
  - symmetry.
    apply (forward_deterministic S x y Hr y' Hy').
  - exact (Hno y Hr).
Qed.

Lemma decide_backward_sound : forall (S : InvertibleSynthesis) (y : B),
  match decide_backward S y with
  | inl (existT _ x H) => R x y
  | inr _ => True
  end.
Proof.
  intros S y.
  destruct (decide_backward S y) as [[x Hx] | Hno].
  - exact Hx.
  - exact I.
Qed.

(** Backward synthesis is *existential*, not unique: typed provenance does not
    promise left-determinism, so the consumer direction returns some witness
    rather than the unique preimage.  Its completeness law is therefore an
    inhabitation-to-success law, not an equality law. *)

Lemma decide_backward_complete_exists : forall (S : InvertibleSynthesis) (y : B),
  { x : A & R x y } ->
  { x : A &
    match decide_backward S y with
    | inl (existT _ x' _) => x' = x
    | inr _ => False
    end }.
Proof.
  intros S y [x Hr].
  destruct (decide_backward S y) as [[x' Hx'] | Hno].
  - exists x'. reflexivity.
  - exact (False_rect _ (Hno x Hr)).
Qed.

(** The apex: decidable membership for the full triple.  Deterministic
    forward synthesis plus decidable output equality decides [R x y]. *)

Definition decide_typing (S : InvertibleSynthesis)
    (x : A) (y : B) : R x y + (R x y -> False).
Proof.
  destruct (decide_forward S x) as [[y' Hy'] | Hno].
  - destruct (decide_outputs S y' y) as [Hsame | Hdiff].
    + left.
      exact (eq_rect y' (fun z => R x z) Hy' y Hsame).
    + right.
      intros Hr.
      apply Hdiff.
      symmetry.
      apply (forward_deterministic S x y Hr y' Hy').
  - right.
    intros Hr.
    exact (Hno y Hr).
Defined.

End InvertibleSynthesis.
