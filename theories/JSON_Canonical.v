(* Canonical JSON printing: object keys sorted, recursively. The prov input
   digests are computed over this form, so the same parsed value always
   prints to the same bytes. *)
From RocqCandy Require Import All.
From RocqJSON Require Import JSON_Stringification.
From Stdlib Require Import Sorting.Permutation Sorting.Sorted.
From CoplandSpec Require Import Term_Defs_Core Term_Defs_Core_Typeclasses.

Open Scope string_scope.

Definition key_le (p q : string * JSON) : Prop := String.leb (fst p) (fst q) = true.

Fixpoint insert_by_key (p : string * JSON) (m : Map string JSON) : Map string JSON :=
  match m with
  | [] => [p]
  | q :: m' => if String.leb (fst p) (fst q) then p :: m else q :: insert_by_key p m'
  end.

Fixpoint sort_by_key (m : Map string JSON) : Map string JSON :=
  match m with
  | [] => []
  | p :: m' => insert_by_key p (sort_by_key m')
  end.

Fixpoint JSON_canonicalize (js : JSON) : JSON :=
  match js with
  | JSON_Object m =>
      JSON_Object (sort_by_key (map (fun p => (fst p, JSON_canonicalize (snd p))) m))
  | JSON_Array l => JSON_Array (map JSON_canonicalize l)
  | _ => js
  end.

Definition JSON_canonical_string `{Stringifiable bool, Stringifiable nat, Stringifiable string}
    (js : JSON) : string :=
  JSON_to_string (JSON_canonicalize js).

(** Sorting keeps every pair. *)
Lemma insert_by_key_perm : forall p m, Permutation (insert_by_key p m) (p :: m).
Proof.
  induction m; simpl; intros.
  - apply Permutation_refl.
  - destruct (String.leb (fst p) (fst a)).
    + apply Permutation_refl.
    + eapply perm_trans > [ eapply perm_skip; eapply IHm | eapply perm_swap ].
Qed.

Lemma sort_by_key_perm : forall m, Permutation (sort_by_key m) m.
Proof.
  induction m; simpl.
  - apply Permutation_refl.
  - eapply perm_trans > [ eapply insert_by_key_perm | eapply perm_skip; eapply IHm ].
Qed.

(** Sorting sorts. *)
Lemma insert_by_key_hdrel : forall a p m,
  HdRel key_le a m -> key_le a p -> HdRel key_le a (insert_by_key p m).
Proof.
  intros a p m Hhd Hle; destruct m; simpl.
  - constructor; exact Hle.
  - destruct (String.leb (fst p) (fst p0)).
    + constructor; exact Hle.
    + inversion Hhd; subst; constructor; assumption.
Qed.

Lemma insert_by_key_sorted : forall p m, Sorted key_le m -> Sorted key_le (insert_by_key p m).
Proof.
  induction m; intros Hs; simpl.
  - repeat constructor.
  - inversion Hs; subst.
    destruct (String.leb (fst p) (fst a)) eqn:Hle.
    + constructor > [ exact Hs | constructor; exact Hle ].
    + constructor > [ eapply IHm; assumption | ].
      eapply insert_by_key_hdrel > [ assumption | ].
      unfold key_le.
      destruct (String.leb_total (fst a) (fst p)) > [ assumption | congruence ].
Qed.

Lemma sort_by_key_sorted : forall m, Sorted key_le (sort_by_key m).
Proof.
  (induction m; simpl) > [ constructor | eapply insert_by_key_sorted; assumption ].
Qed.

(** Sorting is the identity on sorted input, so canonicalizing is idempotent. *)
Lemma insert_by_key_head : forall p m,
  HdRel key_le p m -> insert_by_key p m = p :: m.
Proof.
  intros p m Hhd; (destruct m; simpl) > [ reflexivity | ].
  inversion Hhd; subst; unfold key_le in *.
  rewrite H0; reflexivity.
Qed.

Lemma sort_by_key_sorted_id : forall m, Sorted key_le m -> sort_by_key m = m.
Proof.
  (induction m; intros Hs; simpl) > [ reflexivity | ].
  inversion Hs; subst.
  rewrite IHm > [ | assumption ].
  eapply insert_by_key_head; assumption.
Qed.

Lemma sort_by_key_idem : forall m, sort_by_key (sort_by_key m) = sort_by_key m.
Proof.
  intros; eapply sort_by_key_sorted_id; eapply sort_by_key_sorted.
Qed.

(* A key-preserving map commutes with sorting. *)
Lemma map_insert_by_key : forall (f : string * JSON -> string * JSON),
  (forall p, fst (f p) = fst p) ->
  forall p m, map f (insert_by_key p m) = insert_by_key (f p) (map f m).
Proof.
  intros f Hf p m; (induction m; simpl) > [ reflexivity | ].
  rewrite Hf, Hf.
  destruct (String.leb (fst p) (fst a)) > [ reflexivity | ].
  simpl; rewrite IHm; reflexivity.
Qed.

Lemma map_sort_by_key : forall (f : string * JSON -> string * JSON),
  (forall p, fst (f p) = fst p) ->
  forall m, map f (sort_by_key m) = sort_by_key (map f m).
Proof.
  intros f Hf m; (induction m; simpl) > [ reflexivity | ].
  rewrite map_insert_by_key > [ | assumption ].
  rewrite IHm; reflexivity.
Qed.

Theorem JSON_canonicalize_idem : forall js,
  JSON_canonicalize (JSON_canonicalize js) = JSON_canonicalize js.
Proof.
  induction js using JSON_ind_better; simpl; try reflexivity.
  - (* object *)
    f_equal.
    rewrite map_sort_by_key > [ | intros; reflexivity ].
    rewrite map_map.
    rewrite sort_by_key_idem.
    f_equal.
    eapply map_ext_in; intros p Hin; simpl.
    rewrite H > [ reflexivity | ].
    eapply in_map with (f := snd) in Hin; exact Hin.
  - (* array *)
    f_equal.
    rewrite map_map.
    eapply map_ext_in; intros; eapply H; assumption.
Qed.

Module Testing.
  Definition unsorted : JSON :=
    JSON_Object [("b", JSON_Array [JSON_Object [("z", JSON_Boolean true); ("y", JSON_String "s")]]);
                 ("a", JSON_String "x")].
  Definition sorted : JSON :=
    JSON_Object [("a", JSON_String "x");
                 ("b", JSON_Array [JSON_Object [("y", JSON_String "s"); ("z", JSON_Boolean true)]])].

  Example canonicalize_sorts : JSON_canonicalize unsorted = sorted.
  Proof. vm_compute. reflexivity. Qed.

  (* [Stringifiable string] is named: resolution would pick the opaque [Stringifiable_ID_Type]. *)
  Example canonical_string_ex :
    @JSON_canonical_string _ _ Stringifiable_string unsorted = "{ ""a"": ""x"", ""b"": [{ ""y"": ""s"", ""z"": true }] }".
  Proof. vm_compute. reflexivity. Qed.

  (* The canonical printing of a term parses back, as the prov input blobs require. *)
  Example canonical_term_decodes :
    Term_from_JSON (JSON_canonicalize (Term_to_JSON (prov (lseq (asp HSH) (asp SIG)))))
    = res (prov (lseq (asp HSH) (asp SIG))).
  Proof.
    assert (Term_from_JSON (JSON_canonicalize (Term_to_JSON (prov (lseq (asp HSH) (asp SIG)))))
            = Term_from_JSON (Term_to_JSON (prov (lseq (asp HSH) (asp SIG))))) as Heq
      by (vm_compute; reflexivity).
    rewrite Heq.
    exact (@canonical_jsonification _ Jsonifiable_Term (prov (lseq (asp HSH) (asp SIG)))).
  Qed.
End Testing.

Close Scope string_scope.
