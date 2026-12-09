(* Elaboration of [prov t]: the CVM applies it once at intake, and the
   semantics of a written term is the core semantics of its elaboration. *)
From RocqCandy Require Import All.
From CoplandSpec Require Import Term_Defs_Core Built_In_Params.

(* The id the dispatcher resolves for an ASP, if it dispatches at all. *)
Definition dispatch_id (a : ASP) : option ASP_ID :=
  match a with
  | ASPC (asp_paramsC aid _) => Some aid
  | SIG => Some sig_aspid
  | HSH => Some hsh_aspid
  | ENC _ => Some enc_aspid
  | NULL | APPR => None
  end.

Definition meas (aid : ASP_ID) : Term := asp (ASPC (prov_asp_params aid)).

(* Applied to [prov]-free terms only (see [prov_elab]). *)
Fixpoint measure (t : Term) : Term :=
  match t with
  | asp a =>
      match dispatch_id a with
      | Some aid => bseq right_path (meas aid) (asp a)
      | None => asp a
      end
  | att q t' => att q (measure t')
  | lseq t1 t2 => lseq (measure t1) (measure t2)
  | bseq ep t1 t2 => bseq ep (measure t1) (measure t2)
  | bpar ep t1 t2 => bpar ep (measure t1) (measure t2)
  | prov t' => measure t'
  end.

Fixpoint prov_free (t : Term) : bool :=
  match t with
  | asp _ => true
  | att _ t' => prov_free t'
  | lseq t1 t2 | bseq _ t1 t2 | bpar _ t1 t2 => prov_free t1 && prov_free t2
  | prov _ => false
  end.

(* Nested blocks collapse into the outermost one. *)
Fixpoint strip_prov (t : Term) : Term :=
  match t with
  | asp a => asp a
  | att q t' => att q (strip_prov t')
  | lseq t1 t2 => lseq (strip_prov t1) (strip_prov t2)
  | bseq ep t1 t2 => bseq ep (strip_prov t1) (strip_prov t2)
  | bpar ep t1 t2 => bpar ep (strip_prov t1) (strip_prov t2)
  | prov t' => strip_prov t'
  end.

Definition stack_then (t : Term) : Term :=
  fold_right (fun ps acc => lseq (asp (ASPC ps)) acc) t prov_stack_slots.

Fixpoint prov_elab (t : Term) : Term :=
  match t with
  | asp a => asp a
  | att q t' => att q (prov_elab t')
  | lseq t1 t2 => lseq (prov_elab t1) (prov_elab t2)
  | bseq ep t1 t2 => bseq ep (prov_elab t1) (prov_elab t2)
  | bpar ep t1 t2 => bpar ep (prov_elab t1) (prov_elab t2)
  | prov t' => stack_then (measure (strip_prov t'))
  end.

Lemma strip_prov_free : forall t, prov_free (strip_prov t) = true.
Proof.
  induction t; simpl; try reflexivity; try assumption;
  rewrite IHt1, IHt2; reflexivity.
Qed.

Lemma measure_free : forall t, prov_free t = true -> prov_free (measure t) = true.
Proof.
  induction t; simpl; intros H; try discriminate.
  - destruct (dispatch_id a); reflexivity.
  - eapply IHt; assumption.
  - ltac1:(apply Bool.andb_true_iff in H; destruct H as [H1 H2]); rewrite IHt1, IHt2; auto.
  - ltac1:(apply Bool.andb_true_iff in H; destruct H as [H1 H2]); rewrite IHt1, IHt2; auto.
  - ltac1:(apply Bool.andb_true_iff in H; destruct H as [H1 H2]); rewrite IHt1, IHt2; auto.
Qed.

Lemma stack_then_free : forall t, prov_free t = true -> prov_free (stack_then t) = true.
Proof. intros; unfold stack_then; simpl; assumption. Qed.

Theorem prov_elab_free : forall t, prov_free (prov_elab t) = true.
Proof.
  induction t; simpl; try reflexivity; try assumption;
  try (rewrite IHt1, IHt2; reflexivity).
  eapply stack_then_free; eapply measure_free; eapply strip_prov_free.
Qed.

Theorem prov_elab_id : forall t, prov_free t = true -> prov_elab t = t.
Proof.
  induction t; simpl; intros H; try reflexivity; try discriminate.
  - rewrite IHt > [ reflexivity | assumption ].
  - ltac1:(apply Bool.andb_true_iff in H; destruct H as [H1 H2]); rewrite IHt1, IHt2; auto.
  - ltac1:(apply Bool.andb_true_iff in H; destruct H as [H1 H2]); rewrite IHt1, IHt2; auto.
  - ltac1:(apply Bool.andb_true_iff in H; destruct H as [H1 H2]); rewrite IHt1, IHt2; auto.
Qed.

Corollary prov_elab_idem : forall t, prov_elab (prov_elab t) = prov_elab t.
Proof. intros; eapply prov_elab_id; eapply prov_elab_free. Qed.

Module Testing.
  Local Open Scope string_scope.
  Definition hashfile_params : ASP_PARAMS := asp_paramsC "hashfile" (JSON_Object []).

  Example elab_hashfile_sig :
    prov_elab (prov (lseq (asp (ASPC hashfile_params)) (asp SIG)))
    = lseq (asp (ASPC prov_self_params))
     (lseq (asp (ASPC prov_version_params))
     (lseq (asp (ASPC prov_manifest_params))
     (lseq (asp (ASPC prov_session_params))
     (lseq (asp (ASPC prov_term_params))
     (lseq (asp (ASPC prov_evidence_params))
       (lseq (bseq right_path (meas "hashfile") (asp (ASPC hashfile_params)))
             (bseq right_path (meas sig_aspid) (asp SIG)))))))).
  Proof. reflexivity. Qed.

  (* Nested blocks collapse; APPR and NULL are not measured; a signature outside the block stays bare. *)
  Example elab_nested :
    prov_elab (lseq (prov (prov (lseq (asp APPR) (asp NULL)))) (asp SIG))
    = lseq (stack_then (lseq (asp APPR) (asp NULL))) (asp SIG).
  Proof. reflexivity. Qed.

  Example elab_at_place :
    prov_elab (att "q" (prov (asp HSH)))
    = att "q" (stack_then (bseq right_path (meas hsh_aspid) (asp HSH))).
  Proof. reflexivity. Qed.
End Testing.
