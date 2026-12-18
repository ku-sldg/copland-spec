(* The derived typing rule for a block. *)
From RocqCandy Require Import All.
From CoplandSpec Require Import Term_Defs TypeSys Prov_Elab.

(* The stack's evidence type: one EXTEND-1 event over empty evidence per slot. *)
Fixpoint stack_evt (p : Plc) (ss : list ASP_PARAMS) : EvidenceT :=
  match ss with
  | [] => mt_evt
  | ps :: rest =>
      match rest with
      | [] => asp_evt p ps mt_evt
      | _ => split_evt (asp_evt p ps mt_evt) (stack_evt p rest)
      end
  end.

Definition prov_stack_evt (p : Plc) : EvidenceT := stack_evt p prov_stack_slots.

Definition slot_typed (G : GlobalContext) (ps : ASP_PARAMS) : Prop :=
  match ps with
  | asp_paramsC aid _ => (asp_types G) ![ aid ] = Some prov_evsig
  end.

Lemma tc_stack : forall G p ss,
  Forall (slot_typed G) ss -> ss <> [] ->
  typeof G p mt_evt (stack_of ss) (stack_evt p ss).
Proof.
  intros G p ss; induction ss as [| [aid args] rest IH]; intros HF Hne.
  - exfalso; apply Hne; reflexivity.
  - pose proof (Forall_inv HF) as H1; simpl in H1.
    pose proof (Forall_inv_tail HF) as HF'.
    destruct rest as [| q rest'].
    + simpl; eapply tc_extend_in_none > [ constructor | exact H1 ].
    + simpl; eapply tc_bseq.
      * simpl; eapply tc_extend_in_none > [ constructor | exact H1 ].
      * simpl; eapply IH > [ exact HF' | discriminate ].
Qed.

(* With the built-in fragment in the context, a block types to the stack beside
   whatever the measured core term types to. *)
Theorem tc_prov : forall G p e t e',
  (forall aid, In aid prov_aspids -> (asp_types G) ![ aid ] = Some prov_evsig) ->
  typeof G p e (asp_prov (strip_sprov t)) e' ->
  typeof G p e (elab (sprov t)) (split_evt (prov_stack_evt p) e').
Proof.
  intros G p e t e' Hctx Ht.
  change (elab (sprov t)) with (bseq right_path (stack_of prov_stack_slots) (asp_prov (strip_sprov t))).
  unfold prov_stack_evt; eapply tc_bseq.
  - change (proc_ev_path_left right_path e) with mt_evt.
    eapply tc_stack > [ | discriminate ].
    repeat (constructor > [ unfold slot_typed; apply Hctx; simpl; auto | ]); constructor.
  - change (proc_ev_path_right right_path e) with e; exact Ht.
Qed.
