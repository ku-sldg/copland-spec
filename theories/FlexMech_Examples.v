(** Worked examples drawn from the corpus of Helble et al., "Flexible
    Mechanisms for Remote Attestation" (ACM TOPS 24(4), 2021): the
    certificate-style, background-check, parallel-mutual, and layered
    background-check protocols (their Figs. 5-9).

    The point of this file is to demonstrate the type system on protocols that
    are *actually fielded in the Copland literature*, not invented for the
    paper.  We take each protocol's structure verbatim, but replace the
    hand-written [appraise]/[certificate] ASPs with our synthesized [APPR]
    primitive (and [SIG] for the certificate).  This directly exercises the
    contribution: the author writes [APPR], the type system synthesizes the
    appraisal and proves the whole protocol well-typed.

    Each protocol gets (1) a [typeof] derivation pinning its output evidence,
    and -- in the companion [FlexMech_Bugs] section -- realistic structural
    mutations that the type system *rejects*, one per threat-model attack.

    As in [Crypto_Example.v], identifiers are abstract ([ID_Type] opaque), so
    the context's signature lookups are hypotheses rather than computed: each
    lemma states that *every* Global Context assigning the expected signatures
    types the protocol. *)

From CoplandSpec Require Import
  Term_Defs_Core Term_Defs_Core_Typeclasses Term_Defs Built_In_Params
  Normalize TypeSys TypeSys_Eval.
From Equations Require Import Equations.
From RocqCandy Require Import All.

Definition one_pos : pos_nat := exist _ 1 (Nat.lt_0_succ 0).

Section FlexMech.
  Variable G : GlobalContext.

  (* Roles / places, after Helble et al. Figs. 5-9:
     P0 relying party, P1 attester/target, P2 appraiser, P3/P4 layered attesters. *)
  Variables P0 P1 P2 P3 P4 : Plc.

  (* [attest X sys] is a measurement (EXTEND: keeps the nonce, appends a
     measurement); [appr_attest] is its appraisal counterpart (REPLACE). *)
  Variables attest_aspid appr_attest_aspid : ASP_ID.
  Hypothesis Hattest : (asp_types G) ![ attest_aspid ]
      = Some (ev_arrow (EXTEND one_pos InAll) []).
  Hypothesis Happr_attest : (asp_types G) ![ appr_attest_aspid ]
      = Some (ev_arrow (REPLACE one_pos) []).
  Hypothesis Hcomp_attest : (asp_comps G) ![ attest_aspid ] = Some appr_attest_aspid.

  (* [attest X att] (P1 measuring P3/P4's attestation subsystem) -- a second,
     distinct measurement, used in the layered protocol and the reorder bug. *)
  Variables attest_att_aspid appr_attest_att_aspid : ASP_ID.
  Hypothesis Hattest_att : (asp_types G) ![ attest_att_aspid ]
      = Some (ev_arrow (EXTEND one_pos InAll) []).
  Hypothesis Happr_attest_att : (asp_types G) ![ appr_attest_att_aspid ]
      = Some (ev_arrow (REPLACE one_pos) []).
  Hypothesis Hcomp_attest_att :
      (asp_comps G) ![ attest_att_aspid ] = Some appr_attest_att_aspid.
  Hypothesis Hdistinct : attest_aspid <> attest_att_aspid.

  (* Built-ins: SIG (the certificate '!') and the nonce check used by APPR. *)
  Hypothesis Hsig : (asp_types G) ![ sig_aspid ]
      = Some (ev_arrow (EXTEND one_pos InAll) []).
  Hypothesis Hcheck_nonce : (asp_types G) ![ check_nonce_aspid ]
      = Some (ev_arrow (REPLACE one_pos) []).

  Definition attest_params : ASP_PARAMS := asp_paramsC attest_aspid (JSON_Object []).
  Definition attest_att_params : ASP_PARAMS :=
    asp_paramsC attest_att_aspid (JSON_Object []).

  (* The evidence a single [attest] measurement produces over the nonce, and
     the appraisal evidence [APPR] synthesizes for it. *)
  Definition e_attest (mp : Plc) (n : N_ID) : EvidenceT :=
    asp_evt mp attest_params (nonce_evt n).
  Definition appr_out (apprp : Plc) (e : EvidenceT) (n : N_ID) : EvidenceT :=
    split_evt (asp_evt apprp (asp_paramsC appr_attest_aspid (JSON_Object [])) e)
              (asp_evt apprp check_nonce_params (nonce_evt n)).

  (* --- Reusable facts about a single attestation --------------------------- *)

  Lemma norm_e_attest : forall mp n, normalize_ev G (e_attest mp n) = e_attest mp n.
  Proof.
    intros mp n. unfold e_attest, attest_params.
    erewrite normalize_asp_keep with (fwd := EXTEND one_pos InAll).
    - ltac1:(simp normalize_ev); reflexivity.
    - exact Hattest.
    - discriminate.
  Qed.

  Lemma denot_e_attest : forall mp n, evt_stack_denotation G (e_attest mp n) 2.
  Proof.
    intros mp n. unfold e_attest, attest_params.
    eapply interp_asp_extend with (n_ext := 1) (n := 1).
    - exact Hattest.
    - eapply interp_nonce.
  Qed.

  (* APPR over anything normalizing to an [attest] measurement synthesizes the
     [appr_attest] counterpart and recurses into the nonce check. *)
  Lemma appr_attest_lem : forall apprp mp n e,
    normalize_ev G e = e_attest mp n ->
    typeof G apprp e (asp APPR) (appr_out apprp e n).
  Proof.
    intros apprp mp n e Hn. unfold appr_out.
    eapply tc_appr_asp_extend
      with (appr_id := appr_attest_aspid) (aid := attest_aspid)
           (fwd := REPLACE one_pos) (args := JSON_Object []) (e' := nonce_evt n).
    - eapply tc_appr_nonce.
      + ltac1:(simp normalize_ev); reflexivity.
      + exact Hcheck_nonce.
    - unfold e_attest, attest_params in Hn. exact Hn.
    - exact Happr_attest.
    - exact Hcomp_attest.
    - exact Hattest.
    - discriminate.
  Qed.

  Lemma denot_appr_out : forall apprp mp n,
    evt_stack_denotation G (appr_out apprp (e_attest mp n) n) 2.
  Proof.
    intros apprp mp n. unfold appr_out.
    eapply interp_split with (s1 := 1) (s2 := 1).
    - eapply interp_asp_replace with (n := 1).
      + eapply denot_e_attest.
      + exact Happr_attest.
    - eapply interp_asp_replace with (n := 1).
      + eapply interp_nonce.
      + unfold check_nonce_params. exact Hcheck_nonce.
  Qed.

  (* ========================================================================= *)
  (* Background Check (Helble et al. Fig. 7):                                   *)
  (*   *P0,n: @P1[(attest P1 sys)] -> @P2[(appraise P2 sys)]                    *)
  (* with [appraise] = our synthesized APPR.                                    *)
  (* ========================================================================= *)

  Theorem bg_check_general : forall relying attester n,
    typeof G relying (nonce_evt n)
      (lseq (att attester (asp (ASPC attest_params))) (att P2 (asp APPR)))
      (appr_out P2 (e_attest attester n) n).
  Proof.
    intros relying attester n.
    eapply tc_lseq with (e1 := e_attest attester n).
    - eapply tc_att. unfold e_attest. eapply tc_extend_in_all.
      + eapply interp_nonce.
      + ltac1:(lia).
      + unfold attest_params. exact Hattest.
    - eapply tc_att. eapply appr_attest_lem. eapply norm_e_attest.
  Qed.

  Theorem bg_check_types : forall n,
    typeof G P0 (nonce_evt n)
      (lseq (att P1 (asp (ASPC attest_params))) (att P2 (asp APPR)))
      (appr_out P2 (e_attest P1 n) n).
  Proof. intro n. eapply bg_check_general. Qed.

  (* ========================================================================= *)
  (* Certificate-Style (Helble et al. Fig. 5, certificate = signed appraisal): *)
  (*   *P0,n: @P1[(attest P1 sys) -> @P2[(appraise P2 sys) -> !]]              *)
  (* ========================================================================= *)

  Definition cert_style : Term :=
    att P1 (lseq (asp (ASPC attest_params))
                 (att P2 (lseq (asp APPR) (asp SIG)))).

  Theorem cert_style_types : forall n,
    typeof G P0 (nonce_evt n) cert_style
      (asp_evt P2 sig_params (appr_out P2 (e_attest P1 n) n)).
  Proof.
    intro n. unfold cert_style.
    eapply tc_att.
    eapply tc_lseq with (e1 := e_attest P1 n).
    - unfold e_attest. eapply tc_extend_in_all.
      + eapply interp_nonce.
      + ltac1:(lia).
      + unfold attest_params. exact Hattest.
    - eapply tc_att.
      eapply tc_lseq with (e1 := appr_out P2 (e_attest P1 n) n).
      + eapply appr_attest_lem. eapply norm_e_attest.
      + eapply tc_sig.
        * eapply denot_appr_out.
        * ltac1:(lia).
        * exact Hsig.
  Qed.

  (* ========================================================================= *)
  (* Parallel Mutual Attestation (Helble et al. Fig. 8) is *two* background    *)
  (* check protocols run in parallel with roles reversed -- so we typecheck    *)
  (* both phrases.                                                             *)
  (* ========================================================================= *)

  Theorem mutual_phrase_0 : forall n,
    typeof G P0 (nonce_evt n)
      (lseq (att P1 (asp (ASPC attest_params))) (att P2 (asp APPR)))
      (appr_out P2 (e_attest P1 n) n).
  Proof. intro n. eapply bg_check_general. Qed.

  Theorem mutual_phrase_1 : forall n,
    typeof G P1 (nonce_evt n)
      (lseq (att P0 (asp (ASPC attest_params))) (att P2 (asp APPR)))
      (appr_out P2 (e_attest P0 n) n).
  Proof. intro n. eapply bg_check_general. Qed.

  (* ========================================================================= *)
  (* Layered Background Check (Helble et al. Fig. 9).  P0 asks P1, which        *)
  (* bundles its own attestation in parallel with off-platform attestations of *)
  (* P3 and P4; appraiser P2 appraises the whole bundle.  This realises Fig.    *)
  (* 9's bundle  evidence(n) | (evidence3(n) | evidence4(n))  -- multi-place,   *)
  (* doubly-branched, layered -- with [appraise] synthesized by APPR.           *)
  (* ========================================================================= *)

  Definition layered_bg_check : Term :=
    att P1 (lseq
      (bpar both_paths
         (asp (ASPC attest_params))
         (bpar both_paths
            (att P3 (asp (ASPC attest_params)))
            (att P4 (asp (ASPC attest_params)))))
      (att P2 (asp APPR))).

  Definition bundle (n : N_ID) : EvidenceT :=
    split_evt (e_attest P1 n) (split_evt (e_attest P3 n) (e_attest P4 n)).

  Lemma norm_split_pair : forall a b,
    normalize_ev G (split_evt a b) = split_evt (normalize_ev G a) (normalize_ev G b).
  Proof. intros a b. ltac1:(simp normalize_ev). reflexivity. Qed.

  Lemma norm_bundle_split : forall n,
    normalize_ev G (bundle n)
      = split_evt (e_attest P1 n) (split_evt (e_attest P3 n) (e_attest P4 n)).
  Proof.
    intro n. unfold bundle.
    rewrite norm_split_pair. rewrite norm_split_pair.
    rewrite !norm_e_attest. reflexivity.
  Qed.

  Theorem layered_bg_check_types : forall n,
    { e' : EvidenceT & typeof G P0 (nonce_evt n) layered_bg_check e' }.
  Proof.
    intro n. unfold layered_bg_check.
    eexists.
    eapply tc_att.
    eapply tc_lseq with (e1 := bundle n).
    - unfold bundle.
      eapply tc_bpar; ltac1:(cbn [proc_ev_path_left proc_ev_path_right]).
      + unfold e_attest. eapply tc_extend_in_all.
        * eapply interp_nonce.
        * ltac1:(lia).
        * unfold attest_params. exact Hattest.
      + eapply tc_bpar; ltac1:(cbn [proc_ev_path_left proc_ev_path_right]).
        * eapply tc_att. unfold e_attest. eapply tc_extend_in_all.
          -- eapply interp_nonce.
          -- ltac1:(lia).
          -- unfold attest_params. exact Hattest.
        * eapply tc_att. unfold e_attest. eapply tc_extend_in_all.
          -- eapply interp_nonce.
          -- ltac1:(lia).
          -- unfold attest_params. exact Hattest.
    - eapply tc_att.
      eapply tc_appr_split.
      + eapply norm_bundle_split.
      + eapply appr_attest_lem. eapply normalize_left_split. eapply norm_bundle_split.
      + eapply tc_appr_split.
        * eapply normalize_right_split. eapply norm_bundle_split.
        * eapply appr_attest_lem.
          eapply normalize_left_split. eapply normalize_right_split. eapply norm_bundle_split.
        * eapply appr_attest_lem.
          eapply normalize_right_split. eapply normalize_right_split. eapply norm_bundle_split.
  Qed.

  (* ========================================================================= *)
  (* Reorder bug (threat-model attack (ii)): swapping two distinct             *)
  (* measurements yields *distinct* evidence, so substituted evidence from a   *)
  (* reordered run cannot satisfy an appraisal expecting the original.         *)
  (* ========================================================================= *)

  Theorem reorder_detectable : forall p e e1 e2,
    typeof G p e (lseq (asp (ASPC attest_params)) (asp (ASPC attest_att_params))) e1 ->
    typeof G p e (lseq (asp (ASPC attest_att_params)) (asp (ASPC attest_params))) e2 ->
    e1 <> e2.
  Proof.
    intros p e e1 e2 H1 H2.
    eapply evidence_non_commutative with (ps1 := attest_params) (ps2 := attest_att_params).
    - unfold attest_params, attest_att_params. intro Hc. apply Hdistinct. ltac1:(congruence).
    - exact H1.
    - exact H2.
  Qed.

  (* ========================================================================= *)
  (* Silent-discard bug (threat-model attack (i)): replacing a measurement     *)
  (* with NULL (which erases history) makes the protocol untypeable -- NULL    *)
  (* has no typing rule at all.                                                 *)
  (* ========================================================================= *)

  Lemma null_atomic_untypeable : forall p e e',
    typeof G p e (asp NULL) e' -> False.
  Proof. intros p e e' H. ltac1:(inversion H). Qed.

  Theorem bg_check_null_untypeable : forall n e',
    typeof G P0 (nonce_evt n)
      (lseq (att P1 (asp NULL)) (att P2 (asp APPR))) e' -> False.
  Proof.
    intros n e' H.
    ltac1:(inversion H; subst).
    ltac1:(match goal with
           | [ Hn : typeof _ _ _ (att _ (asp NULL)) _ |- _ ] => inversion Hn; subst end).
    eapply null_atomic_untypeable. ltac1:(eassumption).
  Qed.

  (* ========================================================================= *)
  (* Detached-authentication bug (threat-model attack (iv)): a SIG over empty  *)
  (* evidence is untypeable -- "cannot sign nothing".                          *)
  (* ========================================================================= *)

  Lemma sig_empty_untypeable : forall p e',
    typeof G p mt_evt (asp SIG) e' -> False.
  Proof.
    intros p e' H.
    ltac1:(inversion H; subst).
    ltac1:(match goal with
           | [ Hd : evt_stack_denotation _ mt_evt ?n, Hle : 1 <= ?n |- _ ] =>
               inversion Hd; lia
           end).
  Qed.

End FlexMech.

(* ========================================================================= *)
(* Mispairing bug (threat-model attack (iii)): if the appraisal counterpart   *)
(* of a measurement is mismapped in Gamma (here, pointed at an UNWRAP ASP),   *)
(* then APPR over that measurement's evidence is untypeable.  This lives in    *)
(* its own section because it assumes a *different* asp_comps entry than the   *)
(* well-formed examples above.                                                 *)
(* ========================================================================= *)

Section MispairBug.
  Variable G : GlobalContext.
  Variables attest_aspid bad_aspid : ASP_ID.
  Hypothesis Hattest : (asp_types G) ![ attest_aspid ]
      = Some (ev_arrow (EXTEND one_pos InAll) []).
  Hypothesis Hbad_comp : (asp_comps G) ![ attest_aspid ] = Some bad_aspid.
  Hypothesis Hbad_type : (asp_types G) ![ bad_aspid ] = Some (ev_arrow UNWRAP []).

  Theorem mispair_appr_untypeable : forall apprp mp n e e',
    normalize_ev G e = asp_evt mp (asp_paramsC attest_aspid (JSON_Object [])) (nonce_evt n) ->
    typeof G apprp e (asp APPR) e' -> False.
  Proof.
    intros apprp mp n e e' Hnorm H.
    ltac1:(inversion H; subst; congruence).
  Qed.

End MispairBug.
