
(** Abstract definitions for cryptographic ASP parameters.
        These act as default parameters to cryptographic functions (e.g. signing, hashing)
        that should be instantiated on a per-AM/per-platform basis. *)

From CoplandSpec Require Import Term_Defs_Core.
Local Open Scope string_scope.

Definition sig_aspid : ASP_ID := "sig".
Definition sig_aspargs : ASP_ARGS := JSON_Object [].
Definition sig_params : ASP_PARAMS :=
    asp_paramsC sig_aspid sig_aspargs.
Global Hint Unfold sig_params : core.

Definition check_nonce_aspid : ASP_ID := "check_nonce".
Definition check_nonce_aspargs : ASP_ARGS := JSON_Object [].
Definition check_nonce_params : ASP_PARAMS :=
    asp_paramsC check_nonce_aspid check_nonce_aspargs.
Global Hint Unfold check_nonce_params : core.

Definition hsh_aspid : ASP_ID := "hsh".
Definition hsh_aspargs : ASP_ARGS := JSON_Object []. 
Definition hsh_params : ASP_PARAMS :=
    asp_paramsC hsh_aspid hsh_aspargs.
Global Hint Unfold hsh_params : core.

Definition enc_aspid : ASP_ID := "enc".
Definition enc_target : string := "enc_targ".
Definition enc_aspargs : string -> ASP_ARGS := 
  fun enc_targ_plc => JSON_Object [(enc_target, JSON_String enc_targ_plc)].
Definition enc_params : Plc -> ASP_PARAMS :=
  fun enc_targplc => asp_paramsC enc_aspid (enc_aspargs enc_targplc).
Global Hint Unfold enc_params : core.
Close Scope string_scope.
(** * PROV: the provenance primitive's built-in measurements

    [PROV] is interpreted by the evaluator, not dispatched to a binary. It
    emits eight slots, each its own event, typed [EXTEND 1] with [InNone].
    Execution order is the order of [prov_slot_params]; the CVM prepends each
    slot's bytes, so the last slot executed is outermost in the evidence.

    Slots:  self, version          (the executing CVM)
            manifest, session, term, evidence   (its four inputs, as digests)
            asps                   (the distinct {asp, digest} pairs dispatched so far)
            stack                  (sha256 of the asps slot's bytes)
*)
Local Open Scope string_scope.

Definition prov_self_aspid    : ASP_ID := "prov:self".
Definition prov_version_aspid : ASP_ID := "prov:version".
Definition prov_input_aspid   : ASP_ID := "prov:input".
Definition prov_asps_aspid    : ASP_ID := "prov:asps".
Definition prov_stack_aspid   : ASP_ID := "prov:stack".

(** The five built-in ids, in the order the session must type them. *)
Definition prov_aspids : list ASP_ID :=
  [prov_self_aspid; prov_version_aspid; prov_input_aspid; 
   prov_asps_aspid; prov_stack_aspid].

(** An input slot's arguments name which input it digests, and nothing else:
    no runtime value rides in the arguments, so the evidence type stays what
    [eval] predicts from the term. *)
Definition prov_input_key : string := "input".
Definition prov_input_manifest : string := "manifest".
Definition prov_input_session  : string := "session".
Definition prov_input_term     : string := "term".
Definition prov_input_evidence : string := "evidence".

Definition prov_input_args (which : string) : ASP_ARGS :=
  JSON_Object [(prov_input_key, JSON_String which)].

Definition prov_self_params     : ASP_PARAMS := asp_paramsC prov_self_aspid (JSON_Object []).
Definition prov_version_params  : ASP_PARAMS := asp_paramsC prov_version_aspid (JSON_Object []).
Definition prov_manifest_params : ASP_PARAMS := asp_paramsC prov_input_aspid (prov_input_args prov_input_manifest).
Definition prov_session_params  : ASP_PARAMS := asp_paramsC prov_input_aspid (prov_input_args prov_input_session).
Definition prov_term_params     : ASP_PARAMS := asp_paramsC prov_input_aspid (prov_input_args prov_input_term).
Definition prov_evidence_params : ASP_PARAMS := asp_paramsC prov_input_aspid (prov_input_args prov_input_evidence).
Definition prov_asps_params     : ASP_PARAMS := asp_paramsC prov_asps_aspid (JSON_Object []).
Definition prov_stack_params    : ASP_PARAMS := asp_paramsC prov_stack_aspid (JSON_Object []).

(** The eight slots in execution order. This is the one place the shape of a
    [PROV] lives: [eval], [events], the typing rule and the CVM all read it. *)
Definition prov_slot_params : list ASP_PARAMS :=
  [prov_self_params; prov_version_params;
   prov_manifest_params; prov_session_params; prov_term_params; prov_evidence_params;
   prov_asps_params; prov_stack_params].


(** The type every built-in [prov:*] id carries: a pure measurement that
    extends the evidence by one value and reads none of it. *)
Definition prov_evsig : EvSig := ev_arrow (EXTEND (exist _ 1 Nat.lt_0_1) InNone) [].

(** The context fragment a session must contain for [PROV] to type. The
    CVM merges it into every session; a session may repeat these entries
    verbatim and may not retype them. *)
Definition prov_builtin_types : ASP_Type_Env :=
  map (fun aid => (aid, prov_evsig)) prov_aspids.

Close Scope string_scope.
