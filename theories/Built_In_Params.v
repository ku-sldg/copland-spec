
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
(** Provenance: the built-in measurements a [prov] term elaborates to; see cvm/docs/prov_design.md. *)
Local Open Scope string_scope.

Definition prov_self_aspid    : ASP_ID := "prov:self".
Definition prov_version_aspid : ASP_ID := "prov:version".
Definition prov_input_aspid   : ASP_ID := "prov:input".
Definition prov_asp_aspid     : ASP_ID := "prov:asp".

Definition prov_aspids : list ASP_ID :=
  [prov_self_aspid; prov_version_aspid; prov_input_aspid; prov_asp_aspid].

(* Args name what is measured, never a runtime value, so [eval] predicts the type. *)
Definition prov_input_key : string := "input".
Definition prov_input_manifest : string := "manifest".
Definition prov_input_session  : string := "session".
Definition prov_input_term     : string := "term".
Definition prov_input_evidence : string := "evidence".
Definition prov_asp_key : string := "asp".

Definition prov_input_args (which : string) : ASP_ARGS :=
  JSON_Object [(prov_input_key, JSON_String which)].

Definition prov_self_params     : ASP_PARAMS := asp_paramsC prov_self_aspid (JSON_Object []).
Definition prov_version_params  : ASP_PARAMS := asp_paramsC prov_version_aspid (JSON_Object []).
Definition prov_manifest_params : ASP_PARAMS := asp_paramsC prov_input_aspid (prov_input_args prov_input_manifest).
Definition prov_session_params  : ASP_PARAMS := asp_paramsC prov_input_aspid (prov_input_args prov_input_session).
Definition prov_term_params     : ASP_PARAMS := asp_paramsC prov_input_aspid (prov_input_args prov_input_term).
Definition prov_evidence_params : ASP_PARAMS := asp_paramsC prov_input_aspid (prov_input_args prov_input_evidence).

(* The measurement of the binary behind ASP id [a]. *)
Definition prov_asp_params (a : ASP_ID) : ASP_PARAMS :=
  asp_paramsC prov_asp_aspid (JSON_Object [(prov_asp_key, JSON_String a)]).

(* The executor measurements, in execution order. *)
Definition prov_stack_slots : list ASP_PARAMS :=
  [prov_self_params; prov_version_params;
   prov_manifest_params; prov_session_params; prov_term_params; prov_evidence_params].

Definition prov_evsig : EvSig := ev_arrow (EXTEND (exist _ 1 Nat.lt_0_1) InNone) [].

(* Context fragment the CVM merges into every session; every prov:* value is a golden comparison. *)
Definition prov_appr_aspid : ASP_ID := "goldenbytes_appr".
Definition prov_builtin_types : ASP_Type_Env :=
  map (fun aid => (aid, prov_evsig)) prov_aspids.
Definition prov_builtin_comps : ASP_Compat_MapT :=
  map (fun aid => (aid, prov_appr_aspid)) prov_aspids.
Definition prov_builtin_context : GlobalContext :=
  {| asp_types := prov_builtin_types ; asp_comps := prov_builtin_comps |}.

Close Scope string_scope.
