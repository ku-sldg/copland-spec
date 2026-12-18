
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
(* The args come from the context's nonce_args, keyed by the nonce id. *)
Definition check_nonce_params (args : ASP_ARGS) : ASP_PARAMS :=
    asp_paramsC check_nonce_aspid args.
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
