(* [prov t] is a surface form: the Term JSON decoder (Term_Defs_Core_Typeclasses)
   elaborates it into core measurements, so the core semantics never see it.
   The prov:* ids are served by the executor itself, not by ASP binaries. *)
From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From CoplandSpec Require Import Term_Defs_Core Built_In_Params.

Local Open Scope string_scope.

(** * The built-in ids and their parameters. *)
Definition prov_self_aspid    : ASP_ID := "prov:self".
Definition prov_version_aspid : ASP_ID := "prov:version".
Definition prov_input_aspid   : ASP_ID := "prov:input".
Definition prov_asp_aspid     : ASP_ID := "prov:asp".

Definition prov_aspids : list ASP_ID :=
  [prov_self_aspid; prov_version_aspid; prov_input_aspid; prov_asp_aspid].

(* Args name what is measured, never a runtime value, so [eval] predicts the type. *)
Definition prov_input_key : string := "input".
Definition prov_asp_key   : string := "asp".

Definition prov_input_params (which : string) : ASP_PARAMS :=
  asp_paramsC prov_input_aspid (JSON_Object [(prov_input_key, JSON_String which)]).

Definition prov_asp_params (a : ASP_ID) : ASP_PARAMS :=
  asp_paramsC prov_asp_aspid (JSON_Object [(prov_asp_key, JSON_String a)]).

(* The request documents a prov:input slot may name, in slot order. *)
Definition prov_inputs : list string := ["manifest"; "session"; "term"; "evidence"].

(* The executor measurements, in execution order: its binary, its release,
   then the four request documents. *)
Definition prov_stack_slots : list ASP_PARAMS :=
  asp_paramsC prov_self_aspid (JSON_Object [])
  :: asp_paramsC prov_version_aspid (JSON_Object [])
  :: map prov_input_params prov_inputs.

Definition prov_evsig : EvSig := ev_arrow (EXTEND (exist _ 1 Nat.lt_0_1) InNone) [].

(* Context fragment the executor merges into every session; every prov:* value
   is a golden comparison. *)
Definition prov_appr_aspid : ASP_ID := "goldenbytes_appr".
Definition prov_builtin_types : ASP_Type_Env :=
  map (fun aid => (aid, prov_evsig)) prov_aspids.
Definition prov_builtin_comps : ASP_Compat_MapT :=
  map (fun aid => (aid, prov_appr_aspid)) prov_aspids.

(** * Surface terms: the core grammar plus [sprov]. *)
Inductive STerm :=
| sasp : ASP -> STerm
| satt : Plc -> STerm -> STerm
| slseq : STerm -> STerm -> STerm
| sbseq : ev_path -> STerm -> STerm -> STerm
| sbpar : ev_path -> STerm -> STerm -> STerm
| sprov : STerm -> STerm.

Fixpoint embed (t : Term) : STerm :=
  match t with
  | asp a => sasp a
  | att q t' => satt q (embed t')
  | lseq t1 t2 => slseq (embed t1) (embed t2)
  | bseq ep t1 t2 => sbseq ep (embed t1) (embed t2)
  | bpar ep t1 t2 => sbpar ep (embed t1) (embed t2)
  end.

(* Drops every block: nested blocks collapse into the outermost one. *)
Fixpoint strip_sprov (t : STerm) : Term :=
  match t with
  | sasp a => asp a
  | satt q t' => att q (strip_sprov t')
  | slseq t1 t2 => lseq (strip_sprov t1) (strip_sprov t2)
  | sbseq ep t1 t2 => bseq ep (strip_sprov t1) (strip_sprov t2)
  | sbpar ep t1 t2 => bpar ep (strip_sprov t1) (strip_sprov t2)
  | sprov t' => strip_sprov t'
  end.

(** * Elaboration. *)

(* The id the dispatcher resolves for an ASP, if it dispatches at all. *)
Definition dispatch_id (a : ASP) : option ASP_ID :=
  match a with
  | ASPC (asp_paramsC aid _) => Some aid
  | SIG => Some sig_aspid
  | HSH => Some hsh_aspid
  | ENC _ => Some enc_aspid
  | NULL | CPY | APPR => None
  end.

Definition meas (aid : ASP_ID) : Term := asp (ASPC (prov_asp_params aid)).

(* Served by the executor, never measured: a client may write one bare. *)
Definition is_prov_id (aid : ASP_ID) : bool :=
  existsb (fun x => if dec_eq x aid then true else false) prov_aspids.

(* Each dispatched ASP has its binary measured right before it runs. *)
Fixpoint asp_prov (t : Term) : Term :=
  match t with
  | asp a =>
      match dispatch_id a with
      | Some aid => if is_prov_id aid then asp a else bseq right_path (meas aid) (asp a)
      | None => asp a
      end
  | att q t' => att q (asp_prov t')
  | lseq t1 t2 => lseq (asp_prov t1) (asp_prov t2)
  | bseq ep t1 t2 => bseq ep (asp_prov t1) (asp_prov t2)
  | bpar ep t1 t2 => bpar ep (asp_prov t1) (asp_prov t2)
  end.

(* The stack as a branch beside [t], so [t] receives exactly the evidence it
   would have received without the block. All slots are [InNone]. *)
Fixpoint stack_of (ss : list ASP_PARAMS) : Term :=
  match ss with
  | [] => asp NULL
  | ps :: rest =>
      match rest with
      | [] => asp (ASPC ps)
      | _ => bseq right_path (asp (ASPC ps)) (stack_of rest)
      end
  end.

Definition cvm_prov (t : Term) : Term :=
  bseq right_path (stack_of prov_stack_slots) t.

Fixpoint elab (t : STerm) : Term :=
  match t with
  | sasp a => asp a
  | satt q t' => att q (elab t')
  | slseq t1 t2 => lseq (elab t1) (elab t2)
  | sbseq ep t1 t2 => bseq ep (elab t1) (elab t2)
  | sbpar ep t1 t2 => bpar ep (elab t1) (elab t2)
  | sprov t' => cvm_prov (asp_prov (strip_sprov t'))
  end.

Lemma strip_sprov_embed : forall t, strip_sprov (embed t) = t.
Proof.
  induction t; simpl; try reflexivity;
  try (rewrite IHt; reflexivity); rewrite IHt1, IHt2; reflexivity.
Qed.

(* A core term is its own elaboration. *)
Theorem elab_embed : forall t, elab (embed t) = t.
Proof.
  induction t; simpl; try reflexivity;
  try (rewrite IHt; reflexivity); rewrite IHt1, IHt2; reflexivity.
Qed.

(* One stack per block and one measurement per ASP: a block inside a block is
   the outer block. *)
Theorem elab_nested : forall t, elab (sprov (sprov t)) = elab (sprov t).
Proof. reflexivity. Qed.

Close Scope string_scope.
