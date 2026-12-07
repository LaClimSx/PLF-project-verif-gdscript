Require Import GDS_Inductive Valuation.
From Stdlib Require Import String.
From Stdlib Require Import String List.

(*Def stores*)
(* Γ *)
Definition local_c := partial_map typ.

(* Λ *)
Record global_c := {
    varsc_store: partial_map typ; (*Variables type*)
    methc_store: partial_map (list typ * meth_ret); (*Method type and return (meth_ret)*)
    sigc_store: partial_map (list typ); (*Signals types *)
}.

Definition empty_global_c: global_c := {|
    varsc_store := empty;
    methc_store := empty;
    sigc_store := empty;
|}.

Definition update_varsc_store (gc: global_c) (x: string) (t: typ) : global_c :=
  {| varsc_store := (varsc_store gc)[x := Some t];
     methc_store := methc_store gc;
     sigc_store := sigc_store gc; 
  |}.

Definition update_methc_store (gc: global_c) (name: string) (params: list typ) (ret: meth_ret) : global_c :=
  {| varsc_store := varsc_store gc;
     methc_store := (methc_store gc)[name := Some (params, ret)];
     sigc_store := sigc_store gc;
  |}.

Definition update_sigc_store (gc: global_c) (name: string) (params: list typ) : global_c :=
  {| varsc_store := varsc_store gc;
     methc_store := methc_store gc;
     sigc_store := (sigc_store gc)[name := Some params];
  |}.

(* Value typing *)
Inductive value_typing : value -> typ -> Prop:=
  |VNat: forall n, value_typing (Nat n) TNat
  |VBool: forall b, value_typing (Bool b) TBool.

Inductive optype: BinopName -> typ -> typ -> typ -> Prop :=
  | Op_LogAnd : optype LogAnd TNat TNat TNat
  | Op_EqNat: optype Eq TNat TNat TBool
  | Op_EqBool: optype Eq TBool TBool TBool
  | Op_ShiftLeft: optype ShiftLeft TNat TNat TNat
  | Op_ShiftRight: optype ShiftRight TNat TNat TNat 
  | Op_Times: optype Times TNat TNat TNat 
  | Op_Divide: optype Divide TNat TNat TNat 
  | Op_Plus: optype Plus TNat TNat TNat  
  | Op_Minus: optype Minus TNat TNat TNat  
  | Op_Modulo: optype Modulo TNat TNat TNat 
  | Op_BoolAnd: optype BoolAnd TBool TBool TBool
  | Op_BoolOr: optype BoolOr TBool TBool TBool
.

(* Link optype and interp_binop *)
Lemma op_requirement :
  forall (op: BinopName) (t1 t2 t: typ) v1 v2,
  optype op t1 t2 t -> value_typing v1 t1 -> value_typing v2 t2 
  -> exists v, interp_binop op v1 v2 = Some v /\ value_typing v t
.
Proof.
  intros.
  inversion H; subst; inversion H0; inversion H1; subst.
  all: eexists; split; try reflexivity; try constructor.
Qed.

  
Inductive expr_typ: global_c -> local_c -> expr -> typ -> Prop :=
  |TNatRule: forall gc lc n, expr_typ gc lc (nConst n) TNat
  |TBoolRule: forall gc lc b, expr_typ gc lc (bConst b) TBool
  |TVarLRule: forall gc lc x t, lc x = Some t -> expr_typ gc lc (Var x) t
  |TVarGRule: forall gc lc x t, lc x = None -> varsc_store gc x = Some t
      -> expr_typ gc lc (Var x) t
  |TBinopRule: forall gc lc b e1 e2 t1 t2 t,
      expr_typ gc lc e1 t1 ->
      expr_typ gc lc e2 t2 ->
      optype b t1 t2 t ->
      expr_typ gc lc (Binop b e1 e2) t
.

(* Remove the variables x from a local context *)
Definition remove_varl (x : list string) (lc : local_c) : local_c :=
  fun y => if existsb (String.eqb y) x then None else lc y.

(* na(s): no await outside a nested frame / retFrame *)
Fixpoint na (s : stmt) : bool :=
  match s with
  | await _ _ => false
  | sequence s1 s2 => na s1 && na s2
  | ifThenElse _ s1 s2 => na s1 && na s2
  | whileLoop _ s1 => na s1
  | _ => true
  end.

(* Same domain, and every stored value has its declared type *)
Definition local_store_typ (val : valuation) (lc : local_c) : Prop :=
  (forall x, val x = None <-> lc x = None) /\
  (forall x v t, val x = Some v -> lc x = Some t -> value_typing v t).

(* Return target t can receive a value of type τ *)
Inductive ret_target_typ : global_c -> local_c -> ret_target -> typ -> local_c -> Prop :=
  | TG_ASSIGN_L : forall gc lc x t,
      lc x = Some t ->
      ret_target_typ gc lc (ToAssign x) t lc
  | TG_ASSIGN_G : forall gc lc x t,
      lc x = None ->
      varsc_store gc x = Some t ->
      ret_target_typ gc lc (ToAssign x) t lc
  | TG_DECL : forall gc lc x t,
      lc x = None ->
      ret_target_typ gc lc (ToDecl x) t (lc [x := Some t])
.

(* The states of all classes of the program; a class is identified by its
   index in this list *)
Definition world_c := list global_c.

Fixpoint is_source (s : stmt) : bool :=
  match s with
  | endScope _ | frame _ _ _ | retFrame _ _ _ _ => false
  | sequence s1 s2 | ifThenElse _ s1 s2 => is_source s1 && is_source s2
  | whileLoop _ s1 => is_source s1
  | _ => true
  end.

(* Statement typing: W, c, Γ |- s ⊣ Γ'
   s is code running in the context of class c (as in step w c val s ...).
   The context of the current class is nth_error W c. *)
Inductive stmt_typ: world_c -> nat -> local_c -> stmt -> local_c -> Prop :=
  | T_PASS: forall W c lc,
      stmt_typ W c lc pass lc
  | T_VARDECL: forall W c gc lc x e t,
      nth_error W c = Some gc ->
      lc x = None ->
      expr_typ gc lc e t ->
      stmt_typ W c lc (varDecl x e) (lc [x := Some t])
  | T_ASSIGN_L: forall W c gc lc x e t,
      nth_error W c = Some gc ->
      lc x = Some t ->
      expr_typ gc lc e t ->
      stmt_typ W c lc (assign x e) lc
  | T_ASSIGN_G: forall W c gc lc x e t,
      nth_error W c = Some gc ->
      lc x = None ->
      varsc_store gc x = Some t ->
      expr_typ gc lc e t ->
      stmt_typ W c lc (assign x e) lc
  | T_IF: forall W c gc lc e s1 s2 lc1 lc2,
      nth_error W c = Some gc ->
      expr_typ gc lc e TBool ->
      stmt_typ W c lc s1 lc1 ->
      stmt_typ W c lc s2 lc2 ->
      is_source s1 = true ->
      is_source s2 = true ->
      stmt_typ W c lc (ifThenElse e s1 s2) lc
  | T_WHILE: forall W c gc lc e s lc',
      nth_error W c = Some gc ->
      expr_typ gc lc e TBool ->
      stmt_typ W c lc s lc' ->
      is_source s = true ->
      stmt_typ W c lc (whileLoop e s) lc
  | T_SEQ: forall W c lc s1 s2 lc1 lc2,
      stmt_typ W c lc s1 lc1 ->
      stmt_typ W c lc1 s2 lc2 ->
      stmt_typ W c lc (sequence s1 s2) lc2
  (* await sig n: sig is a signal of class n *)
  | T_AWAIT: forall W c lc sig n gcn tys,
      nth_error W n = Some gcn ->
      sigc_store gcn sig = Some tys ->
      stmt_typ W c lc (await sig n) lc
  (* Calls are always to a method of the current class *)
  | T_CALL: forall W c gc lc f args tys rho,
      nth_error W c = Some gc ->
      methc_store gc f = Some (tys, rho) ->
      Forall2 (expr_typ gc lc) args tys ->
      stmt_typ W c lc (callMethod f args) lc
  | T_ASSIGNCALL_L: forall W c gc lc x f args tys r t,
      nth_error W c = Some gc ->
      methc_store gc f = Some (tys, Some (r, t)) ->
      Forall2 (expr_typ gc lc) args tys ->
      lc x = Some t ->
      stmt_typ W c lc (assignCallMethod x f args) lc
  | T_ASSIGNCALL_G: forall W c gc lc x f args tys r t,
      nth_error W c = Some gc ->
      methc_store gc f = Some (tys, Some (r, t)) ->
      Forall2 (expr_typ gc lc) args tys ->
      lc x = None ->
      varsc_store gc x = Some t ->
      stmt_typ W c lc (assignCallMethod x f args) lc
  | T_DECLCALL: forall W c gc lc x f args tys r t,
      nth_error W c = Some gc ->
      methc_store gc f = Some (tys, Some (r, t)) ->
      Forall2 (expr_typ gc lc) args tys ->
      lc x = None ->
      stmt_typ W c lc (declCallMethod x f args) (lc [x := Some t])
  (* bind f sig n: method f of the current class, signal sig of class n,
     with the same parameter types *)
  | T_BIND: forall W c gc lc f sig n gcn tys rho,
      nth_error W c = Some gc ->
      nth_error W n = Some gcn ->
      methc_store gc f = Some (tys, rho) ->
      sigc_store gcn sig = Some tys ->
      stmt_typ W c lc (bind f sig n) lc
  (* A class only emits its own signals *)
  | T_EMIT: forall W c gc lc sig args tys,
      nth_error W c = Some gc ->
      sigc_store gc sig = Some tys ->
      Forall2 (expr_typ gc lc) args tys ->
      stmt_typ W c lc (emitSignal sig args) lc
  (* Runtime statements *)
  | T_ENDSCOPE: forall W c lc xs,
      stmt_typ W c lc (endScope xs) (remove_varl xs lc)
  (* frame cf: the body runs in the context of class cf *)
  | T_FRAME: forall W c lc cf valf lcf s lcf',
      local_store_typ valf lcf ->
      stmt_typ W cf lcf s lcf' ->
      stmt_typ W c lc (frame cf valf s) lc
  (* retFrame: the body runs in the context of the current class *)
  | T_RETFRAME: forall W c gc lc lc' tg r valf lcf s lcf' t,
      nth_error W c = Some gc ->
      local_store_typ valf lcf ->
      stmt_typ W c lcf s lcf' ->
      lcf' r = Some t ->
      na s = true ->
      ret_target_typ gc lc tg t lc' ->
      stmt_typ W c lc (retFrame tg r valf s) lc'
.

(* retok(rho, Γ', s) *)
Definition retok (p : meth_ret) (lc' : local_c) (s : stmt) : Prop :=
  match p with
  | None => True
  | Some (r, t) => lc' r = Some t /\ na s = true
  end.

(* Build initial local context of a method body [x1 |-> t1, ..., xn |-> tn] *)
Fixpoint params_ctx (ps : list (string * typ)) : local_c :=
  match ps with
  | nil => empty
  | (x, t) :: ps' => (params_ctx ps') [x := Some t]
  end.

(* Declarations of class c: W, c |- gc, t ==> gc'
   gc is the context built by the declarations so far; it grows like the
   class_state in init. Class variable initializers run during init, so they
   are typed in gc. Bodies (methods, ready, process) run only after every
   class is initialized, so they are typed in the final world context W. *)
Inductive toplvl_typ : world_c -> nat -> global_c -> topLvl -> global_c -> Prop :=
  | T_SKIP : forall W c gc,
      toplvl_typ W c gc skip gc
  | T_CLASSVAR : forall W c gc x e t,
      varsc_store gc x = None ->
      expr_typ gc empty e t ->
      toplvl_typ W c gc (classVarDecl x e) (update_varsc_store gc x t)
  | T_SIGNALDECL : forall W c gc sig ps,
      sigc_store gc sig = None ->
      toplvl_typ W c gc (signalDecl sig ps) (update_sigc_store gc sig (map snd ps))
  | T_METHODDECL : forall W c gc f ps rho s lc',
      methc_store gc f = None ->
      NoDup (map fst ps) ->
      stmt_typ W c (params_ctx ps) s lc' ->
      retok rho lc' s ->
      toplvl_typ W c gc (methodDecl f ps rho s) (update_methc_store gc f (map snd ps) rho)
  | T_READY : forall W c gc s lc',
      stmt_typ W c empty s lc' ->
      toplvl_typ W c gc (readyDecl s) gc
  | T_PROCESS : forall W c gc s lc',
      stmt_typ W c empty s lc' ->
      toplvl_typ W c gc (processDecl s) gc
  | T_TOPSEQ : forall W c gc gc1 gc2 t1 t2,
      toplvl_typ W c gc t1 gc1 ->
      toplvl_typ W c gc1 t2 gc2 ->
      toplvl_typ W c gc (sequenceTop t1 t2) gc2
.

Fixpoint nb_prog (prog: topLvl) : nat :=
    match prog with
    |processDecl _ => 1
    |sequenceTop e1 e2 => nb_prog e1 + nb_prog e2
    | _ => 0
    end.

(* Number of ready blocks: init is stuck if a class has two (merge_opt) *)
Fixpoint nb_ready (prog: topLvl) : nat :=
    match prog with
    |readyDecl _ => 1
    |sequenceTop e1 e2 => nb_ready e1 + nb_ready e2
    | _ => 0
    end.

(* Classes i, i+1, ... : each class starts from the empty context (like
   init_all starts each class from empty_cs) and its declarations must
   produce exactly its context in W *)
Inductive classes_typ : world_c -> nat -> list topLvl -> list global_c -> Prop :=
  | CT_Nil : forall W i,
      classes_typ W i nil nil
  | CT_Cons : forall W i t ts gc gcs,
      toplvl_typ W i empty_global_c t gc ->
      nb_prog t <= 1 ->
      nb_ready t <= 1 ->
      classes_typ W (S i) ts gcs ->
      classes_typ W i (t :: ts) (gc :: gcs)
.

(* A whole program (the list of its classes, as in eval_program) is well
   typed when some world context W types every class, class i producing
   the i-th context of W *)
Definition prog_ok (ts: list topLvl) : Prop :=
    exists W, classes_typ W 0 ts W.
