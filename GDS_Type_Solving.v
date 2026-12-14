From Stdlib Require Import String List.
Import ListNotations.
Require Import Valuation GDS_Inductive GDS_Type_System.
Open Scope list_scope.

(*  Type inference for expressions (used to type examples) *)


(* Result type of a binary operator, if its operand types are accepted *)
Definition optype_of (b : BinopName) (t1 t2 : typ) : option typ :=
  match b, t1, t2 with
  | Eq, TNat, TNat | Eq, TBool, TBool => Some TBool
  | BoolAnd, TBool, TBool | BoolOr, TBool, TBool => Some TBool
  | LogAnd, TNat, TNat | ShiftLeft, TNat, TNat | ShiftRight, TNat, TNat
  | Times, TNat, TNat | Divide, TNat, TNat | Plus, TNat, TNat
  | Minus, TNat, TNat | Modulo, TNat, TNat => Some TNat
  | _, _, _ => None
  end.

Lemma optype_of_sound : forall b t1 t2 t,
  optype_of b t1 t2 = Some t -> optype b t1 t2 t.
Proof.
  intros b t1 t2 t H. destruct b, t1, t2; simpl in H; inversion H; constructor.
Qed.

Fixpoint infer_expr (gc : global_c) (lc : local_c) (e : expr) : option typ :=
  match e with
  | nConst _ => Some TNat
  | bConst _ => Some TBool
  | Var x => match lc x with
             | Some t => Some t
             | None => varsc_store gc x
             end
  | Binop b e1 e2 =>
      match infer_expr gc lc e1, infer_expr gc lc e2 with
      | Some t1, Some t2 => optype_of b t1 t2
      | _, _ => None
      end
  end.

Lemma infer_expr_sound : forall gc lc e t,
  infer_expr gc lc e = Some t -> expr_typ gc lc e t.
Proof.
  intros gc lc e. induction e; intros t H; simpl in H.
  - inversion H; constructor.
  - inversion H; constructor.
  - destruct (lc s) eqn:Hs.
    + inversion H; subst. now apply TVarLRule.
    + now apply TVarGRule.
  - destruct (infer_expr gc lc e1) eqn:H1; [|discriminate].
    destruct (infer_expr gc lc e2) eqn:H2; [|discriminate].
    eapply TBinopRule; eauto using optype_of_sound.
Qed.

Fixpoint infer_args (gc : global_c) (lc : local_c) (args : list expr) : option (list typ) :=
  match args with
  | [] => Some nil
  | a :: args' =>
      match infer_expr gc lc a, infer_args gc lc args' with
      | Some t, Some ts => Some (t :: ts)
      | _, _ => None
      end
  end.

Lemma infer_args_sound : forall gc lc args tys,
  infer_args gc lc args = Some tys -> Forall2 (expr_typ gc lc) args tys.
Proof.
  intros gc lc args. induction args as [|a args' IH]; intros tys H; simpl in H.
  - inversion H. constructor.
  - destruct (infer_expr gc lc a) eqn:Ha; [|discriminate].
    destruct (infer_args gc lc args') eqn:Hargs; [|discriminate].
    inversion H; subst. constructor; auto using infer_expr_sound.
Qed.


(*  Context of a class: what its declarations add to a context gc        *)
(*  (the gc' of toplvl_typ W c gc t gc' when the class is well typed)    *)

Fixpoint decl_ctx (gc : global_c) (t : topLvl) : global_c :=
  match t with
  | classVarDecl x e =>
      match infer_expr gc empty e with
      | Some ty => update_varsc_store gc x ty
      | None => gc
      end
  | signalDecl sig ps => update_sigc_store gc sig (map snd ps)
  | methodDecl f ps rho _ => update_methc_store gc f (map snd ps) rho
  | sequenceTop t1 t2 => decl_ctx (decl_ctx gc t1) t2
  | _ => gc
  end.

(* The world context of a program: the context of each class *)
Definition prog_ctx (ts : list topLvl) : world_c :=
  map (decl_ctx empty_global_c) ts.

(* Versions of T_TOPSEQ and T_CLASSVAR whose resulting context is given by decl_ctx *)
Lemma T_TOPSEQ_ctx : forall W c gc t1 t2,
  toplvl_typ W c gc t1 (decl_ctx gc t1) ->
  toplvl_typ W c (decl_ctx gc t1) t2 (decl_ctx (decl_ctx gc t1) t2) ->
  toplvl_typ W c gc (sequenceTop t1 t2) (decl_ctx gc (sequenceTop t1 t2)).
Proof.
  intros. eapply T_TOPSEQ; eassumption.
Qed.

Lemma T_CLASSVAR_ctx : forall W c gc x e t,
  varsc_store gc x = None ->
  infer_expr gc empty e = Some t ->
  toplvl_typ W c gc (classVarDecl x e) (decl_ctx gc (classVarDecl x e)).
Proof.
  intros. simpl. rewrite H0.
  apply T_CLASSVAR; [assumption | apply infer_expr_sound; assumption].
Qed.


(*  Tactics to type examples *)

(* Side conditions: lookups, expression types, NoDup of parameters, ... *)
Ltac tsolve :=
  match goal with
  | |- expr_typ _ _ _ _ => apply infer_expr_sound; reflexivity
  | |- Forall2 (expr_typ _ _) _ _ => apply infer_args_sound; reflexivity
  | |- NoDup _ => simpl; repeat constructor; simpl; intuition discriminate
  | |- retok _ _ _ => simpl; first [exact I | split; reflexivity]
  | |- _ <= _ => apply PeanoNat.Nat.leb_le; reflexivity
  | |- _ => reflexivity
  end.

(* Typing of a statement, choosing the rule from the shape of the statement *)
Ltac styp :=
  match goal with
  | |- stmt_typ _ _ _ pass _ => apply T_PASS
  | |- stmt_typ _ _ _ (sequence _ _) _ => eapply T_SEQ; [styp | styp]
  | |- stmt_typ _ _ _ (varDecl _ _) _ => eapply T_VARDECL; tsolve
  | |- stmt_typ _ _ _ (assign _ _) _ =>
      first [ eapply T_ASSIGN_L; tsolve | eapply T_ASSIGN_G; tsolve ]
  | |- stmt_typ _ _ _ (ifThenElse _ _ _) _ => eapply T_IF; tprem
  | |- stmt_typ _ _ _ (whileLoop _ _) _ => eapply T_WHILE; tprem
  | |- stmt_typ _ _ _ (await _ _) _ => eapply T_AWAIT; tsolve
  | |- stmt_typ _ _ _ (callMethod _ _) _ => eapply T_CALL; tsolve
  | |- stmt_typ _ _ _ (assignCallMethod _ _ _) _ =>
      first [ eapply T_ASSIGNCALL_L; tsolve | eapply T_ASSIGNCALL_G; tsolve ]
  | |- stmt_typ _ _ _ (declCallMethod _ _ _) _ => eapply T_DECLCALL; tsolve
  | |- stmt_typ _ _ _ (bind _ _ _) _ => eapply T_BIND; tsolve
  | |- stmt_typ _ _ _ (emitSignal _ _) _ => eapply T_EMIT; tsolve
  end
with tprem :=
  match goal with
  | |- stmt_typ _ _ _ _ _ => styp
  | |- _ => tsolve
  end.

(* Typing of the declarations of a class *)
Ltac ttop :=
  match goal with
  (* class given by a name (Definition): unfold it first *)
  | |- toplvl_typ _ _ _ ?t _ =>
      let h := eval hnf in t in
      tryif constr_eq h t then fail else (change t with h; ttop)
  | |- toplvl_typ _ _ _ skip _ => apply T_SKIP
  | |- toplvl_typ _ _ _ (sequenceTop _ _) _ => apply T_TOPSEQ_ctx; [ttop | ttop]
  | |- toplvl_typ _ _ _ (classVarDecl _ _) _ => eapply T_CLASSVAR_ctx; tsolve
  | |- toplvl_typ _ _ _ (signalDecl _ _) _ => apply T_SIGNALDECL; tsolve
  | |- toplvl_typ _ _ _ (methodDecl _ _ _ _) _ => eapply T_METHODDECL; tprem
  | |- toplvl_typ _ _ _ (readyDecl _) _ => eapply T_READY; styp
  | |- toplvl_typ _ _ _ (processDecl _) _ => eapply T_PROCESS; styp
  end.

Ltac classes_run :=
  match goal with
  | |- classes_typ _ _ nil _ => apply CT_Nil
  | |- classes_typ _ _ (_ :: _) _ =>
      eapply CT_Cons; [ttop | tsolve | tsolve | classes_run]
  end.

(* A whole program: its world context is computed by prog_ctx *)
Ltac prog_ok_run :=
  match goal with
  | |- prog_ok ?ts => exists (prog_ctx ts); unfold prog_ctx; cbn [map]; classes_run
  end.


(*  Tactic to show that a program is not well typed: invert the typing
    derivation until a premise is false *)

Ltac inv_typ :=
  repeat (simpl in *; unfold retok in *;
    match goal with
    | H : classes_typ _ _ _ _ |- _ => inversion H; subst; clear H
    | H : toplvl_typ _ _ _ _ _ |- _ => inversion H; subst; clear H
    | H : stmt_typ _ _ _ _ _ |- _ => inversion H; subst; clear H
    | H : expr_typ _ _ _ _ |- _ => inversion H; subst; clear H
    | H : optype _ _ _ _ |- _ => inversion H; subst; clear H
    | H : Forall2 _ _ _ |- _ => inversion H; subst; clear H
    | H : _ /\ _ |- _ => destruct H
    | H : Some _ = Some _ |- _ => inversion H; subst; clear H
    (* lookups in a concrete context: compute them *)
    | H : _ = _ |- _ => progress (compute in H)
    end);
  try discriminate; try congruence.
