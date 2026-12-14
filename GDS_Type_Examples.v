From Stdlib Require Import String List.
Import ListNotations.
Require Import Valuation GDS_Inductive GDS_Solving GDS_Examples.
Require Import GDS_Type_System GDS_Type_Solving GDS_Type_Soundness.
Open Scope list_scope.
Open Scope string_scope.
Open Scope gds_scope.

(*  Examples for the type system:
    1. well-typed programs (the whole programs of GDS_Examples.v), and what
       type soundness gives for them;
    2. ill-typed programs with typical mistakes. Each one is rejected by the
       type system, and each one really goes wrong when it runs: it gets
       stuck (or its initialization fails). *)


(*  A well-typed program never gets stuck                                
 ------------------------------------------------------------------------*)

(* Initialization is deterministic, so the world of the example runs is the
   one of GDS_type_soundness *)
Lemma eval_expr_det : forall cs val e v1 v2,
  eval_expr cs val e v1 -> eval_expr cs val e v2 -> v1 = v2.
Proof.
  intros cs val e v1 v2 H1. revert v2.
  induction H1; intros v2' H2; inversion H2; subst; try congruence.
  match goal with
  | Ha : eval_expr _ _ e1 ?a, Hb : eval_expr _ _ e2 ?b |- _ =>
      rewrite <- (IHeval_expr1 _ Ha), <- (IHeval_expr2 _ Hb) in *
  end.
  congruence.
Qed.

Lemma init_det : forall cs t cs1 r1 p1,
  init cs t cs1 r1 p1 ->
  forall cs2 r2 p2, init cs t cs2 r2 p2 -> cs1 = cs2 /\ r1 = r2 /\ p1 = p2.
Proof.
  intros cs t cs1 r1 p1 H. induction H; intros cs' r' p' H'; inversion H'; subst; auto.
  - (* class variable: the initializer has a single value *)
    match goal with
    | Ha : eval_expr _ _ e ?a, Hb : eval_expr _ _ e ?b |- _ =>
        rewrite (eval_expr_det _ _ _ _ _ Ha Hb)
    end. auto.
  - (* t1; t2 *)
    match goal with
    | Ha : init cs t1 _ _ _, Hb : init _ t2 _ _ _ |- _ =>
        destruct (IHinit1 _ _ _ Ha) as (<- & <- & <-);
        destruct (IHinit2 _ _ _ Hb) as (<- & <- & <-)
    end.
    split; [reflexivity | split; congruence].
Qed.

Lemma init_all_det : forall ts w1 r1 p1,
  init_all ts w1 r1 p1 ->
  forall w2 r2 p2, init_all ts w2 r2 p2 -> w1 = w2 /\ r1 = r2 /\ p1 = p2.
Proof.
  intros ts w1 r1 p1 H. induction H; intros w2 r2 p2 H'; inversion H'; subst; auto.
  match goal with
  | Ha : init empty_cs t _ _ _, Hb : init_all ts _ _ _ |- _ =>
      destruct (init_det _ _ _ _ _ H _ _ _ Ha) as (<- & <- & <-);
      destruct (IHinit_all _ _ _ Hb) as (<- & <- & <-)
  end.
  auto.
Qed.

(* A program gets stuck: after its initialization, running it (with n
   frames) reaches a configuration that cannot step and is not finished *)
Definition gets_stuck (n : nat) (ts : list topLvl) : Prop :=
  exists w readys processes cfg,
    init_all ts w readys processes
    /\ pmulti processes {| c_world := w; c_code := class_frames 0 readys; c_frames := n |} cfg
    /\ (forall cfg', ~ pstep processes cfg cfg')
    /\ ~ (c_code cfg = pass /\ c_frames cfg = 0).

(* Consequence of GDS_type_soundness *)
Theorem well_typed_not_stuck : forall n ts,
  prog_ok ts -> ~ gets_stuck n ts.
Proof.
  intros n ts Hok (w & r & p & cfg & Hi & Hm & Hns & Hnd).
  destruct (GDS_type_soundness ts n Hok) as (w' & r' & p' & Hi' & Hsafe).
  destruct (init_all_det _ _ _ _ Hi' _ _ _ Hi) as (-> & -> & ->).
  destruct (Hsafe cfg Hm) as [Hdone | [cfg'' Hs]].
  - exact (Hnd Hdone).
  - exact (Hns cfg'' Hs).
Qed.

(* And the initialization of a well-typed program never fails *)
Corollary well_typed_inits : forall ts,
  prog_ok ts -> exists w readys processes, init_all ts w readys processes.
Proof.
  intros ts Hok. destruct (GDS_type_soundness ts 0 Hok) as (w & r & p & Hi & _).
  eauto.
Qed.


(*  Well-typed programs 
 ----------------------------*)

(* The whole programs of GDS_Examples.v are well typed *)
Example cls_typed : prog_ok ([cls]).
Proof. prog_ok_run. Qed.

Example cls2_typed : prog_ok ([cls2]).
Proof. prog_ok_run. Qed.

Example cls3_typed : prog_ok ([cls3]).
Proof. prog_ok_run. Qed.

Example two_classes_typed : prog_ok ([emitter; listener]).
Proof. prog_ok_run. Qed.

Example two_classes_order_typed : prog_ok ([listener'; emitter]).
Proof. prog_ok_run. Qed.

(* So, for any number of frames, they never get stuck. For example: *)
Example two_classes_never_stuck : forall n, ~ gets_stuck n ([emitter; listener]).
Proof. intro n. apply well_typed_not_stuck. exact two_classes_typed. Qed.

(* The examples of GDS_Examples.v check that the programs reach a final
   state; type soundness says more: every state they reach, for any number
   of frames, is finished or can step *)
Example cls_safe : forall n cfg',
  exists w readys processes,
    init_all ([cls]) w readys processes /\
    (pmulti processes {| c_world := w; c_code := class_frames 0 readys; c_frames := n |} cfg' ->
     (c_code cfg' = pass /\ c_frames cfg' = 0) \/ exists cfg'', pstep processes cfg' cfg'').
Proof.
  intros n cfg'.
  destruct (GDS_type_soundness _ n cls_typed) as (w & r & p & Hi & Hsafe).
  exists w, r, p. split; [exact Hi | apply Hsafe].
Qed.


(*  Ill-typed programs
 --------------------------------------------------*)

(* Runs a program until it cannot step, then shows that it is stuck *)
Ltac inv_stuck :=
  repeat (simpl in *;
    match goal with
    | H : pstep _ _ _ |- _ => inversion H; subst; clear H
    | H : step _ _ _ _ _ _ _ |- _ => inversion H; subst; clear H
    | H : Forall2 _ _ _ |- _ => inversion H; subst; clear H
    | H : eval_expr _ _ _ _ |- _ => inversion H; subst; clear H
    | H : Some _ = Some _ |- _ => inversion H; subst; clear H
    (* lookups in a concrete world: compute them *)
    | H : _ = _ |- _ => progress (compute in H)
    end);
  try discriminate; try congruence.

Ltac stuck_run :=
  unfold gets_stuck; do 4 eexists;
  split; [init_all_run |];
  split; [repeat (eapply PM_Step; [pstep_run |]); apply PM_Refl |];
  split; [intros cfg' Hs; inv_stuck | simpl; intros [Hc _]; discriminate].


(* 1. Adding a bool to a nat *)
Definition bad_add : topLvl := <[ var "x" := 1 + true ]>.

Example bad_add_ill_typed : ~ prog_ok ([bad_add]).
Proof. intros [W H]. unfold bad_add in H. inv_typ. Qed.

(* At runtime, the initializer has no value: initialization fails *)
Example bad_add_no_init : ~ exists w readys processes, init_all ([bad_add]) w readys processes.
Proof.
  intros (w & r & p & H). unfold bad_add in H.
  repeat match goal with
  | H : init_all _ _ _ _ |- _ => inversion H; subst; clear H
  | H : init _ _ _ _ _ |- _ => inversion H; subst; clear H
  | H : eval_expr _ _ _ _ |- _ => inversion H; subst; clear H
  end.
  discriminate.
Qed.


(* 2. Assigning a bool to a nat variable. GDScript is dynamically typed:
   the assignment itself runs, and the program gets stuck later, when the
   variable is used as a nat *)
Definition bad_assign : topLvl := <[
  var "hp" := 10 ;
  ready do "hp" := false ; "hp" := "hp" - 1 end
]>.

Example bad_assign_ill_typed : ~ prog_ok ([bad_assign]).
Proof. intros [W H]. unfold bad_assign in H. inv_typ. Qed.

Example bad_assign_stuck : gets_stuck 0 ([bad_assign]).
Proof. stuck_run. Qed.


(* 3. Calling a method with the wrong number of arguments *)
Definition bad_arity : topLvl := <[
  var "hp" := 10 ;
  func "heal" (("amount", TNat)) do "hp" := "hp" + "amount" end ;
  ready do "heal" () end
]>.

Example bad_arity_ill_typed : ~ prog_ok ([bad_arity]).
Proof. intros [W H]. unfold bad_arity in H. inv_typ. Qed.

Example bad_arity_stuck : gets_stuck 0 ([bad_arity]).
Proof. stuck_run. Qed.


(* 4. Binding a method whose parameters do not match the signal's. The
   binding itself runs; the emission is stuck, as the method cannot receive
   the arguments of the signal *)
Definition bad_bind : topLvl := <[
  var "hp" := 10 ;
  signal "hit" () ;
  func "on_hit" (("damage", TNat)) do "hp" := "hp" - "damage" end ;
  ready do bind "on_hit" to "hit" on 0 ; emit "hit" () end
]>.

Example bad_bind_ill_typed : ~ prog_ok ([bad_bind]).
Proof. intros [W H]. unfold bad_bind in H. inv_typ. Qed.

Example bad_bind_stuck : gets_stuck 0 ([bad_bind]).
Proof. stuck_run. Qed.


(* 5. A method with a return value that awaits: its caller would have to
   wait for the value, and the semantics has no rule for that *)
Definition bad_ret : topLvl := <[
  var "x" := 0 ;
  signal "done" () ;
  func "compute" () -> ("r", TNat) do var "r" := 1 ; await "done" on 0 end ;
  ready do var "y" <- "compute" () ; "x" := "y" end
]>.

Example bad_ret_ill_typed : ~ prog_ok ([bad_ret]).
Proof. intros [W H]. unfold bad_ret in H. inv_typ. Qed.

Example bad_ret_stuck : gets_stuck 0 ([bad_ret]).
Proof. stuck_run. Qed.


(* 6. Using a local variable after the end of the block that declared it *)
Definition bad_scope : topLvl := <[
  ready do
    if true then var "y" := 1 else pass end ;
    "y" := 2
  end
]>.

Example bad_scope_ill_typed : ~ prog_ok ([bad_scope]).
Proof. intros [W H]. unfold bad_scope in H. inv_typ. Qed.

Example bad_scope_stuck : gets_stuck 0 ([bad_scope]).
Proof. stuck_run. Qed.


(* Ill-typedness also follows from type soundness: a program that gets
   stuck cannot be well typed *)
Example bad_ret_ill_typed' : ~ prog_ok ([bad_ret]).
Proof. intro H. exact (well_typed_not_stuck _ _ H bad_ret_stuck). Qed.
