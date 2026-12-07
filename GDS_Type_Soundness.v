Require Import GDS_Type_System.
Require Import GDS_Inductive.
From Stdlib Require Import List.
From Stdlib Require Import FunctionalExtensionality.
From Stdlib Require Import Lia.

(* Progress for a statements*)

Definition class_store_typ (w : world_c) (cs: class_state) (gc: global_c) : Prop :=
    local_store_typ (global_store cs) (varsc_store gc) (*both variable store match*)
    (*Metods*)
    /\ ( forall f, method_store cs f = None <-> methc_store gc f = None) (*If no method, both are empty*)
    /\ (forall f params ret body typs p,                                  (*If method, match btw code and types*)
      method_store cs f = Some (params, ret, body) ->   
      methc_store gc f = Some (typs, p) ->
      length params = length typs /\ ret = option_map fst p)

    (*Signals*)
    /\ (forall sig, signal_store cs sig = None <-> sigc_store gc sig = None )
    /\ (forall sig params typs, 
      signal_store cs sig = Some params ->
      sigc_store gc sig = Some typs ->
      length params = length typs)

    (*Bindings*)
    /\ (forall sig typs classn meth,
      sigc_store gc sig = Some typs -> (*for all sig with typs*)
      In (classn, meth) (list_or_nil (signal_bindings cs sig)) -> (*pair (class, meth) bound to sig*)
      exists gcn p, nth_error w classn = Some gcn /\ methc_store gcn meth = Some (typs, p)) (*exists in correct context*)
    
    (*Method bodies: typed from the parameters' context, in any class with context gc*)
    /\ (forall f params ret body typs p c,
      method_store cs f = Some (params, ret, body) ->
      methc_store gc f = Some (typs, p) ->
      nth_error w c = Some gc ->
      exists lcb, stmt_typ w c (params_ctx (combine params typs)) body lcb /\ retok p lcb body)

    (*Waiting bodies: each saved continuation is typed in its class, with its saved store*)
    /\ (forall sig ck k valk,
      In (ck, k, valk) (list_or_nil (waiting_bodies cs sig)) ->
      exists lck lck', local_store_typ valk lck /\ stmt_typ w ck lck k lck')
.

Definition world_store_typ (w : world) (wc : world_c) : Prop :=
    Forall2 (class_store_typ wc) w wc
.

Lemma Forall2_nth_right : forall {A B} (R : A -> B -> Prop) l1 l2 i y,
  Forall2 R l1 l2 ->
  nth_error l2 i = Some y ->
  exists x, nth_error l1 i = Some x /\ R x y.
Proof.
  intros. revert i H0.
  induction H; intros i Hi; destruct i; simpl in *; try discriminate.
  - inversion Hi; subst. eauto.
  - apply IHForall2. assumption.
Qed.

Lemma world_lookup : forall wc wr c gc,
  world_store_typ wr wc ->
  nth_error wc c = Some gc ->
  exists cs, nth_error wr c = Some cs /\ class_store_typ wc cs gc.
Proof.
  intros. eapply Forall2_nth_right; eauto.
Qed.

(* A well-typed expression evaluates to a value of its type *)
Lemma expr_progress : forall W cs gc val lc e t,
  class_store_typ W cs gc ->
  local_store_typ val lc ->
  expr_typ gc lc e t ->
  exists v, eval_expr cs val e v /\ value_typing v t.
Proof.
  intros.
  destruct H, H0.
  induction H1.
  - eexists. split; constructor.
  - eexists. split; constructor.
  - (* local variable *)
    destruct (val x) as [v|] eqn:E.
    + exists v. split; [constructor; assumption | eapply H3; eauto].
    + apply H0 in E. congruence.
  - (* class variable *)
    assert (val x = None) as Ex by (apply H0; assumption).
    destruct (global_store cs x) as [v|] eqn:E.
    + exists v. split.
      * apply VarLookupGlobal; assumption.
      * destruct H as [H H']. eapply H'. eapply E. eapply H4. 
    + apply H in E. congruence.
  - (* binop *)
    destruct (IHexpr_typ1 H H2 H0 H3) as [v1 [Ev1 Tv1]].
    destruct (IHexpr_typ2 H H2 H0 H3) as [v2 [Ev2 Tv2]].
    destruct (op_requirement _ _ _ _ _ _ H1 Tv1 Tv2) as [v [Hop Tv]].
    exists v. split; [econstructor; eauto | assumption].
Qed.

(* List version of expr_progress: all the arguments evaluate, with their types *)
Lemma exprs_progress : forall W cs gc val lc args tys,
  class_store_typ W cs gc ->
  local_store_typ val lc ->
  Forall2 (expr_typ gc lc) args tys ->
  exists vs, Forall2 (eval_expr cs val) args vs /\ Forall2 value_typing vs tys.
Proof.
  intros.
  induction H1.
  - exists nil. split; constructor.
  - destruct (expr_progress W cs gc val lc x y H H0 H1).
    destruct H3. destruct IHForall2. destruct H5.
    exists (x0 :: x1); split; constructor; assumption.
Qed.

(* bind_args succeeds when there are as many values as parameters *)
Lemma bind_args_some : forall params vs,
  length params = length vs ->
  exists valf, bind_args params vs = Some valf.
Proof.
  induction params; intros.
  destruct vs; simpl in *.
  - eexists; reflexivity.
  - discriminate.
  - simpl in *. destruct vs.
    * discriminate.
    * simpl in *; injection H as H; destruct (IHparams vs); simpl in *.
      + assumption.
      + exists (Valuation.t_update x a v). rewrite H0. reflexivity.
Qed.

(* method_frames succeeds on a list of bindings whose methods all exist
   with parameter types tys, when there are as many values as types *)
Lemma method_frames_some_list : forall wc wr typs vs meths,
  world_store_typ wr wc ->
  length vs = length typs ->
  (forall cm m, In (cm, m) meths ->
     exists gcm p, nth_error wc cm = Some gcm /\ methc_store gcm m = Some (typs, p)) ->
  exists calls, method_frames wr meths vs = Some calls.
Proof.
  intros.
  induction meths.
  - exists pass. simpl. reflexivity.
  - destruct a; destruct (H1 n s (or_introl eq_refl)) as [gcm [p [Hnth Hmeth]]].
    destruct (world_lookup _ _ _ _ H Hnth) as [csm [Hcnth Hc]].
    pose proof Hc. destruct H2 as [_[Hmst[Hmth _]]].
    destruct (method_store csm s) as [[[params ret] body]|] eqn:Hmeths.
    destruct (Hmth _ _ _ _ _ _ Hmeths Hmeth).
    assert (H4: length params = length vs). {congruence. }
    destruct (bind_args_some params vs H4).
    destruct IHmeths. {intros. eapply H1. right. assumption. }
    * exists (sequence (frame n x body) x0). simpl. rewrite Hcnth, Hmeths, H6, H5. reflexivity.
    * eapply Hmst in Hmeths. congruence.
  Qed.

(* The bindings of signal sig in class cs: their method_frames succeed *)
Lemma method_frames_some : forall W wr cs gc sig tys vs,
  world_store_typ wr W ->
  class_store_typ W cs gc ->
  sigc_store gc sig = Some tys ->
  length vs = length tys ->
  exists calls, method_frames wr (list_or_nil (signal_bindings cs sig)) vs = Some calls.
Proof.
  intros.
  pose proof H0. destruct H3 as [_ [_ [_ [_ [_ [Hsig _]]]]]].
  eapply (method_frames_some_list W wr tys _); try eauto.
Qed.

(* If a well-typed statement starts with await sig k, class k exists *)
Lemma head_await_class : forall W c lc s lc' sig k s',
  stmt_typ W c lc s lc' ->
  head_await s = Some (sig, k, s') ->
  exists gck, nth_error W k = Some gck.
Proof.
  intros.
  revert sig k s' H0.
  induction H; intro; simpl in *; try discriminate.
  - destruct (head_await s1) eqn: H'. destruct p as [[s0 k0] st0].
    * intros. inversion H1. subst. eapply IHstmt_typ1. reflexivity.
    * discriminate.
  - intros. inversion H1. subst. eexists gcn. assumption.
Qed.

Lemma na_true_noawait : forall s,
  na s = true -> head_await s = None.
Proof.
  induction s; intros; simpl in *; try reflexivity; try discriminate.
  apply andb_prop in H. destruct H.
  rewrite IHs1; [reflexivity | exact H].
Qed.

Lemma Statement_Progress: 
(*f ⊢ e: τ then either e is a value or there exists an e′ such that e → e*)
    forall (w: world_c) (wr: world) (l l': local_c) (s: stmt) (n: nat) (v: valuation), 
    local_store_typ v l -> 
    world_store_typ wr w ->
    stmt_typ w n l s l' -> 
    s = pass \/ 
    (exists sig k s', head_await s = Some (sig, k, s')) \/  (*parce que sinon il step pas**)
    (exists w' v' s', step wr n v s w' v' s').
Proof.
    intros.
    revert v H.
    pose proof I as H.
    induction H1; clear H; intros v H.
    - left; reflexivity. 
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1. 
      apply (expr_progress _ _ _ _ _ _ _ H4 H) in H3. destruct H3. destruct H3.
      repeat right. eexists _, _ , _. eapply S_VarDecl. 
        * eapply H1.
        * destruct H as [H _]. apply H. apply H2.
        * eapply H3.
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1.  
      apply (expr_progress _ _ _ _ _ _ _ H4 H) in H3. destruct H3. destruct H3.
      destruct (v x) eqn:v1.
        * repeat right; eexists _, _ , _; eapply S_AssignL; try eapply H1; try eapply H3. eapply v1.
        * destruct H as [H _]; apply H in v1; congruence.
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1.  
      apply (expr_progress _ _ _ _ _ _ _ H5 H) in H4. destruct H4. destruct H4.
      destruct H5; destruct (global_store x0 x) as [vx|] eqn:gx.
        * repeat right; eexists _, _ , _. eapply S_AssignG;
          try eapply H1; try eapply H4.
          destruct H as [H _]; apply H. assumption. eauto.
        * eapply H5 in gx; congruence.
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1.  
      apply (expr_progress _ _ _ _ _ _ _ H5 H) in H2. destruct H2. destruct H2.
      inversion H6; subst; destruct b eqn:b';
      repeat right; eexists _, _ , _.
        *eapply S_IfT; [eapply H1 | eapply H2].
        *eapply S_IfF; [eapply H1 | eapply H2].
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1.  
      apply (expr_progress _ _ _ _ _ _ _ H5 H) in H2. destruct H2. destruct H2.
      inversion H6; subst; destruct b eqn:b';
      repeat right; eexists _, _ , _.
        * eapply S_WhileT; [eapply H1 | eapply H2].
        * eapply S_WhileF; [eapply H1 | eapply H2].
    - destruct (IHstmt_typ1 H0 v H) as [Hp | [[sig [k [s' Hsig]]] | [w' [v' [s' Hstep]]]]]; subst.
        * repeat right; eexists _, _, _. eapply S_SeqPass.
        * right; left. exists sig, k, (sequence s' s2); simpl; rewrite Hsig; reflexivity.
        * repeat right; eexists _, _, _. eapply S_Seq; eapply Hstep.
    - right; left. exists sig, n, pass. simpl. reflexivity.
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1.
      destruct (method_store x f) as [[[params ret]body] |] eqn:mes.
      pose proof H4.
      destruct H5 as [_ [_ [Hmet _]]]. destruct (Hmet f params ret body tys rho mes H2).
      destruct (exprs_progress W x gc v lc args tys H4 H H3) as [vs [Hvs _]].
      assert (H7 : length params = length vs). {
        rewrite H5. apply Forall2_length in H3, Hvs. congruence.
      }
      destruct (bind_args_some params vs H7) as [v' Hbind].
        * repeat right; eexists _, _, _; eapply S_Call; eauto.
        * eapply H4 in mes. rewrite mes in H2. discriminate.
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1.
      destruct (method_store x0 f) as [[[params ret]body] |] eqn:mes.
      pose proof H5.
      destruct H6 as [_ [_ [Hmet _]]]. destruct (Hmet f params ret body tys _ mes H2).
      destruct (exprs_progress W x0 gc v lc args tys H5 H H3) as [vs [Hvs _]].
      assert (H8 : length params = length vs). {
        rewrite H6; apply Forall2_length in H3, Hvs; congruence.
      }
      destruct (bind_args_some params vs H8) as [v' Hbind].
      simpl in H7. subst ret.
        * repeat right; eexists _, _, _. eapply S_AssignCall; eauto.
        * eapply H5 in mes. rewrite mes in H2. discriminate.
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1.
      destruct (method_store x0 f) as [[[params ret]body] |] eqn:mes.
      pose proof H6.
      destruct H7 as [_ [_ [Hmet _]]]. destruct (Hmet f params ret body tys _ mes H2).
      destruct (exprs_progress W x0 gc v lc args tys H6 H H3) as [vs [Hvs _]].
      assert (Hlen : length params = length vs). {
        rewrite H7; apply Forall2_length in H3, Hvs; congruence.
      }
      destruct (bind_args_some params vs Hlen) as [v' Hbind].
      simpl in H7. subst ret.
        * repeat right; eexists _, _, _. eapply S_AssignCall; eauto.
        * eapply H6 in mes. rewrite mes in H2. discriminate.
    - apply (world_lookup _ _ _ _ H0) in H1. destruct H1. destruct H1.
      destruct (method_store x0 f) as [[[params ret]body] |] eqn:mes.
      pose proof H5.
      destruct H6 as [_ [_ [Hmet _]]]. destruct (Hmet f params ret body tys _ mes H2).
      destruct (exprs_progress W x0 gc v lc args tys H5 H H3) as [vs [Hvs _]].
      assert (Hlen : length params = length vs). {
        rewrite H6; apply Forall2_length in H3, Hvs; congruence.
      }
      destruct (bind_args_some params vs Hlen) as [v' Hbind].
      simpl in H7. subst ret.
        * repeat right; eexists _, _, _. eapply S_DeclCall; eauto.
        * eapply H5 in mes. rewrite mes in H2. discriminate.
    - destruct (world_lookup _ _ n gcn H0 H2) as [csn [H5 H6]].
      destruct (world_lookup _ _ c gc H0 H1) as [csn' [H5' H6']].
      pose proof H6 as [_ [_ [_ [Sig _]]]].
      destruct (signal_store csn sig) as [params|] eqn:Hst.
      destruct (method_store csn' f) as [[[params' ret]body] |] eqn:mes.
        * repeat right; eexists _, _, _. eapply S_Bind; eauto.
        * pose proof H6' as [_ [Sig' _]]. apply Sig' in mes. congruence.
        * eapply Sig in Hst. rewrite Hst in H4. discriminate.
    - destruct (world_lookup _ _ c gc H0 H1) as [csn [H5 H6]].
      destruct (signal_store csn sig) as [params|] eqn:Hst;
      pose proof H6 as [_ [_ [_ [Sig [Hsig _]]]]].
      destruct (exprs_progress W _ gc v lc args tys H6 H H3) as [vs [Hvs _]].
      assert (Hl : length args = length vs). {
        eapply Hsig in Hst. apply Forall2_length in H3, Hvs. congruence. eapply H2.
      }
      assert (Hlv : length vs = length tys). { apply Forall2_length in H3. congruence. }
      destruct (method_frames_some W wr csn gc sig tys vs H0 H6 H2 Hlv) as [cs Hc].
        * repeat right; eexists _, _, _. eapply S_Emit; eauto.
          + apply (Hsig sig params tys) in Hst. apply Forall2_length in H3, Hvs. congruence. exact H2.  
        * eapply Sig in Hst. rewrite Hst in H2. discriminate. 
    - repeat right; eexists _, _, _. eapply S_EndScope.
    - destruct (IHstmt_typ H0 valf H1) as [Hp | [[sig [k [s' Hsig]]] | [w' [v' [s' Hstep]]]]].
      * subst; repeat right; eexists _, _, _; apply S_FrameDone.
      * destruct (head_await_class W cf lcf s lcf' sig k s'); try eauto.
        destruct (world_lookup W wr k x H0 H3). destruct H4.
        repeat right. eexists _, _, _. apply S_FrameAwait; try eauto.
      * repeat right. eexists _, _, _. apply S_Frame. eapply Hstep.
    - destruct (IHstmt_typ H0 valf H2) as [Hp | [[sig [k [s' Hsig]]] | [w' [v' [s' Hstep]]]]].
      * subst. destruct H2. destruct (valf r) eqn: Hr.
        + repeat right. eexists _, _, _. eapply S_RetDone. eapply Hr.
        + eapply H2 in Hr. inversion H3. subst. rewrite Hr in H4. discriminate.
      * eapply na_true_noawait in H5. congruence.
      * repeat right; eexists _, _, _. eapply S_RetFrame. eapply Hstep.
Qed.

(* Progress for a whole program*)

Inductive top_code : stmt -> Prop :=
  | TC_Pass : top_code pass
  | TC_Frame : forall cf valf s, top_code (frame cf valf s)
  | TC_Seq : forall s1 s2, top_code s1 -> top_code s2 -> top_code (sequence s1 s2).

(* top-level code never starts with an await *)
Lemma top_code_no_await : forall s, top_code s -> head_await s = None.
Proof.
  intros.
  induction H; simpl; try reflexivity.
  rewrite IHtop_code1. reflexivity.
Qed.

(* a step of top-level code doesn't change the outer store *)
Lemma top_code_step_val : forall s w c val w' val' s',
  top_code s -> step w c val s w' val' s' -> val' = val.
Proof.
  intros.
  revert w val w' val' s' H0.
  induction H; intros w val w' val' s' H'; inversion H'; subst; auto.
  eapply IHtop_code1. eauto.
Qed.

Definition config_typ (W : world_c) (cfg : config) : Prop :=
  world_store_typ (c_world cfg) W
  /\ top_code (c_code cfg)
  /\ exists lc', stmt_typ W 0 Valuation.empty (c_code cfg) lc'.


Theorem Process_Progress : forall processes W cfg,
  config_typ W cfg ->
  (c_code cfg = pass /\ c_frames cfg = 0)
  \/ exists cfg', pstep processes cfg cfg'.
Proof.
  intros.
  destruct cfg. destruct H. destruct H0. simpl in *.
   assert (Hl : local_store_typ Valuation.empty Valuation.empty).
  { split.
    - intro. split; intro; reflexivity.
    - intros. discriminate. }
  destruct H1.
  destruct (Statement_Progress W c_world Valuation.empty x c_code 0 Valuation.empty Hl H H1).
  - subst; destruct c_frames.
    * left; auto.
    * right; eexists. apply P_NextFrame.
  - destruct H2.
    * destruct H2 as [s [n [st H2]]]. rewrite (top_code_no_await c_code H0) in H2. discriminate.
    * destruct H2 as [w' [v' [st' H2]]]. 
    assert (Hv : v' = Valuation.empty). { apply (top_code_step_val c_code c_world 0 Valuation.empty w' v' st' H0 H2). }
    subst. right. eexists. apply P_Step. eauto. 
Qed.   


(* Preservation *)
(* If ⊢ e: τ and e → e′ then ⊢ e ′: τ .*)

(* The value of a well-typed expression has its type *)
Lemma expr_preservation : forall W cs gc val lc e t v,
  class_store_typ W cs gc ->
  local_store_typ val lc ->
  expr_typ gc lc e t ->
  eval_expr cs val e v ->
  value_typing v t.
Proof.
  intros.
  revert v H2.
  induction H1; intros; inversion H2; subst;
  destruct H0.
  - constructor.
  - constructor.
  - eapply H3; eauto.
  - assert (lc x = None). {eapply H0. assumption. } congruence.
  - assert (val x = None). {eapply H0. assumption. } inversion H3; subst. congruence.
    destruct H as [[H H'] _]. eapply H'; eauto.
  - assert (Ht1: value_typing v1 t1). { apply IHexpr_typ1; eauto. split; eauto. }
    assert (Ht2: value_typing v2 t2). {apply IHexpr_typ2; eauto. split; eauto. }
    destruct (op_requirement b t1 t2 t v1 v2 H1 Ht1 Ht2). eauto.
    destruct H4. rewrite H4 in H11. inversion H11. subst. exact H5.
Qed.

(* Adding x |-> v to the store and x |-> t to the context keeps them matching *)
Lemma local_store_typ_update : forall val lc x v t,
  local_store_typ val lc ->
  value_typing v t ->
  local_store_typ (Valuation.t_update val x v) (Valuation.t_update lc x (Some t)).
Proof.
  intros. destruct H.
  unfold Valuation.t_update, value_to_option. split.
  - intro x'. destruct (String.eqb x x'); split; try discriminate; eapply H.
  - intro x'. intros. destruct (String.eqb x x').
    * inversion H2; inversion H3. subst. exact H0.
    * eapply H1; eauto.
Qed.

Lemma local_store_typ_assign : forall val lc x v t,
  local_store_typ val lc ->
  lc x = Some t ->
  value_typing v t ->
  local_store_typ (Valuation.t_update val x v) lc.
Proof.
  intros. destruct H.
  unfold Valuation.t_update, value_to_option. split.
  - intro x'. destruct (String.eqb x x') eqn: Hb.
    * apply String.eqb_eq in Hb; subst. rewrite H0. split; discriminate.
    * eapply H.
  - intro x'. intros. destruct (String.eqb x x') eqn: Hb.
    * apply String.eqb_eq in Hb. subst.
      inversion H3; subst. rewrite H0 in H4. inversion H4. subst. exact H1.
    * eapply H2; eauto.
Qed.

(* Replacing the i-th element by one still related to the i-th element of l2 *)
Lemma Forall2_replace_nth : forall {A B} (R : A -> B -> Prop) l1 l2 i x y,
  Forall2 R l1 l2 ->
  nth_error l2 i = Some y ->
  R x y ->
  Forall2 R (replace_nth l1 i x) l2.
Proof.
  intros. revert i H0.
  induction H; intros; destruct i; simpl in *; try discriminate.
  - inversion H0; subst; constructor; inversion H2; subst; eauto.
  - constructor. assumption. apply IHForall2. assumption.
Qed.

(* Updating a global with a value of its type keeps the class typed *)
Lemma class_store_typ_update : forall W cs gc x v t,
  class_store_typ W cs gc ->
  varsc_store gc x = Some t ->
  value_typing v t ->
  class_store_typ W (update_gs cs x v) gc.
Proof.
  intros. 
  destruct H. split.
  - simpl. apply (local_store_typ_assign _ _ _ _ t); eauto.
  - eauto.
Qed.

(* And so the whole world stays typed *)
Lemma world_store_typ_update : forall W wr c cs gc x v t,
  world_store_typ wr W ->
  nth_error wr c = Some cs ->
  nth_error W c = Some gc ->
  varsc_store gc x = Some t ->
  value_typing v t ->
  world_store_typ (replace_nth wr c (update_gs cs x v)) W.
Proof.
  intros.
  destruct (world_lookup W wr c gc); eauto.
  destruct H4.
  eapply Forall2_replace_nth; eauto.
  eapply class_store_typ_update; eauto; congruence.
Qed.

(* Removing what a source block declared gives back the starting context *)
Lemma decls_restore : forall W c lc s lc',
  is_source s = true ->
  stmt_typ W c lc s lc' ->
  forall y, remove_varl (decls s) lc' y = lc y.
Proof.
  intros.
  revert y.
  induction H0; intro y; unfold remove_varl, Valuation.t_update in *;
  simpl; try reflexivity; try discriminate.
  - destruct (String.eqb y x) eqn:b; destruct (String.eqb x y) eqn:b'; simpl; eauto.
    * apply String.eqb_eq in b; subst. congruence.
    * apply String.eqb_eq in b; subst. congruence.
    * apply String.eqb_neq in b; apply String.eqb_eq in b'; subst. congruence.
  -  simpl in *. apply andb_prop in H. destruct H.
    specialize (IHstmt_typ1 H y). specialize (IHstmt_typ2 H0 y).
    rewrite existsb_app.
    destruct (existsb (String.eqb y) (decls s1)); destruct (existsb (String.eqb y) (decls s2));
    simpl in *; congruence.    
  - destruct (String.eqb y x) eqn:b ; destruct (String.eqb x y) eqn:b'; simpl; try reflexivity.
    * apply String.eqb_eq in b; subst. congruence.
    * apply String.eqb_eq in b; subst. congruence.
    * apply String.eqb_neq in b; apply String.eqb_eq in b'; subst. congruence.
Qed.

(* List version of expr_preservation: the argument values have the parameter types *)
Lemma exprs_preservation : forall W cs gc val lc args tys vs,
  class_store_typ W cs gc ->
  local_store_typ val lc ->
  Forall2 (expr_typ gc lc) args tys ->
  Forall2 (eval_expr cs val) args vs ->
  Forall2 value_typing vs tys.
Proof.
  intros. revert vs H2.
  induction H1; intros; inversion H2; inversion H3; subst.
  - constructor.
  - constructor.
    * eapply expr_preservation; eauto.
    * apply IHForall2. assumption. 
  - constructor.
    * eapply expr_preservation; eauto.
    * apply IHForall2. assumption.
Qed. 

(* The store built by a call matches the parameters' context *)
Lemma bind_args_typ : forall params vs tys valf,
  bind_args params vs = Some valf ->
  Forall2 value_typing vs tys ->
  local_store_typ valf (params_ctx (combine params tys)).
Proof.
  induction params;
  intros.
  - destruct vs; simpl in H; inversion H; subst; split; intros. tauto. discriminate.
  - destruct vs; simpl in H; try discriminate.
    destruct (bind_args params vs) eqn: Hb.
    * inversion H; inversion H0; inversion Hb; subst; simpl.
      eapply local_store_typ_update; eauto.
    * discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Helper lemmas for Statement_Preservation                            *)
(* ------------------------------------------------------------------ *)

(* S_RetDone: ret_stmt t v is an assign / varDecl of the value v, seen as
   an expression, which has the type of v *)
Lemma value_to_expr_typ : forall gc lc v t,
  value_typing v t ->
  expr_typ gc lc (value_to_expr v) t.
Proof.
  induction 1; simpl; constructor.
Qed.

(* S_EndScope: removing the same variables from the store and from the
   context keeps them matching *)
Lemma local_store_typ_remove : forall val lc xs,
  local_store_typ val lc ->
  local_store_typ (remove_vars xs val) (remove_varl xs lc).
Proof.
  intros val lc xs [Hdom Hty]. unfold remove_vars, remove_varl. split.
  - intro x. destruct (existsb (String.eqb x) xs); [tauto | apply Hdom].
  - intros x v t. destruct (existsb (String.eqb x) xs).
    + intros; discriminate.
    + apply Hty.
Qed.

(* S_FrameAwait: the continuation saved by an await is typed like the
   frame's code (await does not change the context) *)
Lemma head_await_typ : forall W c lc s lc' sig n k,
  stmt_typ W c lc s lc' ->
  head_await s = Some (sig, n, k) ->
  stmt_typ W c lc k lc'.
Proof.
  intros W c lc s lc' sig n k Ht. revert sig n k.
  induction Ht; intros sig' n' k' Hh; simpl in Hh; try discriminate.
  - (* sequence: the await is at the head of s1 *)
    destruct (head_await s1) as [[[sig1 n1] k1]|] eqn:E; [|discriminate].
    inversion Hh; subst.
    eapply T_SEQ; [eapply IHHt1; reflexivity | exact Ht2].
  - (* await itself: the continuation is pass *)
    inversion Hh; subst. apply T_PASS.
Qed.

(* na is kept by the code a step produces (needed for T_RETFRAME) *)
Lemma method_frames_na : forall wr ms vs calls,
  method_frames wr ms vs = Some calls ->
  na calls = true.
Proof.
  intros wr ms. induction ms as [|[cm m] ms IH]; intros vs calls H; simpl in H.
  - inversion H; reflexivity.
  - destruct (nth_error wr cm) as [csm|]; [|discriminate].
    destruct (method_store csm m) as [[[params ret] body]|]; [|discriminate].
    destruct (method_frames wr ms vs) as [rest|] eqn:E; [|discriminate].
    destruct (bind_args params vs); [|discriminate].
    inversion H; subst. simpl. eapply IH; eauto.
Qed.

Lemma waiting_frames_na : forall ws,
  na (waiting_frames ws) = true.
Proof.
  induction ws as [|[[ck k] valk] ws IH]; [reflexivity|].
  unfold waiting_frames in *. simpl. exact IH.
Qed.

Lemma na_step : forall w c val s w' val' s',
  step w c val s w' val' s' ->
  na s = true ->
  na s' = true.
Proof.
  induction 1; intros Hna; simpl in *;
  repeat match goal with H : andb _ _ = true |- _ => apply andb_prop in H; destruct H end;
  try reflexivity.
  - (* S_SeqPass *) assumption.
  - (* S_Seq *) apply andb_true_intro; split; auto.
  - (* S_IfT *) rewrite Bool.andb_true_r; assumption.
  - (* S_IfF *) rewrite Bool.andb_true_r; assumption.
  - (* S_WhileT *) rewrite Bool.andb_true_r, Hna; reflexivity.
  - (* S_RetDone *) destruct t; reflexivity.
  - (* S_Emit *)
    match goal with Hm : method_frames _ _ _ = Some calls |- _ =>
      rewrite (method_frames_na _ _ _ _ Hm) end.
    apply waiting_frames_na.
Qed.

(* Updates of a class state that keep it typed *)

(* S_FrameAwait: storing a well-typed continuation *)
Lemma class_store_typ_waiting : forall W cs gc sig ck k valk lck lck',
  class_store_typ W cs gc ->
  local_store_typ valk lck ->
  stmt_typ W ck lck k lck' ->
  class_store_typ W (update_waiting_bodies cs sig (ck, k, valk)) gc.
Proof.
  intros W cs gc sig ck k valk lck lck' Hcs Hv Hk.
  destruct Hcs as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  unfold update_waiting_bodies.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
  (* only the waiting bodies changed *)
  intros sig' ck' k' valk' Hin. cbn in Hin.
  unfold Valuation.t_update in Hin.
  destruct (String.eqb sig sig') eqn:E.
  - (* the updated signal: old bodies ++ [new body] *)
    apply String.eqb_eq in E; subst sig'.
    cbn in Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + eapply H8. exact Hin.
    + destruct Hin as [Heq | []]. inversion Heq; subst. eauto.
  - eapply H8. exact Hin.
Qed.

(* S_Bind: binding a method whose parameter types are the signal's *)
Lemma class_store_typ_bind : forall W cs gc sig tys cm f gcm p,
  class_store_typ W cs gc ->
  sigc_store gc sig = Some tys ->
  nth_error W cm = Some gcm ->
  methc_store gcm f = Some (tys, p) ->
  class_store_typ W (update_signal_bindings cs sig (cm, f)) gc.
Proof.
  intros W cs gc sig tys cm f gcm p Hcs Hsig Hnth Hmeth.
  destruct Hcs as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  unfold update_signal_bindings.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [exact H4|]. split; [exact H5|].
  split; [|split; [exact H7 | exact H8]].
  (* only the bindings changed *)
  intros sig' typs classn meth Hsig' Hin. cbn in Hin.
  unfold Valuation.t_update in Hin.
  destruct (String.eqb sig sig') eqn:E.
  - (* the updated signal: old bindings ++ [(cm, f)] *)
    apply String.eqb_eq in E; subst sig'.
    rewrite Hsig in Hsig'. inversion Hsig'; subst typs.
    cbn in Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + eapply H6; eauto.
    + destruct Hin as [Heq | []]. inversion Heq; subst. eauto.
  - eapply H6; eauto.
Qed.

(* S_Emit: emptying the waiting list of a signal *)
Lemma class_store_typ_clear : forall W cs gc sig,
  class_store_typ W cs gc ->
  class_store_typ W (clear_waiting_bodies cs sig) gc.
Proof.
  intros W cs gc sig Hcs.
  destruct Hcs as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  unfold clear_waiting_bodies.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
  intros sig' ck k valk Hin. cbn in Hin.
  unfold Valuation.t_update in Hin.
  destruct (String.eqb sig sig').
  - (* the cleared signal: no body is waiting *)
    destruct Hin.
  - eapply H8. exact Hin.
Qed.

(* Replacing class c by a class state still typed by its context *)
Lemma world_store_typ_replace : forall W wr c gc cs',
  world_store_typ wr W ->
  nth_error W c = Some gc ->
  class_store_typ W cs' gc ->
  world_store_typ (replace_nth wr c cs') W.
Proof.
  unfold world_store_typ. intros. eapply Forall2_replace_nth; eauto.
Qed.

(* S_Emit: the frames of the bound methods are typed (and change nothing
   in the outer context) *)
Lemma method_frames_typ : forall W wr ms vs tys calls c lc,
  world_store_typ wr W ->
  Forall2 value_typing vs tys ->
  (forall cm m, In (cm, m) ms ->
     exists gcm p, nth_error W cm = Some gcm /\ methc_store gcm m = Some (tys, p)) ->
  method_frames wr ms vs = Some calls ->
  stmt_typ W c lc calls lc.
Proof.
  intros W wr ms vs tys calls c lc Hw Hvs Hin.
  revert calls. induction ms as [|[cm m] ms IH]; intros calls Hmf; simpl in Hmf.
  - inversion Hmf; subst. apply T_PASS.
  - (* the method m of class cm exists, with parameter types tys *)
    destruct (Hin cm m (or_introl eq_refl)) as (gcm & p & Hnth & Hmeth).
    destruct (world_lookup _ _ _ _ Hw Hnth) as (csm & Hcsm & Hcs).
    rewrite Hcsm in Hmf.
    destruct (method_store csm m) as [[[params ret] body]|] eqn:Hms; [|discriminate].
    destruct (method_frames wr ms vs) as [rest|] eqn:E; [|discriminate].
    destruct (bind_args params vs) as [valf|] eqn:Hb; [|discriminate].
    inversion Hmf; subst.
    eapply T_SEQ.
    + (* frame cm valf body: the body is typed from the parameters' context *)
      pose proof Hcs as (_ & _ & _ & _ & _ & _ & Hbody & _).
      destruct (Hbody m params ret body tys p cm Hms Hmeth Hnth) as (lcb & Hbt & _).
      eapply T_FRAME; [eapply bind_args_typ; eauto | exact Hbt].
    + (* the other bound methods *)
      apply IH; [|reflexivity].
      intros cm' m' Hin'. apply Hin. right. exact Hin'.
Qed.

(* S_Emit: the frames of the woken bodies are typed *)
Lemma waiting_frames_typ : forall W ws c lc,
  (forall ck k valk, In (ck, k, valk) ws ->
     exists lck lck', local_store_typ valk lck /\ stmt_typ W ck lck k lck') ->
  stmt_typ W c lc (waiting_frames ws) lc.
Proof.
  intros W ws c lc. induction ws as [|[[ck k] valk] ws IH]; intros Hws.
  - apply T_PASS.
  - unfold waiting_frames in *. simpl. eapply T_SEQ.
    + destruct (Hws ck k valk (or_introl eq_refl)) as (lck & lck' & Hv & Ht).
      eapply T_FRAME; eauto.
    + apply IH. intros ck' k' valk' Hin. apply Hws. right. exact Hin.
Qed.

(* The class state at index c is typed by the context at index c *)
Lemma world_lookup_eq : forall W wr c gc cs,
  world_store_typ wr W ->
  nth_error W c = Some gc ->
  nth_error wr c = Some cs ->
  class_store_typ W cs gc.
Proof.
  intros. destruct (world_lookup _ _ _ _ H H0) as (cs' & Hc & Hcls).
  rewrite H1 in Hc. inversion Hc; subst. exact Hcls.
Qed.

(* Calls (S_Call, S_AssignCall, S_DeclCall): the callee's return variable
   matches its declared type, and its body is typed from the store the
   call builds *)
Lemma call_body_typ : forall W wr c gc cs f tys p params ret body vs valf lc v args,
  world_store_typ wr W ->
  nth_error W c = Some gc ->
  nth_error wr c = Some cs ->
  methc_store gc f = Some (tys, p) ->
  method_store cs f = Some (params, ret, body) ->
  local_store_typ v lc ->
  Forall2 (expr_typ gc lc) args tys ->
  Forall2 (eval_expr cs v) args vs ->
  bind_args params vs = Some valf ->
  ret = option_map fst p
  /\ exists lcb, local_store_typ valf (params_ctx (combine params tys))
       /\ stmt_typ W c (params_ctx (combine params tys)) body lcb
       /\ retok p lcb body.
Proof.
  intros.
  assert (Hcls : class_store_typ W cs gc) by (eapply world_lookup_eq; eauto).
  pose proof Hcls as (_ & _ & Hlen & _ & _ & _ & Hbody & _).
  destruct (Hlen _ _ _ _ _ _ H3 H2) as [_ Hret].
  destruct (Hbody _ _ _ _ _ _ c H3 H2 H0) as (lcb & Hbt & Hrok).
  split; [exact Hret|]. exists lcb. split; [|split; assumption].
  eapply bind_args_typ; eauto. eapply exprs_preservation; eauto.
Qed.


Theorem Statement_Preservation:
  forall (w: world_c) (wr wr': world) (l l': local_c) (st st': stmt) (n: nat) (v v': valuation),
  world_store_typ wr w -> 
  local_store_typ v l ->
  stmt_typ w n l st l' ->
  step wr n v st wr' v' st' ->
  world_store_typ wr' w 
  /\ exists l_new, local_store_typ v' l_new
  /\ stmt_typ w n l_new st' l'.
Proof.
  intros.
  revert v v' st' wr' H0 H2.
  induction H1; intros.
  - inversion H2.
  - inversion H4; subst. split; [eauto |]. 
    exists (Valuation.t_update lc x (Some t)). split.
    * apply local_store_typ_update. assumption. 
      destruct (world_lookup W wr' c gc); eauto.
      destruct H5.
      rewrite H7 in H5. inversion H5. subst.
      eapply expr_preservation; eauto.
    * apply T_PASS.
  - inversion H4; subst; split; eauto.
    exists lc; split.
    * eapply local_store_typ_assign; eauto.
      destruct (world_lookup W wr' c gc); eauto.
      destruct H5.
      rewrite H7 in H5. inversion H5. subst.
      eapply expr_preservation; eauto.
    * apply T_PASS.
    * destruct H3. eapply H3 in H8. congruence.
    * exists lc; split; eauto. apply T_PASS.
  - inversion H5; subst; split; eauto.
    exists lc; split.
     * eapply local_store_typ_assign; eauto;
      destruct (world_lookup W wr' c gc); eauto;
      destruct H6;
      rewrite H6 in H8; inversion H8; subst.
      + destruct H4. eapply i in H1. congruence.
      + eapply expr_preservation; eauto.
    * apply T_PASS.
    * eapply (world_store_typ_update _ _ _ _ gc _ _ t) in H; eauto.
      apply (world_lookup _ _ _ _ H) in H0. destruct H0 as [x' [Hnth Hcs]].
      rewrite H8 in Hnth. inversion Hnth. subst.
      eapply expr_preservation; eauto.
    * exists lc; split; eauto. apply T_PASS.
  - inversion H5; subst.
    * split; eauto;
    exists lc; split; eauto;
    assert (Heq : remove_varl (decls s1) lc1 = lc). 
    { apply functional_extensionality. intro y. eapply decls_restore; eauto. }
    eapply T_SEQ; eauto. rewrite <- Heq. apply T_ENDSCOPE.
    * split; eauto;
    exists lc; split; eauto; 
    assert (Heq2 : remove_varl (decls s2) lc2 = lc). 
    { apply functional_extensionality. intro y. eapply decls_restore; eauto. }
    eapply T_SEQ; eauto. rewrite <- Heq2. apply T_ENDSCOPE.
  - inversion H5; subst; split; eauto;
    exists lc; split; eauto.
    * assert (Heq : remove_varl (decls s) lc' = lc).
    { apply functional_extensionality. intro y. eapply decls_restore; eauto. }
    apply T_SEQ with (lc1 := lc).
      + eapply T_SEQ; eauto; rewrite <- Heq. apply T_ENDSCOPE.
      + eapply T_WHILE; eauto.
    * apply T_PASS.
  - inversion H2; subst.
    * split; eauto.
      inversion H1_; subst.
      exists lc1. split; eauto.
    * destruct (IHstmt_typ1 H _ v' s1' wr' H0); [eauto |].
      destruct H3 as [lnew [ls stt]].
      split; eauto. 
      exists lnew; split; eauto.
      eapply T_SEQ; eauto. 
  - inversion H3.
  - inversion H4; subst; split; eauto.
    exists lc; split; eauto.
    pose proof (world_lookup _ _ _ _ H H0).
    destruct H5 as [cs' [nth cls]].
    rewrite H7 in nth. inversion nth; subst.
    pose proof cls as [_ [_ [_ [_ [_ [_ [Hbody _]]]]]]].
    destruct (Hbody f params ret body tys rho c H8 H1 H0) as [lcb [Hb _]].
    eapply T_FRAME.
    * eapply bind_args_typ; eauto.
      eapply exprs_preservation; eauto.
    * eauto.
  - (* T_ASSIGNCALL_L: x <- f(args), x local *)
    inversion H5; subst.
    split; [assumption|]. exists lc. split; [assumption|].
    edestruct call_body_typ as [Hret (lcb & Hvf & Hbt & Hrok)]; eauto.
    simpl in Hret, Hrok. injection Hret as ->. destruct Hrok as [Hr Hna].
    eapply T_RETFRAME; eauto using TG_ASSIGN_L.
  - (* T_ASSIGNCALL_G: x <- f(args), x global *)
    inversion H6; subst.
    split; [assumption|]. exists lc. split; [assumption|].
    edestruct call_body_typ as [Hret (lcb & Hvf & Hbt & Hrok)]; eauto.
    simpl in Hret, Hrok. injection Hret as ->. destruct Hrok as [Hr Hna].
    eapply T_RETFRAME; eauto using TG_ASSIGN_G.
  - (* T_DECLCALL: var x <- f(args) *)
    inversion H5; subst.
    split; [assumption|]. exists lc. split; [assumption|].
    edestruct call_body_typ as [Hret (lcb & Hvf & Hbt & Hrok)]; eauto.
    simpl in Hret, Hrok. injection Hret as ->. destruct Hrok as [Hr Hna].
    eapply T_RETFRAME; eauto using TG_DECL.
  - (* T_BIND: class n gets a new binding (c, f) for sig *)
    inversion H5; subst.
    split.
    + eapply world_store_typ_replace; eauto.
      eapply class_store_typ_bind; eauto using world_lookup_eq.
    + exists lc. split; [assumption | apply T_PASS].
  - (* T_EMIT: run the bound methods, then the woken bodies *)
    inversion H4; subst.
    match goal with
    | Hc : nth_error _ c = Some ?cs, Hmf : method_frames _ _ _ = Some _ |- _ =>
        assert (Hcls : class_store_typ W cs gc) by (eapply world_lookup_eq; eauto)
    end.
    pose proof Hcls as (_ & _ & _ & _ & _ & Hbinds & _ & Hwait).
    split.
    + eapply world_store_typ_replace; eauto. apply class_store_typ_clear. exact Hcls.
    + exists lc. split; [assumption|]. eapply T_SEQ.
      * (* each bound method takes parameters of the signal's types tys *)
        eapply method_frames_typ with (tys := tys).
        -- exact H.
        -- eapply exprs_preservation; eauto.
        -- intros cm m Hin. eapply Hbinds; [exact H1 | exact Hin].
        -- eassumption.
      * apply waiting_frames_typ. intros. eapply Hwait; eauto.
  - (* T_ENDSCOPE *)
    inversion H2; subst.
    split; [assumption|]. exists (remove_varl xs lc).
    split; [apply local_store_typ_remove; assumption | apply T_PASS].
  - (* T_FRAME *)
    inversion H3; subst.
    + (* S_Frame: the body steps, in the context of class cf *)
      edestruct IHstmt_typ as [Hw' (lnew & Hl & Ht)]; eauto.
      split; [exact Hw'|]. exists lc. split; [assumption|].
      eapply T_FRAME; eauto.
    + (* S_FrameDone *)
      split; [assumption|]. exists lc. split; [assumption | apply T_PASS].
    + (* S_FrameAwait: the continuation is stored in class n *)
      match goal with Hh : head_await s = Some _ |- _ =>
        destruct (head_await_class _ _ _ _ _ _ _ _ H1 Hh) as [gcn Hgcn] end.
      split.
      * eapply world_store_typ_replace; eauto.
        eapply class_store_typ_waiting; eauto using world_lookup_eq, head_await_typ.
      * exists lc. split; [assumption | apply T_PASS].
  - (* T_RETFRAME *)
    inversion H7; subst.
    + (* S_RetFrame: the body steps *)
      edestruct IHstmt_typ as [Hw' (lnew & Hl & Ht)]; eauto.
      split; [exact Hw'|]. exists lc. split; [assumption|].
      eapply T_RETFRAME; eauto using na_step.
    + (* S_RetDone: the body is finished, its return value goes to the target *)
      inversion H2; subst.
      match goal with Hvr : valf r = Some ?v0 |- _ =>
        assert (Hv0 : value_typing v0 t) by (destruct H1 as [_ Hty]; eapply Hty; eauto) end.
      split; [assumption|]. exists lc. split; [assumption|].
      inversion H5; subst; simpl.
      * eapply T_ASSIGN_L; eauto using value_to_expr_typ.
      * eapply T_ASSIGN_G; eauto using value_to_expr_typ.
      * eapply T_VARDECL; eauto using value_to_expr_typ.
Qed.

(* ------------------------------------------------------------------ *)
(* Preservation and soundness for whole configurations (pstep)          *)
(* ------------------------------------------------------------------ *)

(* A local store matching the empty value store is the empty context *)
Lemma local_store_typ_empty : forall lc,
  local_store_typ Valuation.empty lc ->
  lc = Valuation.empty.
Proof.
  intros lc [Hdom _]. apply functional_extensionality. intro x.
  destruct (lc x) as [t|] eqn:E; [|reflexivity].
  (* x is not in the empty store, so not in lc either *)
  assert (Hx : Valuation.empty x = @None value) by reflexivity.
  apply Hdom in Hx. congruence.
Qed.

(* The empty store matches the empty context *)
Lemma local_store_typ_empty_empty :
  local_store_typ Valuation.empty Valuation.empty.
Proof.
  split.
  - intro. split; intro; reflexivity.
  - intros. discriminate.
Qed.

(* A step of top-level code gives top-level code *)
Lemma top_code_step : forall s w c val w' val' s',
  top_code s ->
  step w c val s w' val' s' ->
  top_code s'.
Proof.
  intros s w c val w' val' s' Htc Hs. revert w val w' val' s' Hs.
  induction Htc; intros w val w' val' s' Hs; inversion Hs; subst;
  try constructor; eauto.
Qed.

(* An optional ready / process body of class i is typed in class i,
   from the empty local context *)
Definition opt_body_typ (W : world_c) (i : nat) (o : option stmt) : Prop :=
  forall b, o = Some b -> exists lc', stmt_typ W i Valuation.empty b lc'.

(* The bodies of classes i, i+1, ... (same shape as class_frames) *)
Fixpoint bodies_typ (W : world_c) (i : nat) (bs : list (option stmt)) : Prop :=
  match bs with
  | nil => True
  | b :: bs' => opt_body_typ W i b /\ bodies_typ W (S i) bs'
  end.

Lemma class_frames_top_code : forall i bs,
  top_code (class_frames i bs).
Proof.
  intros i bs. revert i. induction bs as [|b bs IH]; intros i; simpl.
  - constructor.
  - constructor; [constructor | apply IH].
Qed.

Lemma class_frames_typ : forall W i bs c lc,
  bodies_typ W i bs ->
  stmt_typ W c lc (class_frames i bs) lc.
Proof.
  intros W i bs. revert i. induction bs as [|b bs IH]; intros i c lc Hbs; simpl.
  - apply T_PASS.
  - destruct Hbs as [Hb Hbs].
    apply T_SEQ with (lc1 := lc); [| apply IH; exact Hbs].
    (* frame i empty b: the body is typed in class i from the empty context *)
    destruct b as [b|]; simpl.
    + destruct (Hb b eq_refl) as [lc' Ht].
      eapply T_FRAME; [apply local_store_typ_empty_empty | exact Ht].
    + eapply T_FRAME; [apply local_store_typ_empty_empty | apply T_PASS].
Qed.

(* The processes must be well typed: P_NextFrame starts running them *)
Theorem Process_Preservation : forall processes W cfg cfg',
  bodies_typ W 0 processes ->
  config_typ W cfg ->
  pstep processes cfg cfg' ->
  config_typ W cfg'.
Proof.
  intros processes W cfg cfg' Hps [Hw [Htc [lc' Ht]]] Hstep.
  inversion Hstep; subst; simpl in *.
  - (* P_Step: statement preservation, with the empty outer store *)
    match goal with Hs : step _ _ _ _ _ _ _ |- _ =>
      destruct (Statement_Preservation _ _ _ _ _ _ _ _ _ _
                  Hw local_store_typ_empty_empty Ht Hs) as [Hw' (lnew & Hl & Ht')];
      apply local_store_typ_empty in Hl; subst lnew;
      split; [exact Hw' | split; [eapply top_code_step; eauto | eauto]]
    end.
  - (* P_NextFrame: the processes start running *)
    split; [exact Hw|]. split; [apply class_frames_top_code|].
    exists Valuation.empty. apply class_frames_typ. exact Hps.
Qed.

Lemma Process_Preservation_multi : forall processes W cfg cfg',
  bodies_typ W 0 processes ->
  config_typ W cfg ->
  pmulti processes cfg cfg' ->
  config_typ W cfg'.
Proof.
  intros processes W cfg cfg' Hps Hc Hm. revert Hc.
  induction Hm; intros Hc; [exact Hc|].
  apply IHHm. eapply Process_Preservation; eauto.
Qed.

(* Any configuration reachable from a well-typed one is finished or can step *)
Theorem Program_Safety : forall processes W cfg cfg',
  bodies_typ W 0 processes ->
  config_typ W cfg ->
  pmulti processes cfg cfg' ->
  (c_code cfg' = pass /\ c_frames cfg' = 0)
  \/ exists cfg'', pstep processes cfg' cfg''.
Proof.
  intros processes W cfg cfg' Hps Hc Hm.
  apply (Process_Progress processes W).
  eapply Process_Preservation_multi; eauto.
Qed.

(* Same thing, stated as: a reachable configuration that cannot step is
   finished (and well typed). cfg'' must be quantified inside the
   hypothesis: "cannot step to any configuration". *)
Theorem Program_Soundness : forall processes W cfg cfg',
  bodies_typ W 0 processes ->
  config_typ W cfg ->
  pmulti processes cfg cfg' ->
  (forall cfg'', ~ pstep processes cfg' cfg'') ->
  (c_code cfg' = pass /\ c_frames cfg' = 0) /\ config_typ W cfg'.
Proof.
  intros processes W cfg cfg' Hps Hc Hm Hstuck.
  assert (Hc' : config_typ W cfg') by (eapply Process_Preservation_multi; eauto).
  split; [|exact Hc'].
  destruct (Process_Progress processes W cfg' Hc') as [Hdone | [cfg'' Hs]].
  - exact Hdone.
  - exfalso. exact (Hstuck cfg'' Hs).
Qed.


(* ------------------------------------------------------------------ *)
(* Initialization: a well-typed program always initializes, into a     *)
(* well-typed world, with well-typed ready / process bodies             *)
(* ------------------------------------------------------------------ *)

(* class_store_typ for a class whose index i is known: method bodies are
   typed in class i. During init the context gc is only partly built (it is
   not yet in W), so class_store_typ, which types bodies in every class c
   with nth_error W c = Some gc, would say nothing. *)
Definition class_store_typ_at (W : world_c) (i : nat) (cs : class_state) (gc : global_c) : Prop :=
    local_store_typ (global_store cs) (varsc_store gc)
    /\ (forall f, method_store cs f = None <-> methc_store gc f = None)
    /\ (forall f params ret body typs p,
          method_store cs f = Some (params, ret, body) ->
          methc_store gc f = Some (typs, p) ->
          length params = length typs /\ ret = option_map fst p)
    /\ (forall sig, signal_store cs sig = None <-> sigc_store gc sig = None)
    /\ (forall sig params typs,
          signal_store cs sig = Some params ->
          sigc_store gc sig = Some typs ->
          length params = length typs)
    /\ (forall sig typs classn meth,
          sigc_store gc sig = Some typs ->
          In (classn, meth) (list_or_nil (signal_bindings cs sig)) ->
          exists gcn p, nth_error W classn = Some gcn /\ methc_store gcn meth = Some (typs, p))
    /\ (forall f params ret body typs p,
          method_store cs f = Some (params, ret, body) ->
          methc_store gc f = Some (typs, p) ->
          exists lcb, stmt_typ W i (params_ctx (combine params typs)) body lcb /\ retok p lcb body)
    /\ (forall sig ck k valk,
          In (ck, k, valk) (list_or_nil (waiting_bodies cs sig)) ->
          exists lck lck', local_store_typ valk lck /\ stmt_typ W ck lck k lck').

(* Typing only depends on the class index through its context *)
Lemma stmt_typ_class_irrel : forall W c c' lc s lc',
  stmt_typ W c lc s lc' ->
  nth_error W c = nth_error W c' ->
  stmt_typ W c' lc s lc'.
Proof.
  intros W c c' lc s lc' Ht. revert c'.
  induction Ht; intros c' Hc;
  (* every premise about class c becomes a premise about class c' *)
  repeat match goal with H : nth_error W c = Some _ |- _ => rewrite Hc in H end.
  - apply T_PASS.
  - eapply T_VARDECL; eauto.
  - eapply T_ASSIGN_L; eauto.
  - eapply T_ASSIGN_G; eauto.
  - eapply T_IF; eauto.
  - eapply T_WHILE; eauto.
  - eapply T_SEQ; eauto.
  - eapply T_AWAIT; eauto.
  - eapply T_CALL; eauto.
  - eapply T_ASSIGNCALL_L; eauto.
  - eapply T_ASSIGNCALL_G; eauto.
  - eapply T_DECLCALL; eauto.
  - eapply T_BIND; eauto.
  - eapply T_EMIT; eauto.
  - apply T_ENDSCOPE.
  - eapply T_FRAME; eauto.
  - eapply T_RETFRAME; eauto.
Qed.

Lemma class_store_typ_at_typ : forall W i cs gc,
  nth_error W i = Some gc ->
  class_store_typ_at W i cs gc ->
  class_store_typ W cs gc.
Proof.
  intros W i cs gc Hi (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
  split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
  split; [exact C4|]. split; [exact C5|]. split; [exact C6|].
  split; [|exact C8].
  (* bodies are typed in class i, hence in any class c with the same context *)
  intros f params ret body typs p c Hm Hmt Hc.
  destruct (C7 _ _ _ _ _ _ Hm Hmt) as (lcb & Hb & Hr).
  exists lcb. split; [|exact Hr].
  eapply stmt_typ_class_irrel; [exact Hb|]. rewrite Hi, Hc. reflexivity.
Qed.

Lemma class_store_typ_at_empty : forall W i,
  class_store_typ_at W i empty_cs empty_global_c.
Proof.
  intros W i.
  split; [exact local_store_typ_empty_empty|].
  split; [intro; tauto|].
  split; [intros; simpl in *; discriminate|].
  split; [intro; tauto|].
  split; [intros; simpl in *; discriminate|].
  split; [intros; simpl in *; contradiction|].
  split; [intros; simpl in *; discriminate|].
  intros; simpl in *; contradiction.
Qed.

(* init stores map fst ps, the context stores map snd ps *)
Lemma combine_fst_snd : forall (ps : list (String.string * typ)),
  combine (map fst ps) (map snd ps) = ps.
Proof.
  induction ps as [|[x t] ps IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

(* expr_progress only needs the global store to be typed (class variable
   initializers are evaluated while the class is being built) *)
Lemma expr_progress_globals : forall cs gc val lc e t,
  local_store_typ (global_store cs) (varsc_store gc) ->
  local_store_typ val lc ->
  expr_typ gc lc e t ->
  exists v, eval_expr cs val e v /\ value_typing v t.
Proof.
  intros cs gc val lc e t Hg [Hdom Hty] He.
  induction He.
  - eexists; split; constructor.
  - eexists; split; constructor.
  - (* local variable *)
    destruct (val x) as [v|] eqn:E.
    + exists v. split; [constructor; assumption | eapply Hty; eauto].
    + apply Hdom in E. congruence.
  - (* class variable *)
    assert (Ex : val x = None) by (apply Hdom; assumption).
    destruct Hg as [Hgdom Hgty].
    destruct (global_store cs x) as [v|] eqn:E.
    + exists v. split; [apply VarLookupGlobal; assumption | eapply Hgty; eauto].
    + apply Hgdom in E. congruence.
  - (* binop *)
    destruct (IHHe1 Hg Hdom Hty) as [v1 [Ev1 Tv1]]. destruct (IHHe2 Hg Hdom Hty) as [v2 [Ev2 Tv2]].
    destruct (op_requirement _ _ _ _ _ _ H Tv1 Tv2) as [v [Hop Tv]].
    exists v. split; [econstructor; eauto | assumption].
Qed.

(* init never touches the signal bindings *)
Lemma init_bindings : forall cs t cs' r p,
  init cs t cs' r p ->
  signal_bindings cs' = signal_bindings cs.
Proof.
  induction 1; try reflexivity. congruence.
Qed.

(* merge_opt succeeds when the two parts declare at most one body in total *)
Lemma merge_opt_ok : forall (o1 o2 : option stmt) n1 n2,
  (o1 = None <-> n1 = 0) ->
  (o2 = None <-> n2 = 0) ->
  n1 + n2 <= 1 ->
  exists o, merge_opt o1 o2 = Some o /\ (o = None <-> n1 + n2 = 0).
Proof.
  intros [s1|] [s2|] n1 n2 H1 H2 Hn; simpl.
  - (* both declare one: impossible *)
    exfalso.
    assert (n1 <> 0) by (intro E; apply H1 in E; discriminate).
    assert (n2 <> 0) by (intro E; apply H2 in E; discriminate).
    lia.
  - exists (Some s1). split; [reflexivity|].
    assert (n1 <> 0) by (intro E; apply H1 in E; discriminate).
    split; [discriminate | lia].
  - exists (Some s2). split; [reflexivity|].
    assert (n2 <> 0) by (intro E; apply H2 in E; discriminate).
    split; [discriminate | lia].
  - exists None. split; [reflexivity|].
    assert (n1 = 0) by (apply H1; reflexivity).
    assert (n2 = 0) by (apply H2; reflexivity).
    split; [lia | reflexivity].
Qed.

Lemma merge_opt_typ : forall W i o1 o2 o,
  opt_body_typ W i o1 ->
  opt_body_typ W i o2 ->
  merge_opt o1 o2 = Some o ->
  opt_body_typ W i o.
Proof.
  intros W i [s1|] [s2|] o H1 H2 Hm; simpl in Hm; inversion Hm; subst; assumption.
Qed.

Lemma opt_body_typ_none : forall W i, opt_body_typ W i None.
Proof.
  intros W i b Hb. discriminate.
Qed.

(* One class. At most one ready / process: merge_opt never fails.
   The class has no signal binding yet (init never creates any). *)
Lemma init_typ : forall W i gc t gc' cs,
  toplvl_typ W i gc t gc' ->
  class_store_typ_at W i cs gc ->
  (forall sig, signal_bindings cs sig = None) ->
  nb_ready t <= 1 ->
  nb_prog t <= 1 ->
  exists cs' r p,
    init cs t cs' r p
    /\ class_store_typ_at W i cs' gc'
    /\ (r = None <-> nb_ready t = 0)
    /\ (p = None <-> nb_prog t = 0)
    /\ opt_body_typ W i r
    /\ opt_body_typ W i p.
Proof.
  intros W i gc t gc' cs Ht. revert cs.
  induction Ht; intros cs Hcs Hb Hr Hp; simpl in Hr, Hp.
  - (* skip *)
    exists cs, None, None.
    split; [constructor|]. split; [exact Hcs|].
    split; [split; reflexivity|]. split; [split; reflexivity|].
    split; apply opt_body_typ_none.
  - (* class variable: its initializer evaluates to a value of its type *)
    destruct Hcs as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    destruct (expr_progress_globals cs gc Valuation.empty Valuation.empty e t
                C1 local_store_typ_empty_empty H0) as [v [Hev Hvt]].
    exists (update_gs cs x v), None, None.
    split; [apply I_ClassVarDecl; [apply (proj1 C1); exact H | exact Hev]|].
    split.
    + unfold update_gs, update_varsc_store.
      split; [apply local_store_typ_update; assumption|].
      split; [exact C2|]. split; [exact C3|]. split; [exact C4|].
      split; [exact C5|]. split; [exact C6|]. split; [exact C7 | exact C8].
    + split; [split; reflexivity|]. split; [split; reflexivity|].
      split; apply opt_body_typ_none.
  - (* signal *)
    destruct Hcs as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    exists (update_signal_store cs sig (map fst ps)), None, None.
    split; [apply I_SignalDecl; apply (C4 sig); exact H|].
    split.
    + unfold update_signal_store, update_sigc_store.
      split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
      split.
      { intro sig'. cbn. unfold Valuation.t_update.
        destruct (String.eqb sig sig'); [split; discriminate | apply C4]. }
      split.
      { intros sig' params typs Hs Hst. cbn in Hs, Hst. unfold Valuation.t_update in Hs, Hst.
        destruct (String.eqb sig sig').
        - inversion Hs; inversion Hst; subst. rewrite !length_map. reflexivity.
        - eapply C5; eauto. }
      split.
      { intros sig' typs classn meth Hsig Hin. cbn in Hsig, Hin.
        (* no binding exists yet *)
        rewrite Hb in Hin. destruct Hin. }
      split; [exact C7 | exact C8].
    + split; [split; reflexivity|]. split; [split; reflexivity|].
      split; apply opt_body_typ_none.
  - (* method: its body is typed from the parameters' context *)
    destruct Hcs as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8).
    exists (update_method_store cs f (map fst ps) (option_map fst rho) s), None, None.
    split; [apply I_MethodDecl; apply (C2 f); exact H|].
    split.
    + unfold update_method_store, update_methc_store.
      split; [exact C1|].
      split.
      { intro f'. cbn. unfold Valuation.t_update.
        destruct (String.eqb f f'); [split; discriminate | apply C2]. }
      split.
      { intros f' params ret body typs p Hm Hmt. cbn in Hm, Hmt.
        unfold Valuation.t_update in Hm, Hmt.
        destruct (String.eqb f f').
        - inversion Hm; inversion Hmt; subst. split; [rewrite !length_map|]; reflexivity.
        - eapply C3; eauto. }
      split; [exact C4|]. split; [exact C5|]. split; [exact C6|].
      split; [|exact C8].
      intros f' params ret body typs p Hm Hmt. cbn in Hm, Hmt.
      unfold Valuation.t_update in Hm, Hmt.
      destruct (String.eqb f f').
      * inversion Hm; inversion Hmt; subst.
        exists lc'. rewrite combine_fst_snd. split; assumption.
      * eapply C7; eauto.
    + split; [split; reflexivity|]. split; [split; reflexivity|].
      split; apply opt_body_typ_none.
  - (* ready *)
    exists cs, (Some s), None.
    split; [constructor|]. split; [exact Hcs|].
    split; [split; discriminate|]. split; [split; reflexivity|].
    split; [|apply opt_body_typ_none].
    intros b Hs. inversion Hs; subst. eauto.
  - (* process *)
    exists cs, None, (Some s).
    split; [constructor|]. split; [exact Hcs|].
    split; [split; reflexivity|]. split; [split; discriminate|].
    split; [apply opt_body_typ_none|].
    intros b Hs. inversion Hs; subst. eauto.
  - (* t1; t2: t1 then t2, and their ready / process are merged *)
    destruct (IHHt1 cs Hcs Hb ltac:(lia) ltac:(lia))
      as (cs1 & r1 & p1 & Hi1 & Hc1 & Hr1 & Hp1 & Hbr1 & Hbp1).
    assert (Hb1 : forall sig, signal_bindings cs1 sig = None).
    { rewrite (init_bindings _ _ _ _ _ Hi1). exact Hb. }
    destruct (IHHt2 cs1 Hc1 Hb1 ltac:(lia) ltac:(lia))
      as (cs2 & r2 & p2 & Hi2 & Hc2 & Hr2 & Hp2 & Hbr2 & Hbp2).
    destruct (merge_opt_ok r1 r2 _ _ Hr1 Hr2 Hr) as (r & Hmr & Hr').
    destruct (merge_opt_ok p1 p2 _ _ Hp1 Hp2 Hp) as (p & Hmp & Hp').
    exists cs2, r, p.
    split; [eapply I_Seq; eauto|]. split; [exact Hc2|].
    split; [exact Hr'|]. split; [exact Hp'|].
    split.
    + eapply merge_opt_typ; [exact Hbr1 | exact Hbr2 | exact Hmr].
    + eapply merge_opt_typ; [exact Hbp1 | exact Hbp2 | exact Hmp].
Qed.

(* skipn i W = gc :: gcs: gc is the i-th context, gcs the following ones *)
Lemma skipn_cons_nth : forall {A} (l : list A) i x xs,
  skipn i l = x :: xs ->
  nth_error l i = Some x /\ skipn (S i) l = xs.
Proof.
  induction l as [|a l IH]; intros i x xs H; destruct i; simpl in *; try discriminate.
  - inversion H; subst. split; reflexivity.
  - apply IH. exact H.
Qed.

(* Classes i, i+1, ... ; gcs are the contexts of W from index i *)
Lemma init_all_typ : forall W i ts gcs,
  classes_typ W i ts gcs ->
  skipn i W = gcs ->
  exists w readys processes,
    init_all ts w readys processes
    /\ Forall2 (class_store_typ W) w gcs
    /\ bodies_typ W i readys
    /\ bodies_typ W i processes.
Proof.
  intros W i ts gcs Hct. induction Hct; intros Hskip.
  - exists nil, nil, nil.
    split; [constructor|]. split; [constructor|]. split; exact I.
  - destruct (skipn_cons_nth _ _ _ _ Hskip) as [Hi Hs].
    (* class i, initialized from the empty state *)
    destruct (init_typ W i empty_global_c t gc empty_cs H (class_store_typ_at_empty W i)
                (fun _ => eq_refl) H1 H0)
      as (cs & r & p & Hinit & Hcs & _ & _ & Hr & Hp).
    (* the following classes *)
    destruct (IHHct Hs) as (w & readys & processes & Hia & Hw & Hbr & Hbp).
    exists (cs :: w), (r :: readys), (p :: processes).
    split; [constructor; assumption|].
    split; [constructor; [eapply class_store_typ_at_typ; eauto | exact Hw]|].
    split; split; assumption.
Qed.

(* The initial configuration of a well-typed program is well typed *)
Lemma initial_config_typ : forall W w readys n,
  world_store_typ w W ->
  bodies_typ W 0 readys ->
  config_typ W {| c_world := w; c_code := class_frames 0 readys; c_frames := n |}.
Proof.
  intros W w readys n Hw Hr.
  split; [exact Hw|]. split; [apply class_frames_top_code|].
  exists Valuation.empty. apply class_frames_typ. exact Hr.
Qed.


 (*Ultimate goal: a well_typed program always finihes initialization, 
 and any state reached is either finished or can take a step*)
Theorem GDS_type_soundness : forall ts n,
  prog_ok ts ->
  exists w readys processes,
    init_all ts w readys processes /\
    forall cfg',
      pmulti processes {| c_world := w; c_code := class_frames 0 readys; c_frames := n |} cfg' ->
      (c_code cfg' = pass /\ c_frames cfg' = 0)
      \/ exists cfg'', pstep processes cfg' cfg''.
Proof.
  intros ts n [W Hct].
  destruct (init_all_typ W 0 ts W Hct eq_refl)
    as (w & readys & processes & Hia & Hw & Hbr & Hbp).
  exists w, readys, processes. split; [exact Hia|].
  intros cfg' Hm.
  eapply Program_Safety; [exact Hbp | | exact Hm].
  apply initial_config_typ; [exact Hw | exact Hbr].
Qed.
