Require Import GDS_Type_System.
Require Import GDS_Inductive.
From Stdlib Require Import List.
From Stdlib Require Import FunctionalExtensionality.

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
   Admitted.


Theorem Process_Preservation : forall processes W cfg cfg',
  config_typ W cfg ->
  pstep processes cfg cfg' ->
  config_typ W cfg'.
Proof.
  Admitted.


  (*If a well typed config steps to a config that cannot step further, then this new config is a "value" (pass with no more frames) and is also well typed*)
Theorem Program_Soundness : forall processes W cfg cfg' cfg'',
  config_typ W cfg -> 
  pmulti processes cfg cfg' ->
  (pstep processes cfg' cfg'' -> False) ->
  (c_code cfg' = pass /\ c_frames cfg' = 0)
  /\ config_typ W cfg'.
Proof.
  Admitted.
    

