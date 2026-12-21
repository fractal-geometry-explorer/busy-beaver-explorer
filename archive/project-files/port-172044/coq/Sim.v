(** Part 1: a run-length simulator for any machine, and its soundness. *)
From Coq Require Import Lists.List PArith NArith Lia Bool.
Import ListNotations.
From BusyCoq Require Import Individual62.
Set Default Goal Selector "!".

(** ** Tapes as lists of items *)

Inductive item := Bit (s : Sym) | Run (w : list Sym) (n : positive).

(** Stacks are nearest cell first. *)
Fixpoint den (l : list item) (t : side) : side :=
  match l with
  | [] => t
  | Bit s :: l' => s >> den l' t
  | Run w n :: l' => w ^^ (Pos.to_nat n) *> den l' t
  end.

Lemma den_app : forall l l' t, den (l ++ l') t = den l (den l' t).
Proof. induction l as [|[s|w n] l IH]; intros; simpl; rewrite ?IH; reflexivity. Qed.

Lemma den_bits : forall w l t, den (List.map Bit w ++ l) t = w *> den l t.
Proof. induction w; intros; simpl; rewrite ?IHw; reflexivity. Qed.

(** The configuration with the head on the first cell of [f], moving away from [b]. *)
Definition semR (f b : list item) (q : Q) : Q * tape :=
  (den b 0inf) {{q}}> (den f 0inf).

(** Popping the cell under the head (blank if the stack is empty). *)
Definition popc (f : list item) : option (Sym * list item) :=
  match f with
  | [] => Some (S0, [])
  | Bit s :: f' => Some (s, f')
  | Run _ _ :: _ => None
  end.

Lemma popc_den : forall f s f', popc f = Some (s, f') -> den f 0inf = s >> den f' 0inf.
Proof.
  intros [|[s0|w n] f] s f' H; simpl in H; inversion H; subst; simpl; try reflexivity.
  apply const_unfold.
Qed.

(** ** Crossing a word *)

Definition sym_eqb (a b : Sym) : bool :=
  match a, b with S0, S0 | S1, S1 => true | _, _ => false end.
Lemma sym_eqb_eq : forall a b, sym_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Definition st_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Lemma st_eqb_eq : forall a b, st_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Section Generic.
Variable T : TM.

(** The head works on the word [r] (cells already passed in [l], nearest first) until it leaves it on the far
    side; [None] if it leaves on the near side, halts, or the fuel runs out. *)
Fixpoint segRun (fuel : nat) (l r : list Sym) (q : Q) : option (list Sym * Q) :=
  match fuel with
  | O => None
  | S fuel' =>
    match r with
    | [] => Some (l, q)
    | s :: r' =>
      match T (q, s) with
      | None => None
      | Some (s', R, q') => segRun fuel' (s' :: l) r' q'
      | Some (s', L, q') =>
        match l with
        | [] => None
        | y :: l' => segRun fuel' l' (y :: s' :: r') q'
        end
      end
    end
  end.

Lemma segRun_sound : forall fuel l r q l' q', segRun fuel l r q = Some (l', q') ->
  forall L R, (l *> L) {{q}}> (r *> R) -[ T ]->* (l' *> L) {{q'}}> R.
Proof.
  induction fuel as [|fuel IH]; intros l r q l' q' H L R; simpl in H; [discriminate|].
  destruct r as [|s r'].
  - inversion H; subst. apply evstep_refl.
  - revert H. destruct (T (q, s)) as [[[s' []] q1]|] eqn:E; intro H; try discriminate.
    + destruct l as [|y l0]; [discriminate|].
      eapply evstep_step.
      * simpl. eapply step_left. exact E.
      * apply (IH _ _ _ _ _ H L R).
    + eapply evstep_step.
      * simpl. eapply step_right. exact E.
      * apply (IH _ _ _ _ _ H L R).
Qed.

Definition cross (q : Q) (w : list Sym) : option (list Sym) :=
  match segRun 200 [] w q with
  | Some (w', q') => if st_eqb q' q then Some w' else None
  | None => None
  end.

Lemma cross_sound1 : forall q w w', cross q w = Some w' ->
  forall L R, L {{q}}> (w *> R) -[ T ]->* (w' *> L) {{q}}> R.
Proof.
  unfold cross. intros q w w' H L R.
  destruct (segRun 200 [] w q) as [[res q']|] eqn:E; try discriminate.
  destruct (st_eqb q' q) eqn:Eq; try discriminate.
  apply st_eqb_eq in Eq. inversion H; subst.
  exact (segRun_sound _ _ _ _ _ _ E L R).
Qed.

Lemma cross_sound : forall q w w', cross q w = Some w' ->
  forall n L R, L {{q}}> (w ^^ n *> R) -[ T ]->* (w' ^^ n *> L) {{q}}> R.
Proof.
  intros q w w' H n. induction n as [|n IH]; intros L R.
  - apply evstep_refl.
  - simpl lpow. rewrite Str_app_assoc.
    eapply evstep_trans.
    + apply (cross_sound1 _ _ _ H L).
    + eapply evstep_trans.
      * apply IH.
      * simpl lpow. rewrite Str_app_assoc. rewrite lpow_shift'. apply evstep_refl.
Qed.

(** ** One round of the generic simulator, head moving right in the frame of [T] *)

Inductive res :=
  | Halt                                              (* the halting transition *)
  | Same (f b : list item) (q : Q)                    (* same direction *)
  | Turn (f b : list item) (q : Q).                   (* the head turned: front and back exchanged *)

Definition unpack (w : list Sym) (n : positive) (f : list item) : list item :=
  List.map Bit w ++ (match n with xH => f | _ => Run w (Pos.pred n) :: f end).

Lemma den_unpack : forall w n f t, den (unpack w n f) t = den (Run w n :: f) t.
Proof.
  intros w n f t. unfold unpack. rewrite den_bits.
  destruct n as [p|p|].
  - change (den (Run w (Pos.pred p~1) :: f) t) with (w ^^ Pos.to_nat (Pos.pred p~1) *> den f t).
    change (den (Run w p~1 :: f) t) with (w ^^ Pos.to_nat p~1 *> den f t).
    replace (Pos.to_nat p~1) with (S (Pos.to_nat (Pos.pred p~1))) by lia.
    simpl lpow. rewrite Str_app_assoc. reflexivity.
  - change (den (Run w (Pos.pred p~0) :: f) t) with (w ^^ Pos.to_nat (Pos.pred p~0) *> den f t).
    change (den (Run w p~0 :: f) t) with (w ^^ Pos.to_nat p~0 *> den f t).
    replace (Pos.to_nat p~0) with (S (Pos.to_nat (Pos.pred p~0))) by lia.
    simpl lpow. rewrite Str_app_assoc. reflexivity.
  - simpl. rewrite app_nil_r. reflexivity.
Qed.

Definition act (o : option (Sym * dir * Q)) (f' b : list item) : res :=
  match o with
  | None => Halt
  | Some (s', R, q') => Same f' (Bit s' :: b) q'
  | Some (s', L, q') => Turn b (Bit s' :: f') q'
  end.

Fixpoint weqb (u v : list Sym) : bool :=
  match u, v with
  | [], [] => true
  | a :: u', b :: v' => sym_eqb a b && weqb u' v'
  | _, _ => false
  end.

Lemma weqb_eq : forall u v, weqb u v = true -> u = v.
Proof.
  induction u as [|a u IH]; intros [|b v] H; simpl in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H. destruct H as [H1 H2]. apply sym_eqb_eq in H1. apply IH in H2. subst. reflexivity.
Qed.

(** Put a run on a stack, merging it with a run of the same word. *)
Definition pushRun (w : list Sym) (n : positive) (s : list item) : list item :=
  match s with
  | Run w' m :: s' => if weqb w w' then Run w (n + m) :: s' else Run w n :: s
  | _ => Run w n :: s
  end.

Lemma den_pushRun : forall w n s t, den (pushRun w n s) t = w ^^ (Pos.to_nat n) *> den s t.
Proof.
  intros w n s t. unfold pushRun.
  destruct s as [|[x|w' m] s']; try reflexivity.
  destruct (weqb w w') eqn:E; [|reflexivity].
  apply weqb_eq in E. subst w'. simpl. rewrite Pos2Nat.inj_add, lpow_add, Str_app_assoc. reflexivity.
Qed.

Lemma lpow_double : forall (w : list Sym) h (t : side), (w ++ w) ^^ h *> t = w ^^ (2 * h) *> t.
Proof.
  induction h as [|h IH]; intros t; [reflexivity|].
  replace (2 * S h) with (S (S (2 * h))) by lia.
  simpl lpow. rewrite !Str_app_assoc, IH. reflexivity.
Qed.

(** Two copies at once: [n = 2h] or [n = 2h + 1] copies, [h >= 1]. *)
Definition dbl (w : list Sym) (n : positive) (f b : list item) (q : Q) : option res :=
  match n with
  | xH => None
  | xO h | xI h =>
    match cross q (w ++ w) with
    | None => None
    | Some v =>
      let f' := match n with xI _ => Run w 1 :: f | _ => f end in
      let k := length w in
      let b' := if weqb (firstn k v) (skipn k v) then pushRun (firstn k v) (2 * h) b else pushRun v h b in
      Some (Same f' b' q)
    end
  end.

Definition gstep (f b : list item) (q : Q) : res :=
  match f with
  | Run w n :: f' =>
    match cross q w with
    | Some w' => Same f' (pushRun w' n b) q
    | None =>
      match dbl w n f' b q with
      | Some r => r
      | None => Same (unpack w n f') b q
      end
    end
  | _ =>
    match popc f with
    | None => Same f b q
    | Some (s, f') => act (T (q, s)) f' b
    end
  end.

Lemma dbl_same : forall w n f b q f2 b2 q2, dbl w n f b q = Some (Same f2 b2 q2) ->
  semR (Run w n :: f) b q -[ T ]->* semR f2 b2 q2.
Proof.
  intros w n f b q f2 b2 q2 H. unfold dbl in H.
  assert (G : forall h, (n = xO h \/ n = xI h) -> forall v, cross q (w ++ w) = Some v ->
     semR (Run w n :: f) b q -[ T ]->*
     semR (match n with xI _ => Run w 1 :: f | _ => f end) (pushRun v h b) q).
  { intros h Hn v Hc. unfold semR. rewrite den_pushRun. simpl den.
    assert (E : forall t, w ^^ Pos.to_nat n *> t = (w ++ w) ^^ Pos.to_nat h *>
               (match n with xI _ => w ^^ Pos.to_nat 1 *> t | _ => t end)).
    { intros t. rewrite lpow_double. destruct Hn as [-> | ->].
      - rewrite Pos2Nat.inj_xO. reflexivity.
      - rewrite Pos2Nat.inj_xI. change (Pos.to_nat 1) with (S O).
        replace (S (2 * Pos.to_nat h)) with (2 * Pos.to_nat h + S O)%nat by lia.
        rewrite lpow_add, Str_app_assoc. reflexivity. }
    rewrite E. destruct Hn as [-> | ->]; simpl den; apply (cross_sound _ _ _ Hc). }
  destruct n as [h|h|]; [| |discriminate];
  (destruct (cross q (w ++ w)) as [v|] eqn:Hc; [|discriminate]);
  inversion H; subst; clear H;
  (destruct (weqb (firstn (length w) v) (skipn (length w) v)) eqn:Ew;
   [ apply weqb_eq in Ew;
     eapply evstep_trans; [apply (G h ltac:(auto) v eq_refl)|];
     unfold semR; rewrite !den_pushRun;
     rewrite <- (firstn_skipn (length w) v) at 1; rewrite Ew, Pos2Nat.inj_xO, <- lpow_double;
     apply evstep_refl
   | apply (G h ltac:(auto) v eq_refl)]).
Qed.

Lemma act_same : forall q s f' b g b' q', act (T (q, s)) f' b = Same g b' q' ->
  semR (Bit s :: f') b q -[ T ]->* semR g b' q'.
Proof.
  intros q s f' b g b' q' H. unfold act in H.
  destruct (T (q, s)) as [[[s' []] q1]|] eqn:E; inversion H; subst.
  unfold semR. simpl. eapply evstep_step; [eapply step_right; exact E|]. simpl. apply evstep_refl.
Qed.

Lemma act_turn : forall q s f' b g b' q', act (T (q, s)) f' b = Turn g b' q' ->
  semR (Bit s :: f') b q -[ T ]->* flip_conf (semR g b' q').
Proof.
  intros q s f' b g b' q' H. unfold act in H.
  destruct (T (q, s)) as [[[s' []] q1]|] eqn:E; inversion H; subst.
  unfold semR. simpl. eapply evstep_step; [eapply step_left; exact E|]. simpl. apply evstep_refl.
Qed.

Lemma act_halt : forall q s f' b, act (T (q, s)) f' b = Halt -> halted T (semR (Bit s :: f') b q).
Proof.
  intros q s f' b H. unfold act in H.
  destruct (T (q, s)) as [[[s' []] q1]|] eqn:E; inversion H; subst.
  unfold semR, halted. simpl. exact E.
Qed.

Lemma semR_pop : forall f s f' b q, popc f = Some (s, f') -> semR f b q = semR (Bit s :: f') b q.
Proof. intros. unfold semR. simpl. rewrite (popc_den _ _ _ H). reflexivity. Qed.

Lemma gstep_same : forall f b q f' b' q', gstep f b q = Same f' b' q' ->
  semR f b q -[ T ]->* semR f' b' q'.
Proof.
  intros f b q f' b' q' H. unfold gstep in H.
  destruct f as [|[s|w n] f0].
  - rewrite (semR_pop [] S0 []) by reflexivity. apply (act_same _ _ _ _ _ _ _ H).
  - apply (act_same _ _ _ _ _ _ _ H).
  - destruct (cross q w) as [w'|] eqn:Ec.
    + inversion H; subst. unfold semR. rewrite den_pushRun. simpl. apply (cross_sound _ _ _ Ec).
    + destruct (dbl w n f0 b q) as [r|] eqn:Ed.
      * subst r. apply (dbl_same _ _ _ _ _ _ _ _ Ed).
      * inversion H; subst. unfold semR. rewrite den_unpack. apply evstep_refl.
Qed.

Lemma gstep_turn : forall f b q f' b' q', gstep f b q = Turn f' b' q' ->
  semR f b q -[ T ]->* flip_conf (semR f' b' q').
Proof.
  intros f b q f' b' q' H. unfold gstep in H.
  destruct f as [|[s|w n] f0].
  - rewrite (semR_pop [] S0 []) by reflexivity. apply (act_turn _ _ _ _ _ _ _ H).
  - apply (act_turn _ _ _ _ _ _ _ H).
  - destruct (cross q w) as [w'|]; [inversion H|].
    destruct (dbl w n f0 b q) as [r|] eqn:Ed; [|inversion H].
    subst r. unfold dbl in Ed. destruct n; try discriminate;
    destruct (cross q (w ++ w)); inversion Ed.
Qed.

Lemma gstep_halt : forall f b q, gstep f b q = Halt -> halted T (semR f b q).
Proof.
  intros f b q H. unfold gstep in H.
  destruct f as [|[s|w n] f0].
  - rewrite (semR_pop [] S0 []) by reflexivity. apply (act_halt _ _ _ _ H).
  - apply (act_halt _ _ _ _ H).
  - destruct (cross q w); [inversion H|].
    destruct (dbl w n f0 b q) as [r|] eqn:Ed; [|inversion H].
    subst r. unfold dbl in Ed. destruct n; try discriminate;
    destruct (cross q (w ++ w)); inversion Ed.
Qed.

End Generic.

(** ** Flipping twice *)

Lemma flip_flip_apply : forall tm qs, flip (flip tm) qs = tm qs.
Proof.
  intros tm [q s]. unfold flip. destruct (tm (q, s)) as [[[s' []] q']|]; reflexivity.
Qed.

Lemma ff_step : forall tm c c', c -[ flip (flip tm) ]-> c' -> c -[ tm ]-> c'.
Proof.
  intros tm c c' H. inversion H; subst; rewrite flip_flip_apply in *.
  - apply step_left. assumption.
  - apply step_right. assumption.
Qed.

Lemma ff_evstep : forall tm c c', c -[ flip (flip tm) ]->* c' -> c -[ tm ]->* c'.
Proof.
  intros tm c c' H. induction H.
  - apply evstep_refl.
  - eapply evstep_step; [apply ff_step; eassumption | assumption].
Qed.

Lemma ff_halted : forall tm c, halted (flip (flip tm)) c -> halted tm c.
Proof.
  intros tm [q [[l s] r]]. unfold halted. rewrite flip_flip_apply. auto.
Qed.

(** ** Both directions *)

Section Machine.
Variable tm : TM.

Definition tmd (d : bool) : TM := if d then tm else flip tm.

(** [d = true]: head moving right, [f] on the right.  [d = false]: head moving left, [f] on the left. *)
Definition sem (d : bool) (f b : list item) (q : Q) : Q * tape :=
  if d then semR f b q else flip_conf (semR f b q).

Lemma to_tm : forall d c c', c -[ tmd d ]->* c' ->
  (if d then c else flip_conf c) -[ tm ]->* (if d then c' else flip_conf c').
Proof.
  intros [] c c' H; cbn beta iota in *; unfold tmd in H.
  - exact H.
  - apply ff_evstep. apply flip_evstep. exact H.
Qed.

Lemma gstep_sound_same : forall d f b q f' b' q', gstep (tmd d) f b q = Same f' b' q' ->
  sem d f b q -[ tm ]->* sem d f' b' q'.
Proof.
  intros d f b q f' b' q' H. unfold sem.
  apply to_tm. apply (gstep_same _ _ _ _ _ _ _ H).
Qed.

Lemma gstep_sound_turn : forall d f b q f' b' q', gstep (tmd d) f b q = Turn f' b' q' ->
  sem d f b q -[ tm ]->* sem (negb d) f' b' q'.
Proof.
  intros d f b q f' b' q' H. unfold sem.
  pose proof (to_tm d _ _ (gstep_turn _ _ _ _ _ _ _ H)) as G.
  destruct d; cbn beta iota in *.
  - exact G.
  - rewrite flip_conf_involutive in G. exact G.
Qed.

Lemma gstep_sound_halt : forall d f b q, gstep (tmd d) f b q = Halt -> halts tm (sem d f b q).
Proof.
  intros d f b q H. apply halted_halts.
  pose proof (gstep_halt _ _ _ _ H) as G. unfold sem.
  destruct d; cbn beta iota in *; unfold tmd in G.
  - exact G.
  - apply ff_halted. apply flip_halted. exact G.
Qed.

End Machine.
