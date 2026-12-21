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

(** Counted runs: [c ->> n / c'] is busycoq's [multistep], exactly [n] steps. *)

Lemma ms_trans : forall tm n m k c c' c'', c -[ tm ]->> n / c' -> c' -[ tm ]->> m / c'' -> k = (n + m)%nat ->
  c -[ tm ]->> k / c''.
Proof. intros. subst. eapply multistep_trans; eassumption. Qed.

Lemma ms_eq : forall tm n m c c', c -[ tm ]->> n / c' -> n = m -> c -[ tm ]->> m / c'.
Proof. intros. subst. assumption. Qed.

Lemma ms_conf : forall tm n c c1 c2, c -[ tm ]->> n / c1 -> c1 = c2 -> c -[ tm ]->> n / c2.
Proof. intros. subst. assumption. Qed.

Lemma ms_refl : forall tm c, c -[ tm ]->> 0 / c.
Proof. intros. constructor. Qed.

Lemma ms_refl' : forall tm c c' n, c = c' -> n = O -> c -[ tm ]->> n / c'.
Proof. intros. subst. constructor. Qed.

Section Generic.
Variable T : TM.

(** The head works on the word [r] (cells already passed in [l], nearest first) until it leaves it on the far
    side, and counts its steps; [None] if it leaves on the near side, halts, or the fuel runs out. *)
Fixpoint segRun (fuel : nat) (l r : list Sym) (q : Q) : option (list Sym * Q * N) :=
  match fuel with
  | O => None
  | S fuel' =>
    match r with
    | [] => Some (l, q, 0%N)
    | s :: r' =>
      match T (q, s) with
      | None => None
      | Some (s', R, q') =>
        match segRun fuel' (s' :: l) r' q' with Some (a, b, k) => Some (a, b, N.succ k) | None => None end
      | Some (s', L, q') =>
        match l with
        | [] => None
        | y :: l' =>
          match segRun fuel' l' (y :: s' :: r') q' with Some (a, b, k) => Some (a, b, N.succ k) | None => None end
        end
      end
    end
  end.

Lemma segRun_sound : forall fuel l r q l' q' k, segRun fuel l r q = Some (l', q', k) ->
  forall L R, (l *> L) {{q}}> (r *> R) -[ T ]->> N.to_nat k / (l' *> L) {{q'}}> R.
Proof.
  induction fuel as [|fuel IH]; intros l r q l' q' k H L R; simpl in H; [discriminate|].
  destruct r as [|s r'].
  - inversion H; subst. constructor.
  - revert H. destruct (T (q, s)) as [[[s' []] q1]|] eqn:E; intro H; try discriminate.
    + destruct l as [|y l0]; [discriminate|].
      destruct (segRun fuel l0 (y :: s' :: r') q1) as [[[a b] k0]|] eqn:E2; inversion H; subst.
      rewrite N2Nat.inj_succ. econstructor.
      * simpl. eapply step_left. exact E.
      * apply (IH _ _ _ _ _ _ E2 L R).
    + destruct (segRun fuel (s' :: l) r' q1) as [[[a b] k0]|] eqn:E2; inversion H; subst.
      rewrite N2Nat.inj_succ. econstructor.
      * simpl. eapply step_right. exact E.
      * apply (IH _ _ _ _ _ _ E2 L R).
Qed.

Definition cross (q : Q) (w : list Sym) : option (list Sym * N) :=
  match segRun 200 [] w q with
  | Some (w', q', k) => if st_eqb q' q then Some (w', k) else None
  | None => None
  end.

Lemma cross_sound1 : forall q w w' k, cross q w = Some (w', k) ->
  forall L R, L {{q}}> (w *> R) -[ T ]->> N.to_nat k / (w' *> L) {{q}}> R.
Proof.
  unfold cross. intros q w w' k H L R.
  destruct (segRun 200 [] w q) as [[[res q'] k0]|] eqn:E; try discriminate.
  destruct (st_eqb q' q) eqn:Eq; try discriminate.
  apply st_eqb_eq in Eq. inversion H; subst.
  exact (segRun_sound _ _ _ _ _ _ _ E L R).
Qed.

Lemma cross_sound : forall q w w' k, cross q w = Some (w', k) ->
  forall n L R, L {{q}}> (w ^^ n *> R) -[ T ]->> (n * N.to_nat k) / (w' ^^ n *> L) {{q}}> R.
Proof.
  intros q w w' k H n. induction n as [|n IH]; intros L R.
  - constructor.
  - replace (w' ^^ S n *> L) with (w' ^^ n *> w' *> L)
      by (simpl lpow; rewrite Str_app_assoc, lpow_shift'; reflexivity).
    simpl lpow. rewrite Str_app_assoc.
    eapply ms_trans.
    + apply (cross_sound1 _ _ _ _ H L).
    + apply IH.
    + lia.
Qed.

(** ** One round of the generic simulator, head moving right in the frame of [T], with its step count *)

Inductive res :=
  | Halt                                              (* the halting transition *)
  | Same (f b : list item) (q : Q) (k : N)            (* same direction, after k steps *)
  | Turn (f b : list item) (q : Q).                   (* one step, and the head turned: front and back exchanged *)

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
  | Some (s', R, q') => Same f' (Bit s' :: b) q' 1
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
    | Some (v, k) =>
      let f' := match n with xI _ => Run w 1 :: f | _ => f end in
      let m := length w in
      let b' := if weqb (firstn m v) (skipn m v) then pushRun (firstn m v) (2 * h) b else pushRun v h b in
      Some (Same f' b' q (Npos h * k))
    end
  end.

Definition gstep (f b : list item) (q : Q) : res :=
  match f with
  | Run w n :: f' =>
    match cross q w with
    | Some (w', k) => Same f' (pushRun w' n b) q (Npos n * k)
    | None =>
      match dbl w n f' b q with
      | Some r => r
      | None => Same (unpack w n f') b q 0
      end
    end
  | _ =>
    match popc f with
    | None => Same f b q 0
    | Some (s, f') => act (T (q, s)) f' b
    end
  end.

Lemma dbl_same : forall w n f b q f2 b2 q2 k2, dbl w n f b q = Some (Same f2 b2 q2 k2) ->
  semR (Run w n :: f) b q -[ T ]->> N.to_nat k2 / semR f2 b2 q2.
Proof.
  intros w n f b q f2 b2 q2 k2 H. unfold dbl in H.
  assert (G : forall h, (n = xO h \/ n = xI h) -> forall v k, cross q (w ++ w) = Some (v, k) ->
     semR (Run w n :: f) b q -[ T ]->> N.to_nat (Npos h * k) /
     semR (match n with xI _ => Run w 1 :: f | _ => f end) (pushRun v h b) q).
  { intros h Hn v k Hc. unfold semR. rewrite den_pushRun. simpl den.
    assert (E : forall t, w ^^ Pos.to_nat n *> t = (w ++ w) ^^ Pos.to_nat h *>
               (match n with xI _ => w ^^ Pos.to_nat 1 *> t | _ => t end)).
    { intros t. rewrite lpow_double. destruct Hn as [-> | ->].
      - rewrite Pos2Nat.inj_xO. reflexivity.
      - rewrite Pos2Nat.inj_xI. change (Pos.to_nat 1) with (S O).
        replace (S (2 * Pos.to_nat h)) with (2 * Pos.to_nat h + S O)%nat by lia.
        rewrite lpow_add, Str_app_assoc. reflexivity. }
    rewrite E. rewrite N2Nat.inj_mul. change (N.to_nat (Npos h)) with (Pos.to_nat h).
    destruct Hn as [-> | ->]; simpl den; apply (cross_sound _ _ _ _ Hc). }
  destruct n as [h|h|]; [| |discriminate];
  (destruct (cross q (w ++ w)) as [[v k]|] eqn:Hc; [|discriminate]);
  inversion H; subst; clear H;
  (destruct (weqb (firstn (length w) v) (skipn (length w) v)) eqn:Ew;
   [ apply weqb_eq in Ew;
     eapply ms_conf; [apply (G h ltac:(auto) v k eq_refl)
       | unfold semR; rewrite !den_pushRun;
         rewrite <- (firstn_skipn (length w) v) at 1; rewrite Ew, Pos2Nat.inj_xO, <- lpow_double;
         reflexivity]
   | apply (G h ltac:(auto) v k eq_refl)]).
Qed.

Lemma act_same : forall q s f' b g b' q' k, act (T (q, s)) f' b = Same g b' q' k ->
  semR (Bit s :: f') b q -[ T ]->> N.to_nat k / semR g b' q'.
Proof.
  intros q s f' b g b' q' k H. unfold act in H.
  destruct (T (q, s)) as [[[s' []] q1]|] eqn:E; inversion H; subst.
  unfold semR. simpl. econstructor; [eapply step_right; exact E|]. simpl. constructor.
Qed.

Lemma act_turn : forall q s f' b g b' q', act (T (q, s)) f' b = Turn g b' q' ->
  semR (Bit s :: f') b q -[ T ]->> 1 / flip_conf (semR g b' q').
Proof.
  intros q s f' b g b' q' H. unfold act in H.
  destruct (T (q, s)) as [[[s' []] q1]|] eqn:E; inversion H; subst.
  unfold semR. simpl. econstructor; [eapply step_left; exact E|]. simpl. constructor.
Qed.

Lemma act_halt : forall q s f' b, act (T (q, s)) f' b = Halt -> halted T (semR (Bit s :: f') b q).
Proof.
  intros q s f' b H. unfold act in H.
  destruct (T (q, s)) as [[[s' []] q1]|] eqn:E; inversion H; subst.
  unfold semR, halted. simpl. exact E.
Qed.

Lemma semR_pop : forall f s f' b q, popc f = Some (s, f') -> semR f b q = semR (Bit s :: f') b q.
Proof. intros. unfold semR. simpl. rewrite (popc_den _ _ _ H). reflexivity. Qed.

Lemma gstep_same : forall f b q f' b' q' k, gstep f b q = Same f' b' q' k ->
  semR f b q -[ T ]->> N.to_nat k / semR f' b' q'.
Proof.
  intros f b q f' b' q' k H. unfold gstep in H.
  destruct f as [|[s|w n] f0].
  - rewrite (semR_pop [] S0 []) by reflexivity. apply (act_same _ _ _ _ _ _ _ _ H).
  - apply (act_same _ _ _ _ _ _ _ _ H).
  - destruct (cross q w) as [[w' k0]|] eqn:Ec.
    + injection H as H1 H2 H3 H4.
      assert (Ek : N.to_nat k = (Pos.to_nat n * N.to_nat k0)%nat) by (subst; destruct k0; simpl; lia).
      rewrite Ek. subst.
      unfold semR. rewrite den_pushRun. simpl. apply (cross_sound _ _ _ _ Ec).
    + destruct (dbl w n f0 b q) as [r|] eqn:Ed.
      * subst r. apply (dbl_same _ _ _ _ _ _ _ _ _ Ed).
      * inversion H; subst. unfold semR. rewrite den_unpack. constructor.
Qed.

Lemma gstep_turn : forall f b q f' b' q', gstep f b q = Turn f' b' q' ->
  semR f b q -[ T ]->> 1 / flip_conf (semR f' b' q').
Proof.
  intros f b q f' b' q' H. unfold gstep in H.
  destruct f as [|[s|w n] f0].
  - rewrite (semR_pop [] S0 []) by reflexivity. apply (act_turn _ _ _ _ _ _ _ H).
  - apply (act_turn _ _ _ _ _ _ _ H).
  - destruct (cross q w) as [[w' k0]|]; [inversion H|].
    destruct (dbl w n f0 b q) as [r|] eqn:Ed; [|inversion H].
    subst r. unfold dbl in Ed. destruct n; try discriminate;
    destruct (cross q (w ++ w)) as [[? ?]|]; inversion Ed.
Qed.

Lemma gstep_halt : forall f b q, gstep f b q = Halt -> halted T (semR f b q).
Proof.
  intros f b q H. unfold gstep in H.
  destruct f as [|[s|w n] f0].
  - rewrite (semR_pop [] S0 []) by reflexivity. apply (act_halt _ _ _ _ H).
  - apply (act_halt _ _ _ _ H).
  - destruct (cross q w) as [[? ?]|]; [inversion H|].
    destruct (dbl w n f0 b q) as [r|] eqn:Ed; [|inversion H].
    subst r. unfold dbl in Ed. destruct n; try discriminate;
    destruct (cross q (w ++ w)) as [[? ?]|]; inversion Ed.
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

Lemma ff_multistep : forall tm n c c', c -[ flip (flip tm) ]->> n / c' -> c -[ tm ]->> n / c'.
Proof.
  intros tm n c c' H. induction H.
  - constructor.
  - econstructor; [apply ff_step; eassumption | assumption].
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

Lemma to_tm : forall d n c c', c -[ tmd d ]->> n / c' ->
  (if d then c else flip_conf c) -[ tm ]->> n / (if d then c' else flip_conf c').
Proof.
  intros [] n c c' H; cbn beta iota in *; unfold tmd in H.
  - exact H.
  - apply ff_multistep. apply flip_multistep. exact H.
Qed.

Lemma gstep_sound_same : forall d f b q f' b' q' k, gstep (tmd d) f b q = Same f' b' q' k ->
  sem d f b q -[ tm ]->> N.to_nat k / sem d f' b' q'.
Proof.
  intros d f b q f' b' q' k H. unfold sem.
  apply to_tm. apply (gstep_same _ _ _ _ _ _ _ _ H).
Qed.

Lemma gstep_sound_turn : forall d f b q f' b' q', gstep (tmd d) f b q = Turn f' b' q' ->
  sem d f b q -[ tm ]->> 1 / sem (negb d) f' b' q'.
Proof.
  intros d f b q f' b' q' H. unfold sem.
  pose proof (to_tm d _ _ _ (gstep_turn _ _ _ _ _ _ _ H)) as G.
  destruct d; cbn beta iota in *.
  - exact G.
  - rewrite flip_conf_involutive in G. exact G.
Qed.

Lemma gstep_sound_halt : forall d f b q, gstep (tmd d) f b q = Halt -> halted tm (sem d f b q).
Proof.
  intros d f b q H.
  pose proof (gstep_halt _ _ _ _ H) as G. unfold sem.
  destruct d; cbn beta iota in *; unfold tmd in G.
  - exact G.
  - apply ff_halted. apply flip_halted. exact G.
Qed.

End Machine.
