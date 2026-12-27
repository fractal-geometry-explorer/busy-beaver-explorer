(* The return of a merged counter on blank tape (top digit 1 or 2, then digits 2, lowest digit 1): n passes, then the
   restart.  Local rules on tokens 0 1^t, whose erased form is 0^(t-2) 1^3, used by the files that follow
   (Count.v, Remains.v, Join.v, Marks.v, Open.v, Absorbed.v). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD TailH.
From BusyCoq Require HoldRound.
From Coq Require Import List Arith Lia.
Import ListNotations.
Module Ret.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Notation b7 := [1;1;1;1;1;1;1].
Ltac ru l r := unfold tokside; cbn [fold_left]; unfold tok; cbn [lpow app]; es' & l r.
Lemma er2 l r : tok l 2 {{A}}> [0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> [1;1;1] *> r. Proof. ru l r. Qed.
Lemma er3 l r : tok l 3 {{A}}> [0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> [0;1;1;1] *> r. Proof. ru l r. Qed.
Lemma er4 l r : tok l 4 {{A}}> [0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> [0;0;1;1;1] *> r. Proof. ru l r. Qed.
Lemma rd2 l r : l <* [0] {{E}}> [1;1;1] *> r -->* tok l 2 <* [0] {{E}}> r. Proof. ru l r. Qed.
Lemma rd3 l r : l <* [0] {{E}}> [0;1;1;1] *> r -->* tok l 3 <* [0] {{E}}> r. Proof. ru l r. Qed.
Lemma site l r : tok l 2 <* [0] {{E}}> [0;0;1;1;1] *> r -->* tok (tok (l <* [1]) 3) 2 <* [0] {{E}}> r. Proof. ru l r. Qed.
Lemma die l r : tok l 3 <* [0] {{E}}> [0;0;1;1;1] *> r -->* l {{A}}> [0;0;0;0] *> [1;1;1;1;1;1] *> r. Proof. ru l r. Qed.
Definition T s : list Sym := [0]^^s ++ b7.
Lemma end0 l r : l <* [0] {{E}}> T 0 *> [0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> T 1 *> r. Proof. unfold T. ru l r. Qed.
Lemma end1 l r : l <* [0] {{E}}> T 1 *> [0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> T 2 *> r. Proof. unfold T. ru l r. Qed.
Lemma end2 l r : tok l 2 <* [0] {{E}}> T 2 *> [0;0;0;0] *> r -->* tok (l <* [1]) 3 {{A}}> [0;0;0;0] *> T 1 *> r. Proof. unfold T. ru l r. Qed.
Lemma end3 l r : tok l 3 <* [0] {{E}}> T 2 *> r -->* l {{A}}> [0;0;0;0] *> [1;1;1] *> T 0 *> r. Proof. unfold T. ru l r. Qed.
Lemma turn l r : tokside [3;2] (l <* [0]) {{A}}> [0;0;0;0] *> r -->* tokside [3;2] (l <* [1;1;1] <* [0]) <* [0] {{E}}> r. Proof. ru l r. Qed.
Lemma init l r : tok (tok l 3) 3 <* [1;0] {{C}}> [0;0] *> r -->* l {{A}}> [0;0;0;0] *> T 1 *> r. Proof. unfold T. ru l r. Qed.

(** the tape right of the head: token t erased is 0^(t-2) 1^3 *)
Definition ee t : list Sym := [0]^^(t - 2) ++ [1;1;1].
Fixpoint Es (u : list nat) : list Sym := match u with [] => [] | t :: u => ee t ++ Es u end.
Definition wf := Forall (fun t => t = 2 \/ t = 3 \/ t = 4).
Lemma Es_app a b : Es (a ++ b) = Es a ++ Es b.
Proof. induction a as [|t a IH]; cbn [app Es]; [reflexivity | rewrite IH, app_assoc; reflexivity]. Qed.
Lemma tokside_app a b l : tokside (a ++ b) l = tokside b (tokside a l).
Proof. apply fold_left_app. Qed.
Lemma ers u : wf u -> forall l r, tokside u l {{A}}> [0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> Es u *> r.
Proof.
  induction u as [|t u IH] using rev_ind; intros Hu l r; [cbn; finish|].
  apply Forall_app in Hu as [Hu Ht]. inversion Ht as [|? ? H _]; subst. rewrite tokside_app, Es_app, Str_app_assoc.
  change (tokside [t] (tokside u l)) with (tok (tokside u l) t).
  destruct H as [-> | [-> | ->]]; [follow er2 | follow er3 | follow er4]; follow (IH Hu); cbn; finish.
Qed.
Definition t23 := Forall (fun t => t = 2 \/ t = 3).
Lemma rds u : t23 u -> forall l r, l <* [0] {{E}}> Es u *> r -->* tokside u l <* [0] {{E}}> r.
Proof.
  induction u as [|t u IH]; intros Hu l r; [cbn; finish|]. inversion Hu as [|? ? H Hu']; subst. cbn [Es]. rewrite Str_app_assoc.
  destruct H as [-> | ->]; [follow rd2 | follow rd3]; follow (IH Hu'); finish.
Qed.

(** One pass from the first double blank on. [st]: tokens written since then, nearest first. *)
Definition good (st : list nat) := wf st /\ match st with 2 :: x :: _ => x = 2 \/ x = 3 | 3 :: _ => True | _ => False end.
Lemma tk_cons t st l : tokside (rev (t :: st)) l = tok (tokside (rev st) l) t.
Proof. cbn [rev]. rewrite tokside_app. reflexivity. Qed.
Lemma tok1 l x : tok l x <* [1] = tok l (S x).
Proof. reflexivity. Qed.
Lemma wf_rev u : wf u -> wf (rev u).
Proof. apply Forall_rev. Qed.
Lemma T_blank s : T s *> 0inf = T s *> [0;0;0;0] *> 0inf.
Proof. change [0;0;0;0] with ([0]^^4). rewrite lpow_all0 by solve_const0_eq. reflexivity. Qed.
Lemma wf3 x st : x = 2 \/ x = 3 -> wf st -> wf (3 :: S x :: st) /\ wf (2 :: 3 :: S x :: st).
Proof. intros H Hw. assert (S x = 2 \/ S x = 3 \/ S x = 4) by lia. split; unfold wf in *; repeat (apply Forall_cons; [lia|]); exact Hw. Qed.
Lemma pass u : wf u -> forall s st, s <= 2 -> good st -> exists v s', wf v /\ s' <= 2 /\ forall l,
  tokside (rev st) l <* [0] {{E}}> Es u *> T s *> 0inf -->* l {{A}}> [0;0;0;0] *> Es v *> T s' *> 0inf.
Proof.
  induction u as [|t u IH]; intros Hu s st Hs [Hw Hg].
  - cbn [Es]. destruct s as [|[|[|s]]]; [| | |lia].
    + exists (rev st), (S O). split; [apply wf_rev, Hw|]. split; [lia|]. intros l. rewrite T_blank. follow end0. follow (ers _ (wf_rev _ Hw)). finish.
    + exists (rev st), 2. split; [apply wf_rev, Hw|]. split; [lia|]. intros l. rewrite T_blank. follow end1. follow (ers _ (wf_rev _ Hw)). finish.
    + destruct st as [|t st]; [contradiction|]. inversion Hw as [|? ? H Hw']; subst.
      destruct H as [-> | [-> | ->]]; [|  | contradiction].
      * destruct st as [|x st]; [contradiction|]. inversion Hw' as [|? ? _ Hw2]; subst. cbn in Hg.
        assert (HW : wf (rev (3 :: S x :: st))) by (apply wf_rev, (wf3 x st Hg Hw2)).
        exists (rev (3 :: S x :: st)), (S O). split; [exact HW|]. split; [lia|]. intros l. rewrite T_blank, tk_cons. follow end2.
        rewrite tk_cons, tok1, <- !tk_cons. follow (ers _ HW). finish.
      * assert (HW : wf (rev st ++ [2])) by (apply Forall_app; split; [apply wf_rev, Hw' | repeat constructor; auto]).
        exists (rev st ++ [2]), O. split; [exact HW|]. split; [lia|]. intros l. rewrite tk_cons. follow end3.
        follow (ers _ (wf_rev _ Hw')). rewrite Es_app, Str_app_assoc. finish.
  - inversion Hu as [|? ? Ht Hu']; subst. cbn [Es].
    destruct Ht as [-> | [-> | ->]].
    + destruct (IH Hu' s (2 :: st) Hs) as (v & s' & Hv & Hs' & H).
      { split; [constructor; auto|]. inversion Hw as [|? ? H _]; subst; [contradiction|]. cbn in Hg.
        destruct H as [-> | [-> | ->]]; [auto | auto | contradiction]. }
      exists v, s'. split; [exact Hv|]. split; [exact Hs'|]. intros l. rewrite Str_app_assoc. follow rd2. specialize (H l). rewrite tk_cons in H. follow H. finish.
    + destruct (IH Hu' s (3 :: st) Hs) as (v & s' & Hv & Hs' & H); [split; [constructor; auto | exact I]|].
      exists v, s'. split; [exact Hv|]. split; [exact Hs'|]. intros l. rewrite Str_app_assoc. follow rd3. specialize (H l). rewrite tk_cons in H. follow H. finish.
    + destruct st as [|t st]; [contradiction|]. inversion Hw as [|? ? H Hw']; subst.
      destruct H as [-> | [-> | ->]]; [|  | contradiction].
      * destruct st as [|x st]; [contradiction|]. inversion Hw' as [|? ? _ Hw2]; subst. cbn in Hg.
        destruct (IH Hu' s (2 :: 3 :: S x :: st) Hs) as (v & s' & Hv & Hs' & H); [split; [exact (proj2 (wf3 x st Hg Hw2)) | auto]|].
        exists v, s'. split; [exact Hv|]. split; [exact Hs'|]. intros l. rewrite tk_cons, Str_app_assoc. follow site.
        specialize (H l). rewrite !tk_cons in H. rewrite tk_cons, tok1. follow H. finish.
      * assert (HW : wf (rev st ++ [2;2] ++ u)) by (repeat (apply Forall_app; split); [apply wf_rev, Hw' | repeat constructor; auto | exact Hu']).
        exists (rev st ++ [2;2] ++ u), s. split; [exact HW|]. split; [exact Hs|]. intros l. rewrite tk_cons, Str_app_assoc. follow die.
        follow (ers _ (wf_rev _ Hw')). rewrite Es_app, Str_app_assoc. finish.
Qed.

(** ** Rounds: the double blank moves one digit to the left in each *)
Definition Q0 l u s : Q * tape := tokside [3;2] (l <* [0]) {{A}}> [0;0;0;0] *> Es u *> T s *> 0inf.
Ltac wft := unfold wf; repeat (apply Forall_cons; [lia|]); apply Forall_nil.
Fixpoint D32 n : list nat := match n with O => [] | S n => 3 :: 2 :: D32 n end.
Lemma D32_t23 n : t23 (D32 n). Proof. unfold t23. induction n; cbn [D32]; repeat (apply Forall_cons; [lia|]); auto. Qed.
Lemma t23_wf u : t23 u -> wf u. Proof. apply Forall_impl. lia. Qed.
Lemma D32_snoc n : D32 (S n) = D32 n ++ [3;2]. Proof. induction n as [|n IH]; [reflexivity|]. cbn [D32 app] in *. rewrite <- IH. reflexivity. Qed.
Lemma T_first l u s : tokside [3;2] (l <* [0]) {{A}}> [0;0;0;0] *> Es u *> T s *> 0inf -->* tokside [3;2] (l <* [1;1;1] <* [0]) <* [0] {{E}}> Es u *> T s *> 0inf.
Proof. follow turn. finish. Qed.
(* tokens [3;2] ++ D32 n, then a double blank: read, carry, and erase what is behind *)
Lemma site32 l r : tok (tok l 3) 2 <* [0] {{E}}> [0;0;1;1;1] *> r -->* tokside [4;3;2] l <* [0] {{E}}> r.
Proof. follow site. finish. Qed.
Lemma head4 u s : wf u -> s <= 2 -> exists v s', wf v /\ s' <= 2 /\ forall l,
  tok (tok l 3) 2 <* [0] {{E}}> Es (4 :: u) *> T s *> 0inf -->* tok l 4 {{A}}> [0;0;0;0] *> Es v *> T s' *> 0inf.
Proof.
  intros Hu Hs. destruct (pass u Hu s [2;3] Hs) as (v & s' & Hv & Hs' & H).
  { split; [unfold wf; repeat (apply Forall_cons; [lia|]); apply Forall_nil | auto]. }
  exists v, s'. split; [exact Hv|]. split; [exact Hs'|]. intros l. cbn [Es]. rewrite Str_app_assoc. follow site32. exact (H (tok l 4)).
Qed.
Lemma rounds n : forall u s, wf u -> s <= 2 -> exists v s', wf v /\ s' <= 2 /\ forall l,
  Q0 l (D32 n ++ 4 :: u) s -->* tok (l <* [1]^^(3 * S n) <* [0]) 4 {{A}}> [0;0;0;0] *> Es v *> T s' *> 0inf.
Proof.
  induction n as [|n IH]; intros u s Hu Hs; destruct (head4 u s Hu Hs) as (v & s1 & Hv & Hs1 & H).
  - exists v, s1. split; [exact Hv|]. split; [exact Hs1|]. intros l. unfold Q0. follow T_first. exact (H _).
  - destruct (IH v s1 Hv Hs1) as (v' & s' & Hv' & Hs' & H'). exists v', s'. split; [exact Hv'|]. split; [exact Hs'|]. intros l.
    unfold Q0. follow T_first. rewrite Es_app, Str_app_assoc. follow (rds _ (D32_t23 (S n))).
    rewrite <- tokside_app. change ([3;2] ++ D32 (S n)) with (D32 (S (S n))). rewrite D32_snoc, tokside_app. follow H.
    change (tok (tokside (D32 (S n)) ?Y) 4) with (tokside [4] (tokside (D32 (S n)) Y)). rewrite <- tokside_app.
    change (D32 (S n) ++ [4]) with ([3;2] ++ (D32 n ++ [4])). rewrite tokside_app.
    follow (ers (D32 n ++ [4]) ltac:(apply Forall_app; split; [apply t23_wf, D32_t23 | wft])).
    rewrite <- (Str_app_assoc (Es (D32 n ++ [4])) (Es v)), <- Es_app, <- app_assoc. specialize (H' (l <* [1;1;1])). unfold Q0 in H'. follow H'.
    replace (l <* [1;1;1] <* [1]^^(3 * S n)) with (l <* [1]^^(3 * S (S n))); [finish|].
    change [1;1;1] with ([1]^^3). rewrite side_app, <- lpow_add. do 2 f_equal. lia.
Qed.
Lemma maximum n : exists v s, wf v /\ s <= 2 /\ forall l,
  RecT l (TDig D2) (repeat D2 n) D1 0inf -->* tok (l <* [1]^^(3 * n + 6) <* [0]) 4 {{A}}> [0;0;0;0] *> Es v *> T s *> 0inf.
Proof.
  assert (HB : forall l, lstack (rev (repeat D2 n)) (base (TDig D2) l) = tokside (D32 (S n)) (l <* [0])).
  { intros l. rewrite lstack_tok, rev_involutive. change (base (TDig D2) l) with (tokside [3;2] (l <* [0])). rewrite <- tokside_app. f_equal.
    cbn [app D32]. do 2 f_equal. clear. induction n as [|n IH]; [reflexivity|]. cbn [repeat toks D32 ta tb]. rewrite IH. reflexivity. }
  assert (H1 : forall l, RecT l (TDig D2) (repeat D2 n) D1 0inf -->* Q0 l (D32 n) (S O)).
  { intros l. assert (E0 : [0;0] *> 0inf = 0inf) by (change [0;0] with ([0]^^2); rewrite lpow_all0 by solve_const0_eq; reflexivity).
    rewrite <- E0 at 1. unfold RecT. cbn [lstack]. rewrite HB.
    change (?X <* Rl D1) with (tok (tok X 3) 3). follow init. cbn [D32]. change (3 :: 2 :: D32 n) with ([3;2] ++ D32 n). rewrite tokside_app.
    follow (ers _ (t23_wf _ (D32_t23 n))). finish. }
  assert (H2 : forall l, Q0 l (D32 n) (S O) -->* Q0 (l <* [1;1;1]) (D32 n) 2).
  { intros l. unfold Q0. follow T_first. follow (rds _ (D32_t23 n)). rewrite T_blank. follow end1. follow (ers _ (t23_wf _ (D32_t23 n))). finish. }
  assert (H3 : forall l, Q0 l (D32 n) 2 -->* tokside (D32 n ++ [4;3]) (l <* [1;1;1] <* [0]) {{A}}> [0;0;0;0] *> T 1 *> 0inf).
  { intros l. unfold Q0. follow T_first. follow (rds _ (D32_t23 n)). rewrite <- tokside_app. change ([3;2] ++ D32 n) with (D32 (S n)).
    rewrite D32_snoc, !tokside_app, T_blank. cbn [tokside fold_left]. follow end2. finish. }
  destruct n as [|n].
  - exists [3], (S O). split; [wft|]. split; [lia|]. intros l. follow H1. follow H2. follow H3.
    cbn [D32 app tokside fold_left]. follow er3. finish.
  - destruct (rounds n [3] (S O)) as (v & s & Hv & Hs & H); [wft | lia|]. exists v, s. split; [exact Hv|]. split; [exact Hs|].
    intros l. follow H1. follow H2. follow H3. change (D32 (S n) ++ [4;3]) with ([3;2] ++ (D32 n ++ [4;3])). rewrite tokside_app.
    follow (ers (D32 n ++ [4;3]) ltac:(apply Forall_app; split; [apply t23_wf, D32_t23 | wft])).
    specialize (H (l <* [1;1;1] <* [1;1;1])). unfold Q0 in H. follow H.
    replace (l <* [1;1;1] <* [1;1;1] <* [1]^^(3 * S n)) with (l <* [1]^^(3 * S n + 6)); [finish|].
    change [1;1;1] with ([1]^^3). rewrite !side_app, <- !lpow_add. do 2 f_equal. lia.
Qed.

(** ** Through the wall and the trail to the restart *)
Lemma wall l r : l <* [1] <* [0] {{A}}> [0;0;0;0] *> [0;0;1;1;1] *> r -->* l <* [1] <{{A}} [0;0;0] *> b7 *> r.
Proof. es' & l r. Qed.
Lemma era k : forall l r, l <* [1]^^k <{{A}} r -->* l <{{A}} [0]^^k *> r.
Proof.
  induction k as [|k IH]; intros l r; [finish|]. replace (l <* [1]^^(S k)) with (l <* [1]^^k <* [1]) by reflexivity.
  follow era1. follow IH. replace ([0]^^k *> [0] *> r) with ([0]^^(S k) *> r); [finish|].
  replace (S k) with (k + 1) by lia. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
Theorem returns n : exists v s, wf v /\ s <= 2 /\ forall ks kl x, 24 <= kl ->
  RecT (HoldRound.HoldRound.L (ks ++ [kl]) x) (TDig D2) (repeat D2 n) D1 0inf -->*
  HoldRound.HoldRound.RS ([0]^^(kl - 24) *> [1;1;1;1;1;1] *> S3B ks *> [0]^^(x + 3 * n + 8) *> b7 *> Es v *> T s *> 0inf).
Proof.
  destruct (maximum n) as (v & s & Hv & Hs & H). exists v, s. split; [exact Hv|]. split; [exact Hs|]. intros ks kl x Hk. follow H.
  set (R := Es v *> T s *> 0inf). follow er4. unfold HoldRound.HoldRound.L.
  assert (E : exists w, w = x + 3 * n + 8 /\ S2T (ks ++ [kl]) PB <* [1;1] <* [1]^^x <* [1]^^(3 * n + 6) = S2T (ks ++ [kl]) PB <* [1]^^w).
  { eexists. split; [reflexivity|]. change [1;1] with ([1]^^2). rewrite !side_app, <- !lpow_add. do 2 f_equal. lia. }
  destruct E as (w & Hw & ->). replace w with (S (w - 1)) by lia.
  change (S2T (ks ++ [kl]) PB <* [1]^^(S (w - 1))) with (S2T (ks ++ [kl]) PB <* [1]^^(w - 1) <* [1]). follow wall.
  change (S2T (ks ++ [kl]) PB <* [1]^^(w - 1) <* [1]) with (S2T (ks ++ [kl]) PB <* [1]^^(S (w - 1))). replace (S (w - 1)) with w by lia.
  follow era. replace ([0]^^w *> [0;0;0] *> b7 *> R) with ([0;0;0] *> [0]^^w *> b7 *> R).
  2:{ change [0;0;0] with ([0]^^3). rewrite <- !Str_app_assoc, <- !lpow_add, Nat.add_comm. reflexivity. }
  follow (sweep tm A era1 mark (ks ++ [kl]) PB ([0]^^w *> b7 *> R)).
  rewrite HoldRound.HoldRound.S3B_app. cbn [S3B app]. rewrite !Str_app_assoc.
  replace ([0]^^kl) with ([0]^^24 ++ [0]^^(kl - 24)) by (rewrite <- lpow_add; f_equal; lia).
  rewrite Str_app_assoc, Hw. apply HoldRound.HoldRound.ritual.
Qed.
End Ret.
Print Assumptions Ret.returns.
