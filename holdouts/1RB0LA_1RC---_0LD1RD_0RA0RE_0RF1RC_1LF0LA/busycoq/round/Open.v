(* The walker's arrival at the remains with one blank left.  The old counter goes on by itself: it fills up, overflows and
   leaves its stairs and an E behind the walker, whose last token it had taken for its wall.  Then the walker is free again,
   climbs the stairs to blank tape, fills up there and returns to the restart. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD TailH HoldRound.
From BusyCoq Require Import Return Count Remains Join Marks.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Module Open.
Import Ours. Import Return.Ret Count.Count Remains.Rem Join.Join Marks.Marks.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(** ** The old counter goes on by itself *)
Definition wl (l : side) := l <* [0;0] <* [0;1;1;1].
Lemma op l r : l <* [1;0] {{C}}> [0] *> b7 *> [0;1;1;1] *> r -->* tok (wl l <* [1;1] <* [0]) 3 <* [0] {{E}}> r.
Proof. unfold wl. ru l r. Qed.

Lemma KS_SS n x : 1 <= n -> exists ks, KS n x = ks ++ [x + 3 * n + 9] /\ S3B ks *> [0]^^6 *> HoldRound.HoldRound.TX *> 0inf = SS (n - 1).
Proof.
  intros Hn. destruct n as [|n]; [lia|]. clear Hn. replace (S n - 1) with n by lia. revert x. induction n as [|n IH]; intros x.
  - exists (@nil nat). split; [cbn; f_equal; lia | reflexivity].
  - destruct (IH (2 * 4 ^ S (S n) - 3 * S (S n) - 8)) as (ks & E1 & E2). exists (ks ++ [2 * 4 ^ S (S n) - 2]).
    assert (Hp : 3 * S (S n) + 8 <= 2 * 4 ^ S (S n)) by (clear; induction n as [|n IH]; [cbn; lia | rewrite Nat.pow_succ_r'; lia]).
    split.
    + change (KS (S (S n)) x) with (KS (S n) (2 * 4 ^ S (S n) - 3 * S (S n) - 8) ++ [x + 3 * S (S n) + 9]). rewrite E1. do 3 f_equal. lia.
    + rewrite HoldRound.HoldRound.S3B_app. cbn [S3B app]. rewrite !Str_app_assoc, E2. reflexivity.
Qed.
Lemma chain n l x : 1 <= n -> C (l <* [1;1] <* [1]^^x) (D32 n) O -->*
  l <{{A}} [0;0;0] *> [0]^^(x + 3 * n + 12) *> [1;1;1;1;1;1] *> SS (n - 1).
Proof.
  intros Hn. unfold C. follow turn3. follow (rds _ (D32_t23 n)).
  assert (Z : forall k, [0]^^k *> 0inf = 0inf) by (intros k; rewrite lpow_all0 by solve_const0_eq; reflexivity).
  assert (E0 : [0;0] *> 0inf = 0inf) by exact (Z 2). rewrite <- E0. follow x0. change (tokside [2;2] ?X) with (tok (tok X 2) 2). follow up. rewrite tok1.
  replace (tok (tok (tokside (D32 n) (tok (l <* [1;1] <* [1]^^x <* [1;1;1] <* [0]) 3)) 3) 3 <* [1;0] {{C}}> 0inf)
    with (RecT (l <* [1;1] <* [1]^^(x + 3)) TLone (repeat D2 n) D1 ([0]^^(Z2 n) *> 0inf)).
  2:{ rewrite Z. unfold RecT. cbn [lstack]. rewrite lstack_tok, rev_involutive, Rl_tok. cbn [ta tb].
      assert (ED : toks (repeat D2 n) = D32 n) by (clear; induction n as [|n IH]; [reflexivity|]; cbn [repeat toks D32 ta tb]; rewrite IH; reflexivity).
      rewrite ED. change (base TLone ?X) with (tok (X <* [0]) 3).
      replace (l <* [1;1] <* [1]^^x <* [1;1;1]) with (l <* [1;1] <* [1]^^(x + 3)); [reflexivity|].
      change [1;1;1] with ([1]^^3). rewrite !side_app, <- !lpow_add. do 2 f_equal. f_equal. lia. }
  follow (s2_run tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1 exitT fire2
    fire3_m fire3_1 turnL detach n Hn l (x + 3) 0inf).
  destruct (KS_SS n (x + 3) Hn) as (ks & E1 & E2).
  assert (E : exists k ks', KS n (x + 3) = k :: ks') by (rewrite E1; destruct ks; eexists; eexists; reflexivity).
  destruct E as (k & ks' & E). rewrite E. unfold RecT. cbn [S2T rev lstack base Rl].
  change (S2T ks' l <* [1]^^(S (S k)) <* [0;1;1;0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0])
    with (S2T ks' l <* [1]^^(S (S k)) <* [1;1;0] <* [0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0]).
  rewrite <- (Z 9). change ([0]^^9 *> 0inf) with ([0;0;0;0;0;0;0;0;0] *> 0inf). follow exhaust_ours.
  change (S2T ks' l <* [1]^^(S (S k)) <* [1;1;0] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> HoldRound.HoldRound.TX *> 0inf)
    with (S2T (k :: ks') l <{{A}} [0;0;0] *> ([0]^^6 *> HoldRound.HoldRound.TX *> 0inf)).
  follow (sweep tm A era1 mark (k :: ks') l ([0]^^6 *> HoldRound.HoldRound.TX *> 0inf)).
  rewrite <- E, E1, HoldRound.HoldRound.S3B_app. cbn [S3B app]. rewrite !Str_app_assoc, E2.
  replace (x + 3 + 3 * n + 9) with (x + 3 * n + 12) by lia. finish.
Qed.
Lemma lead3 v s : (phi (3%nat :: v) s = phi v s - 3 + 4 * (-2) ^ Z.of_nat (S (length v)))%Z.
Proof.
  unfold phi. change (full (3 :: v) s) with ([3] ++ full v s). rewrite V_split. unfold full at 1. rewrite app_length. cbn [length]. rewrite Nat.add_1_r.
  change (V [3]) with 1%Z. unfold tsum. cbn [fold_right]. lia.
Qed.
Lemma phi_full n : (3 * phi (D32 n) O = 16 * 4 ^ Z.of_nat n - 16 - 15 * Z.of_nat n)%Z.
Proof.
  destruct n as [|n]; [reflexivity|]. rewrite D32_snoc. pose proof (phi_D32 n) as H. unfold phi in *.
  replace (V (full (D32 n ++ [3;2]) O)) with (V (full (D32 n ++ [4%nat;3%nat]) (S O)) - 3)%Z.
  2:{ unfold full. rewrite <- !app_assoc. cbn [app]. rewrite !V_app. cbn [fold_left]. lia. }
  rewrite tsum_app in *. change (tsum [3;2]) with 5. change (tsum [4;3]) with 7 in H. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
(* the lone counter that the remains are: up to its maximum, with the exact number of rounds *)
Lemma opened n v s : remains n v s -> forall l,
  l <* [1;0] {{C}}> [0] *> b7 *> Es (3 :: 2 :: v) *> T s *> 0inf -->*
  l <* [0;0] <* [1;1;1] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> [0]^^(2 * 4 ^ S n - 8) *> [1;1;1;1;1;1] *> SS (n - 1).
Proof.
  intros (Hn & Hl & Hs & (Hw & _ & HA) & HP) l.
  assert (Hq : wf (2 :: v)) by (inversion Hw; assumption).
  assert (HJq : rn sR (full (2 :: v) s) <> sX).
  { apply al_app in HA as [HA H4]. cbn [al] in H4. destruct H4 as [H4 _]. specialize (H4 eq_refl).
    assert (HS : al false ((3 :: 2 :: v) ++ [s + 2])) by (apply al_app; split; [exact HA | rewrite H4; cbn; auto]).
    cbn [app al negb] in HS. change (rn sR (full (2 :: v) s)) with (rn sA (v ++ [s + 2])). inversion Hq; subst.
    apply (al_rn _ sA false); [apply Forall_app; split; [assumption | wft] | tauto | auto]. }
  assert (HM : ~ mx (2 :: v) s).
  { intros [_ Hm]. destruct (mx_word _ Hq) as (M1 & M2 & _). destruct Hm as [Hm | Hm]; [discriminate (M1 Hm)|]. destruct (M2 Hm) as (k & [[E H1] | E]).
    - destruct k; [lia | discriminate].
    - injection E as E. rewrite E, len_D32 in Hl. lia. }
  destruct (sw_some (2 :: v) s Hq Hs HJq) as (q & s1 & H1).
  destruct (sw_run (2 :: v) [] s q s1 Hq Hs (conj (Forall_nil _) I) H1) as (Hq1 & Hs1 & HR1). cbn [rev tokside fold_left] in HR1.
  pose proof (sw_len _ _ _ _ _ H1) as Hlq. pose proof (sw_phi _ _ _ _ _ Hs H1) as HP1. cbn [rev app length] in Hlq, HP1.
  assert (HJq1 : rn sR (full q s1) <> sX).
  { destruct (sw_good (2 :: v) [] s Hq Hs (conj (Forall_nil _) I) HJq HM) as (q' & s1' & H1' & HJ1 & _). rewrite H1 in H1'. injection H1' as <- <-. exact HJ1. }
  assert (HM1 : ~ mx q s1).
  { intros [H01 Hm]. destruct (sw_back _ _ _ _ _ (Forall_nil _) Hq H1) as [[E _] | [E | E]].
    - subst q. cbn [rev app] in Hm. destruct (mx_word _ Hq) as (M1 & M2 & _). destruct Hm as [Hm | Hm]; [discriminate (M1 Hm)|]. destruct (M2 Hm) as (k & [[E H2] | E]).
      + destruct k; [lia | discriminate].
      + injection E as E. rewrite E, len_D32 in Hl. lia.
    - congruence.
    - destruct E, Hm; congruence. }
  destruct (fill_pre q s1 Hq1 Hs1 HJq1 HM1) as (m & r & [_ Hm] & Hmw & Hlm & HPm & HR2).
  assert (Em : m = D32 n).
  { destruct (mx_word m Hmw) as (M1 & M2 & _). destruct Hm as [Hm | Hm]; [rewrite (M1 Hm) in Hlm; cbn in Hlm; lia|].
    destruct (M2 Hm) as (k & [[-> _] | ->]); cbn [length] in Hlm; rewrite len_D32 in Hlm; [f_equal; lia | lia]. }
  subst m. pose proof (phi_full n) as HF. rewrite (lead3 (2%nat :: v)) in HP. cbn [length] in HP. rewrite Hl in HP.
  replace (S (S (2 * n - 1))) with (2 * n + 1) in HP by lia. rewrite Nat2Z.inj_add, Z.pow_add_r, pow2 in HP by lia. change ((-2) ^ Z.of_nat 1)%Z with (-2)%Z in HP.
  assert (H4 : Z.of_nat (4 ^ n) = (4 ^ Z.of_nat n)%Z) by (rewrite Nat2Z.inj_pow; reflexivity).
  assert (Er : 3 * r + 3 * n + 12 = 2 * 4 ^ S n - 2) by (rewrite Nat.pow_succ_r'; lia).
  assert (E8 : 8 <= 2 * 4 ^ S n) by (rewrite Nat.pow_succ_r'; pose proof (p4 n); lia).
  change (Es (3 :: 2 :: v)) with ([0;1;1;1] ++ Es (2 :: v)). rewrite Str_app_assoc. follow op. follow (HR1 (tok (wl l <* [1;1] <* [0]) 3)).
  specialize (HR2 (wl l <* [1;1])). unfold C in HR2 at 1. follow HR2. follow (chain n (wl l) (3 * r) Hn). rewrite Er.
  replace (2 * 4 ^ S n - 2) with (6 + (2 * 4 ^ S n - 8)) by lia. rewrite lpow_add, Str_app_assoc. finish.
Qed.

(** ** The freed walker climbs the stairs *)
Lemma mk_odd k : (3 * mk (2 * k + 1) = 2 * 4 ^ Z.of_nat k - 2)%Z.
Proof.
  induction k as [|k IH]; [reflexivity|]. replace (2 * S k + 1) with (S (S (2 * k + 1))) by lia. rewrite mk_SS, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
(* the room the walker has on the stairs *)
Definition slack a n (v : Z) : Z := (40 * 4 ^ Z.of_nat a + 30 * v - 220 - 64 * 4 ^ Z.of_nat n)%Z.
Theorem freed ws d0 n v s : remains n v s -> rn sR (toks (ws ++ [d0])) <> sX ->
  (0 <= slack (length ws) n (wv (ws ++ [d0])))%Z ->
  exists n' v' s' r, n' = length ws + n + 3 /\ remains n' v' s' /\
  (128 * 4 ^ Z.of_nat n * slack (length ws) n (wv (ws ++ [d0])) - 75 * Z.of_nat n' <= 45 * Z.of_nat r)%Z /\ forall F x, long F (x + 3 * r + 3 * n' + 8) ->
  RecT (HoldRound.HoldRound.L F x) TLone ws d0 ([0] *> [1;1;1;1;1;1] *> Rm v s) -->*
  Restart F (x + 3 * r + 3 * n' + 8) v' s'.
Proof.
  intros Hr HJ Hroom. set (W := ws ++ [d0]) in *. pose proof Hr as (Hn & _).
  assert (E : exists u t, toks W = u ++ [t] /\ (t = 2 \/ t = 3) /\ length u = 2 * length ws + 1).
  { exists (toks ws ++ [ta d0]), (tb d0). unfold W. rewrite toks_app, <- app_assoc, app_length, len_toks. split; [reflexivity|].
    split; [destruct d0; auto | cbn; lia]. }
  destruct E as (u & t & E & Ht & Hlu).
  assert (Hu : wf u). { pose proof (toks_wf W) as H. rewrite E in H. apply Forall_app in H. tauto. }
  assert (HJu : rn sR u <> sX). { intros H. rewrite E, rn_app, H, rn_X in HJ. congruence. }
  pose proof (V_toks W) as HV. rewrite E, V_one in HV.
  assert (H4 : Z.of_nat (4 ^ n) = (4 ^ Z.of_nat n)%Z) by (rewrite Nat2Z.inj_pow; reflexivity). pose proof (p4 n) as Hp4.
  pose proof (mk_odd (length ws + 1)) as HK. replace (2 * (length ws + 1) + 1) with (2 * length ws + 3) in HK by lia. rewrite Nat2Z.inj_add, Z.pow_add_r in HK by lia.
  change (4 ^ Z.of_nat 1)%Z with 4%Z in HK. unfold slack in *. fold W in Hroom |- *. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n) ltac:(lia) ltac:(lia)) as Hpn.
  destruct (settle _ u (5 + t) (le_n _) Hu ltac:(lia) HJu ltac:(lia)) as (p & a & k1 & Q1 & Q2 & Q3 & Q4 & Q5 & HR1).
  { replace (length u + 2) with (2 * length ws + 3) by lia. destruct Ht; subst t; lia. }
  assert (HG : good p a (2 * length ws + 3) (14 - 2 * wv W)).
  { unfold good. repeat split; try assumption; try lia; destruct Ht; subst t; lia. }
  destruct (gap (4 ^ S n - 4) _ _ _ _ HG) as (p1 & k2 & H1 & HR2). { rewrite Nat.pow_succ_r'. lia. }
  destruct (stair (n - 1) _ _ _ _ H1) as (p2 & v2 & k3 & H2 & HX & HR3).
  { replace (S (n - 1)) with n by lia. rewrite mk_SS, Nat.pow_succ_r'. lia. }
  replace (S (n - 1)) with n in HX by lia.
  destruct (stair_end _ _ _ H2) as (N & k4 & HN & HB & HR4).
  { replace (S (S (2 * length ws + 3)) + 2 * (n - 1) + 2) with (S (2 * (length ws + n + 2))) by lia. rewrite Nat.even_succ, Nat.odd_mul. reflexivity. }
  assert (EN : N = length ws + n + 3) by lia.
  destruct (back N ltac:(lia)) as (v' & s' & (Hv' & Hlv' & HP') & Hs' & HR5).
  exists N, v', s', (k1 + k2 + k3 + k4). split; [exact EN|]. split; [repeat split; try assumption; try lia; apply Hv'|]. split.
  { pose proof (mk_odd (N - 1)) as HK2. replace (2 * (N - 1) + 1) with (S (S (2 * length ws + 3)) + 2 * (n - 1) + 2) in HK2 by lia.
    assert (E4 : (4 ^ Z.of_nat N = 4 * 4 ^ Z.of_nat (N - 1))%Z) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia). rewrite E4 in HB.
    rewrite mk_SS, Nat.pow_succ_r' in HX. set (P := (4 ^ Z.of_nat n)%Z) in *. set (mw := mk (2 * length ws + 3)) in *. set (me := mk (S (S (2 * length ws + 3)) + 2 * (n - 1) + 2)) in *.
    replace (Z.of_nat (4 * 4 ^ n - 4)) with (4 * P - 4)%Z in HX by lia.
    assert (HY : (4 * P * (40 * 4 ^ Z.of_nat (length ws) + 30 * wv W - 220 - 64 * P) <= 15 * (me - v2))%Z).
    { etransitivity; [|exact HX]. replace (4 * P * _)%Z with (P * (4 * (40 * 4 ^ Z.of_nat (length ws) + 30 * wv W - 220 - 64 * P)))%Z by ring. apply Z.mul_le_mono_nonneg_l; lia. }
    lia. }
  intros F x Hk. set (l0 := HoldRound.HoldRound.L F x).
  assert (EW : RecT l0 TLone ws d0 ([0] *> b7 *> Es (3 :: 2 :: v) *> T s *> 0inf) =
    tok (tokside u (tok (l0 <* [0]) 3)) t <* [1;0] {{C}}> [0] *> b7 *> Es (3 :: 2 :: v) *> T s *> 0inf).
  { unfold RecT. rewrite lstack_tok. cbn [rev]. rewrite rev_involutive. fold W. rewrite E, tokside_app. reflexivity. }
  change ([1;1;1;1;1;1] *> Rm v s) with (b7 *> Es (3 :: 2 :: v) *> T s *> 0inf). rewrite EW. follow (opened n v s Hr). 
  assert (HO : forall X r, tok X t <* [0;0] <* [1;1;1] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> r -->* X {{A}}> [0;0;0;0] *> T (5 + t) *> r).
  { intros X r. destruct Ht; subst t; [apply open2 | apply open3]. }
  follow HO. follow (ers u Hu). specialize (HR1 l0). unfold CC in HR1. follow HR1.
  replace (2 * 4 ^ S n - 8) with (2 * (4 ^ S n - 4)) by lia. follow HR2. follow HR3. follow HR4.
  replace (l0 <* [1]^^(3 * k1) <* [1]^^(3 * k2) <* [1]^^(3 * k3) <* [1]^^(3 * k4)) with (HoldRound.HoldRound.L F (x + 3 * (k1 + k2 + k3 + k4))).
  2:{ unfold l0, HoldRound.HoldRound.L. rewrite !side_app, <- !lpow_add. do 2 f_equal. f_equal. lia. }
  follow HR5. finish.
Qed.
Print Assumptions freed.
End Open.
