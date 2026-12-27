(* From the maximum on blank tape (top digit 2) back to the restart, with the exact shape of the remains:
   1^7, then Es (3 :: 2 :: w), then T s, where a carry 4 stands only at every second place. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD TailH.
From BusyCoq Require HoldRound.
From BusyCoq Require Import Return Count.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Module Rem.
Import Ours. Import Return.Ret Count.Count.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(* a carry only where the flag is true; the flag alternates *)
Fixpoint al (b : bool) (l : list nat) : Prop := match l with [] => True | t :: l => (t = 4 -> b = true) /\ al (negb b) l end.
Definition fl (b : bool) (l : list nat) := if Nat.even (length l) then b else negb b.
Lemma al_app b x y : al b (x ++ y) <-> al b x /\ al (fl b x) y.
Proof.
  revert b. induction x as [|t x IH]; intros b; [cbn; tauto|]. cbn [app al]. rewrite IH.
  replace (fl (negb b) x) with (fl b (t :: x)); [tauto|]. unfold fl. cbn [length]. rewrite Nat.even_succ, <- Nat.negb_even.
  destruct (Nat.even (length x)), b; reflexivity.
Qed.
Lemma fl_snoc b x t : fl b (x ++ [t]) = negb (fl b x).
Proof. unfold fl. rewrite app_length. cbn [length]. rewrite Nat.add_1_r, Nat.even_succ, <- Nat.negb_even. destruct (Nat.even (length x)), b; reflexivity. Qed.

Lemma sw_al b u : forall st s v s', al b (rev st ++ u ++ [4]) -> sw st u s = Some (v, s') -> al b (v ++ [4]).
Proof.
  induction u as [|t u IH]; intros st s v s' HA H; cbn [sw app] in *.
  - destruct s as [|[|s]]; [injection H as <- _; exact HA .. |].
    destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; injection H as <- _; cbn [rev] in *;
      rewrite <- ?app_assoc in *; cbn [app] in *; rewrite ?al_app in *; cbn [al] in *; rewrite ?Bool.negb_involutive in *; intuition (try congruence; auto).
  - assert (D : (t = 2 \/ t <> 2) /\ (sw (t :: st) u s = Some (v, s') \/ (t = 4 /\ exists x st', st = 2 :: x :: st' /\ sw (2 :: 3 :: S x :: st') u s = Some (v, s')) \/
      t = 4 /\ exists st', st = 3 :: st' /\ v = rev st' ++ [2;2] ++ u)).
    { split; [lia|]. destruct t as [|[|[|[|[|t]]]]]; auto. destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; right; [left | right]; (split; [reflexivity|]).
      - exists x, st. auto.
      - exists st. injection H as <- _. auto. }
    destruct D as [_ [H' | [(-> & x & st' & -> & H') | (-> & st' & -> & ->)]]].
    + apply (IH _ _ _ _) in H'; [exact H'|]. cbn [rev]. rewrite <- app_assoc. exact HA.
    + apply (IH _ _ _ _) in H'; [exact H'|]. cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *.
      rewrite al_app in *. cbn [al] in *. rewrite ?Bool.negb_involutive in *. intuition (try congruence; auto).
    + cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *. rewrite al_app in *. cbn [al] in *. rewrite ?Bool.negb_involutive in *. intuition (try congruence; auto).
Qed.
Lemma al_rn l : forall q b, wf l -> al b l -> q = sA /\ b = false \/ q = sB /\ b = true \/ q = sF -> rn q l <> sX.
Proof.
  induction l as [|t l IH]; intros q b Hw HA Hq.
  - cbn. destruct Hq as [[-> _] | [[-> _] | ->]]; discriminate.
  - inversion Hw as [|? ? Ht Hw']; subst. cbn [al] in HA. destruct HA as [H4 HA]. change (rn q (t :: l)) with (rn (nx q t) l).
    apply (IH _ (negb b) Hw' HA). destruct Hq as [[-> ->] | [[-> ->] | ->]]; destruct Ht as [-> | [-> | ->]]; cbn; first [solve [auto 6] | solve [intuition congruence] | idtac].
Qed.
(* a pass is defined on every list that is good for the leading token *)
Lemma sw_some u s : wf u -> s <= 2 -> rn sR (full u s) <> sX -> exists v s', sw [] u s = Some (v, s').
Proof.
  intros Hu Hs HJ. assert (D : mx u s \/ ~ mx u s).
  { unfold mx. destruct (Nat.eq_dec s (S O)) as [E | E]; [|right; tauto]. destruct (rn sR u); auto; right; intros [_ [H | H]]; discriminate. }
  destruct D as [HM | HM].
  - assert (HJ0 : rn sR (full u O) <> sX) by (unfold full, mx in *; rewrite rn_app; destruct HM as [_ [-> | ->]]; cbn; discriminate).
    destruct (sw_good u [] O Hu ltac:(lia) (conj (Forall_nil _) I) HJ0 ltac:(intros [H _]; discriminate)) as (v & s' & H & _).
    destruct HM as [-> _]. clear - H. revert H. generalize (@nil nat) as st.
    induction u as [|t u IH]; intros st H; cbn [sw] in *; [eauto|].
    destruct t as [|[|[|[|[|t]]]]]; eauto. destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]; eauto | eauto].
  - destruct (sw_good u [] s Hu Hs (conj (Forall_nil _) I) HJ HM) as (v & s' & H & _). eauto.
Qed.

(** ** The rounds after the maximum *)
Definition okr u := wf u /\ (exists u', u = 3 :: u') /\ al false (u ++ [4]).
Lemma ok_J u s : okr u -> s <= 2 -> rn sR (full u s) <> sX.
Proof.
  intros (Hw & (u' & ->) & HA) Hs. unfold full. apply al_app in HA as [HA H4]. cbn [al] in H4. destruct H4 as [H4 _]. specialize (H4 eq_refl).
  assert (HS : al false ((3 :: u') ++ [s + 2])) by (apply al_app; split; [exact HA | rewrite H4; cbn; auto]).
  cbn [app al negb] in HS. change (rn sR ((3 :: u') ++ [s + 2])) with (rn sB (u' ++ [s + 2])). inversion Hw; subst.
  apply (al_rn _ sB true); [apply Forall_app; split; [assumption | wft] | tauto | auto].
Qed.
Lemma headr u s : okr u -> s <= 2 -> exists v s', (okr (3 :: 2 :: v) /\ length v = length u /\ phi (4 :: 3 :: 2 :: v) s' = (phi (3%nat :: 2%nat :: 4%nat :: u) s + 3)%Z) /\ s' <= 2 /\ forall l,
  tok (tok l 3) 2 <* [0] {{E}}> Es (4 :: u) *> T s *> 0inf -->* tok l 4 {{A}}> [0;0;0;0] *> Es (3 :: 2 :: v) *> T s' *> 0inf.
Proof.
  intros Hu Hs. destruct (sw_some u s (proj1 Hu) Hs (ok_J u s Hu Hs)) as (v & s' & H).
  destruct (sw_run u [] s v s' (proj1 Hu) Hs (conj (Forall_nil _) I) H) as (Hv & Hs' & HR).
  exists v, s'. split; [split; [split; [|split; [eexists; reflexivity|]] | split; [apply (sw_len _ _ _ _ _ H)|]]|]; [apply Forall_cons; [lia|]; apply Forall_cons; [lia | exact Hv] | | |].
  - pose proof (sw_al false u [] s v s' (proj2 (proj2 Hu)) H) as HA. cbn [app al negb]. split; [discriminate|]. split; [discriminate | exact HA].
  - pose proof (sw_phi u [] s v s' Hs H) as HP. cbn [rev app] in HP. pose proof (sw_len _ _ _ _ _ H) as HL. cbn [length Nat.add] in HL.
    pose proof (phi_pre [4;3;2] v s' u s HL) as P1. change (4 :: 3 :: 2 :: v) with ([4;3;2] ++ v). change (3 :: 2 :: 4 :: u) with ([3;2;4] ++ u).
    assert (P2 : phi ([4;3;2] ++ u) s = phi ([3;2;4] ++ u) s) by (unfold phi, full; rewrite <- !app_assoc, (V_split [4;3;2]), (V_split [3;2;4]), !tsum_app; cbn; lia).
    lia.
  - split; [exact Hs'|]. intros l. cbn [Es]. rewrite !Str_app_assoc. follow site32. follow (HR (tokside [4;3;2] l)).
    change (tokside [4;3;2] l) with (tokside [3;2] (tok l 4)). follow (ers [3;2] ltac:(wft)). cbn [Es]. rewrite !Str_app_assoc. finish.
Qed.
Lemma rounds2 n : forall u s, okr u -> s <= 2 -> exists v s', (okr (3 :: 2 :: v) /\ length v = 2 * n + length u /\ phi (4 :: 3 :: 2 :: v) s' = (phi (D32 (S n) ++ 4%nat :: u) s + 3 * Z.of_nat (S n))%Z) /\ s' <= 2 /\ forall l,
  Q0 l (D32 n ++ 4 :: u) s -->* tok (l <* [1]^^(3 * S n) <* [0]) 4 {{A}}> [0;0;0;0] *> Es (3 :: 2 :: v) *> T s' *> 0inf.
Proof.
  induction n as [|n IH]; intros u s Hu Hs; destruct (headr u s Hu Hs) as (v & s1 & (Hv & Hlv & HP) & Hs1 & H).
  - exists v, s1. split; [split; [exact Hv | split; [lia | exact HP]]|]. split; [exact Hs1|]. intros l. unfold Q0. follow T_first. exact (H _).
  - destruct (IH _ s1 Hv Hs1) as (v' & s' & (Hv' & Hlv' & HP') & Hs' & H'). exists v', s'.
    split; [split; [exact Hv' | split; [cbn [length] in *; lia|]]|].
    { rewrite HP', (D32_snoc (S n)), <- app_assoc. cbn [app].
      pose proof (phi_pre (D32 (S n)) (4 :: 3 :: 2 :: v) s1 (3 :: 2 :: 4 :: u) s ltac:(cbn [length]; lia)). lia. } split; [exact Hs'|]. intros l.
    unfold Q0. follow T_first. rewrite Es_app, Str_app_assoc. follow (rds _ (D32_t23 (S n))).
    rewrite <- tokside_app. change ([3;2] ++ D32 (S n)) with (D32 (S (S n))). rewrite D32_snoc, tokside_app. follow H.
    change (tok (tokside (D32 (S n)) ?Y) 4) with (tokside [4] (tokside (D32 (S n)) Y)). rewrite <- tokside_app.
    change (D32 (S n) ++ [4]) with ([3;2] ++ (D32 n ++ [4])). rewrite tokside_app.
    follow (ers (D32 n ++ [4]) ltac:(apply Forall_app; split; [apply t23_wf, D32_t23 | wft])).
    rewrite <- (Str_app_assoc (Es (D32 n ++ [4])) (Es (3 :: 2 :: v))), <- Es_app, <- app_assoc. specialize (H' (l <* [1;1;1])). unfold Q0 in H'. follow H'.
    replace (l <* [1;1;1] <* [1]^^(3 * S n)) with (l <* [1]^^(3 * S (S n))); [finish|].
    change [1;1;1] with ([1]^^3). rewrite side_app, <- lpow_add. do 2 f_equal. lia.
Qed.
Lemma len_D32r n : length (D32 n) = 2 * n. Proof. induction n; cbn [D32 length]; lia. Qed.
Lemma pow2 n : ((-2) ^ Z.of_nat (2 * n) = 4 ^ Z.of_nat n)%Z.
Proof. rewrite Nat2Z.inj_mul, Z.pow_mul_r by lia. reflexivity. Qed.
Lemma phi_D32 n : (3 * phi (D32 n ++ [4;3]%nat) (S O) = 64 * 4 ^ Z.of_nat n - 4 - 15 * Z.of_nat n)%Z.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. unfold phi, full in *. cbn [D32].
  change ((3 :: 2 :: D32 n) ++ [4;3]) with ([3;2] ++ (D32 n ++ [4;3])). rewrite <- app_assoc, V_split, tsum_app. 
  replace (length ((D32 n ++ [4;3]) ++ [S O + 2])) with (2 * n + 3) by (rewrite !app_length, len_D32r; cbn; lia).
  rewrite Nat2Z.inj_add, Z.pow_add_r, pow2 by lia. rewrite Nat2Z.inj_add in *. change (V [3;2]) with (-2)%Z.
  change ((-2) ^ Z.of_nat 3)%Z with (-8)%Z. change (Z.of_nat (tsum [3;2] + tsum (D32 n ++ [4;3]))) with (Z.of_nat (5 + tsum (D32 n ++ [4;3]))). lia.
Qed.
Lemma maximum2 n : 1 <= n -> exists v s, (okr (3 :: 2 :: v) /\ length v = 2 * n - 1 /\ (3 * phi (3%nat :: 2%nat :: v) s = 8 - 6 * Z.of_nat n - 32 * 4 ^ Z.of_nat n)%Z) /\ s <= 2 /\ forall l,
  C l (2 :: D32 n) (S O) -->* tok (l <* [1]^^(3 * n + 6) <* [0]) 4 {{A}}> [0;0;0;0] *> Es (3 :: 2 :: v) *> T s *> 0inf.
Proof.
  intros Hn.
  assert (H2 : forall l, C l (2 :: D32 n) (S O) -->* Q0 (l <* [1;1;1]) (D32 n) 2).
  { intros l. unfold C, Q0. follow turn3. cbn [Es]. rewrite Str_app_assoc. follow rd2. follow (rds _ (D32_t23 n)). rewrite T_blank. follow end1.
    follow (ers _ (t23_wf _ (D32_t23 n))). finish. }
  assert (H3 : forall l, Q0 l (D32 n) 2 -->* tokside (D32 n ++ [4;3]) (l <* [1;1;1] <* [0]) {{A}}> [0;0;0;0] *> T 1 *> 0inf).
  { intros l. unfold Q0. follow T_first. follow (rds _ (D32_t23 n)). rewrite <- tokside_app. change ([3;2] ++ D32 n) with (D32 (S n)).
    rewrite D32_snoc, !tokside_app, T_blank. cbn [tokside fold_left]. follow end2. finish. }
  destruct n as [|n]; [lia|].
  destruct (rounds2 n [3] (S O)) as (v & s & (Hv & Hlv & HP) & Hs & H); [split; [wft|]; split; [eexists; reflexivity | cbn; auto; split; [discriminate | auto]] | lia|].
  exists v, s. split; [split; [exact Hv | split; [cbn [length] in *; lia|]]|].
  { cbn [length] in Hlv. pose proof (phi_D32 (S n)) as E0. change (D32 (S n) ++ [4;3]) with (D32 (S n) ++ 4 :: [3]) in E0. rewrite <- (Z.sub_add (3 * Z.of_nat (S n)) (phi (D32 (S n) ++ 4 :: [3]) (S O))), <- Z.add_sub_swap, <- HP in E0.
    unfold phi in E0 |- *. change (full (4 :: 3 :: 2 :: v) s) with ([4] ++ full (3 :: 2 :: v) s) in E0. rewrite V_split in E0. change (V [4]) with 2%Z in E0.
    replace (length (full (3 :: 2 :: v) s)) with (2 * S (S n)) in E0 by (unfold full; rewrite app_length; cbn [length]; lia). rewrite pow2, (Nat2Z.inj_succ (S n)), Z.pow_succ_r in E0 by lia.
    change (tsum (4 :: 3 :: 2 :: v)) with (4 + tsum (3 :: 2 :: v)) in E0. lia. } split; [exact Hs|].
  intros l. follow H2. follow H3. change (D32 (S n) ++ [4;3]) with ([3;2] ++ (D32 n ++ [4;3])). rewrite tokside_app.
  follow (ers (D32 n ++ [4;3]) ltac:(apply Forall_app; split; [apply t23_wf, D32_t23 | wft])).
  specialize (H (l <* [1;1;1] <* [1;1;1])). unfold Q0 in H. follow H.
  replace (l <* [1;1;1] <* [1;1;1] <* [1]^^(3 * S n)) with (l <* [1]^^(3 * S n + 6)); [finish|].
  change [1;1;1] with ([1]^^3). rewrite !side_app, <- !lpow_add. do 2 f_equal. lia.
Qed.
(* through the wall and the trail to the restart: the blocks F become gaps, and a gap g stands before the new remains *)
Definition Rm v s : side := [1] *> Es (3 :: 2 :: v) *> T s *> 0inf.
Definition Restart (F : list nat) (g : nat) v s : Q * tape :=
  HoldRound.HoldRound.RS (HoldRound.HoldRound.enc (NearEnd.cut (NearEnd.gaps (map Z.of_nat (rev F) ++ [Z.of_nat g]))) (Rm v s)).
Definition long (F : list nat) (g : nat) : Prop := 24 <= hd O (rev F ++ [g]).
Lemma start_cut (g : nat) t r : 24 <= g -> PB <{{A}} [0;0;0] *> HoldRound.HoldRound.enc (NearEnd.G (Z.of_nat g) :: t) r -->*
  HoldRound.HoldRound.RS (HoldRound.HoldRound.enc (NearEnd.cut (NearEnd.G (Z.of_nat g) :: t)) r).
Proof.
  intros Hg. cbn [NearEnd.cut HoldRound.HoldRound.enc]. replace (Z.to_nat (Z.of_nat g)) with (24 + Z.to_nat (Z.of_nat g - 24)) by lia.
  rewrite lpow_add, Str_app_assoc. apply HoldRound.HoldRound.ritual.
Qed.
Theorem back n : 1 <= n -> exists v s, (okr (3 :: 2 :: v) /\ length v = 2 * n - 1 /\ (3 * phi (3%nat :: 2%nat :: v) s = 8 - 6 * Z.of_nat n - 32 * 4 ^ Z.of_nat n)%Z) /\ s <= 2 /\
  forall F x, long F (x + 3 * n + 8) -> C (HoldRound.HoldRound.L F x) (2 :: D32 n) (S O) -->* Restart F (x + 3 * n + 8) v s.
Proof.
  intros Hn. destruct (maximum2 n Hn) as (v & s & Hv & Hs & H). exists v, s. split; [exact Hv|]. split; [exact Hs|]. intros F x Hk. follow H.
  set (R := Es (3 :: 2 :: v) *> T s *> 0inf). follow er4. unfold HoldRound.HoldRound.L.
  assert (E : exists w, w = x + 3 * n + 8 /\ S2T F PB <* [1;1] <* [1]^^x <* [1]^^(3 * n + 6) = S2T F PB <* [1]^^w).
  { eexists. split; [reflexivity|]. change [1;1] with ([1]^^2). rewrite !side_app, <- !lpow_add. do 2 f_equal. lia. }
  destruct E as (w & Hw & ->). rewrite <- Hw in *. replace w with (S (w - 1)) by lia.
  change (S2T F PB <* [1]^^(S (w - 1))) with (S2T F PB <* [1]^^(w - 1) <* [1]). follow wall.
  change (S2T F PB <* [1]^^(w - 1) <* [1]) with (S2T F PB <* [1]^^(S (w - 1))). replace (S (w - 1)) with w by lia.
  follow era. replace ([0]^^w *> [0;0;0] *> b7 *> R) with ([0;0;0] *> [0]^^w *> b7 *> R).
  2:{ change [0;0;0] with ([0]^^3). rewrite <- !Str_app_assoc, <- !lpow_add, Nat.add_comm. reflexivity. }
  follow (sweep tm A era1 mark F PB ([0]^^w *> b7 *> R)).
  assert (E : S3B F *> [0]^^w *> b7 *> R = HoldRound.HoldRound.enc (NearEnd.gaps (map Z.of_nat (rev F) ++ [Z.of_nat w])) (Rm v s)).
  { rewrite HoldRound.HoldRound.S3B_enc. unfold NearEnd.gaps. rewrite map_app, map_map, HoldRound.HoldRound.enc_app. f_equal.
    cbn [map HoldRound.HoldRound.enc]. rewrite Nat2Z.id. reflexivity. }
  rewrite E. unfold Restart, long in *. destruct (rev F) as [|g t]; cbn [map app hd NearEnd.gaps] in *; apply start_cut; exact Hk.
Qed.
Print Assumptions back.
End Rem.
