(** * A level that has all its marks also ends cleanly

    Machine [1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA], round model of NearEnd.v.

    [full_level_emerges]: under the conditions of [Emerge.level_emerges], four visits after the last mark the level has
    its own staircase too, with a gap >= 11 behind it: k full levels are now k + 1 full levels.
    Why: with all marks there, the walker overflows by a full 4^n behind them, so the next gap is exactly 2*4^N - 2
    ([cap_block]).  The next walker comes through that gap late and leaves a longer one ([late_block]), and there the
    walker after it dies: that is the staircase.

    coqc -Q . BusyCoq NearEnd.v, Fill.v, Emerge.v, Clean.v (Coq 8.20.1); grow_check.py tests random tapes. *)
From Coq Require Import ZArith Lia List Bool.
From BusyCoq Require Import NearEnd Fill Emerge.
Import ListNotations.
Open Scope Z_scope.

Lemma dead_out T w n z t out : 0 <= w -> 2 <= n -> 2 * w + Z2 n + 9 <= z -> leavesC (At [] T w n z t) out ->
  out = G (T + 2 * w - 4 * n + 1) :: stairs (Z.to_nat n - 1) ++ E :: G (z - (2 * w + Z2 n + 9)) :: t.
Proof.
  intros Hw Hn Hz Ho. apply (leaves_det _ _ _ Ho).
  replace (G (T + 2 * w - 4 * n + 1) :: stairs (Z.to_nat n - 1) ++ E :: G (z - (2 * w + Z2 n + 9)) :: t)
    with (gaps ([] ++ [T + 2 * w - (4 * n - 1)]) ++ stairs (Z.to_nat n - 1) ++ E :: G (z - (2 * w + Z2 n + 9)) :: t)
    by (cbn [app gaps map]; f_equal; f_equal; lia).
  unfold At. apply (lvC _ _ _ _ _ _ _ w _ (st_refl _)); lia.
Qed.
(** a gap so long that the counter overflows for a full 4^n: the second gap left is 2*4^n - 2 *)
Lemma cap_block T w n z t out : 3 <= n -> 0 <= w -> 2 * w + 2 * 4 ^ n + 4 * n + 10 <= z -> leavesC (At [] T w n z t) out ->
  exists o2, out = G (T + 2 * w - 4 * n + 1) :: G (B n) :: o2.
Proof.
  intros Hn Hw Hz Ho. unfold B. destruct (Z_lt_le_dec z (2 * w + Z2 n + 9)) as [Hd|Hd].
  - pose proof (M_eq n) as HM. pose proof (M_eq (n - 1)) as HM1. pose proof (Z2_eq n). pose proof (p4s n). pose proof (p4pos n).
    replace (n - 1 + 1) with n in HM1 by lia.
    assert (Hdiv : (3 * 4 ^ n - 5 - 4 ^ n) / 3 = M (n - 1)) by (replace (3 * 4 ^ n - 5 - 4 ^ n) with (M (n - 1) * 3) by lia; apply Z.div_mul; lia).
    assert (Hs : steps (At [] T w n z t) (At [T + 2 * w - 4 * n + 1] (4 * n - 7 + 2 * 4 ^ n) 0 (n - 1) (z - 2 * (w + 4 ^ n)) t)).
    { unfold At. eapply step_conv; [apply (s_over _ _ _ _ _ _ w (4 ^ n))|]; rewrite ?Hdiv; try lia.
      - Z.div_mod_to_equations; lia.
      - Z.div_mod_to_equations; lia.
      - replace (3 * 4 ^ n - 5 - 4 ^ n) with (M (n - 1) * 3) by lia. apply Z_mod_mult.
      - unfold low. replace (n - 1 + 1) with n by lia. lia.
      - cbn [app]. cfg_eq. }
    apply (leaves_steps _ _ _ Hs) in Ho. unfold At in Ho. rewrite <- (app_nil_r [_]) in Ho.
    apply leaves_unframe in Ho as (o1 & -> & Ho). fold (At [] (4 * n - 7 + 2 * 4 ^ n) 0 (n - 1) (z - 2 * (w + 4 ^ n)) t) in Ho.
    apply first_block in Ho as (o2 & -> & _); [|lia|lia|lia]. exists o2. cbn [gaps map app]. do 3 f_equal. lia.
  - rewrite (dead_out T w n z t out) by (auto; lia). replace (Z.to_nat n - 1)%nat with (S (Z.to_nat (n - 2))) by lia.
    cbn [stairs app]. eexists. f_equal. f_equal. f_equal. replace (Z.of_nat (Z.to_nat (n - 2)) + 2) with n by lia. reflexivity.
Qed.

(** ** The last visits of a level: h + 1 odd marks and anything behind them *)
Definition Dp N h := 2 * 4 ^ (N + 1) + (6 * N - 10 + 1 * (9 * (16 ^ Z.of_nat h * (4 * (4 * (N + 10)))))) / 5.
Lemma odd_full N h k T0 w0 x t : entry N w0 -> full N h ->
  exists T w, steps (At k T0 w0 N (2 * w0 - N + 4) (gaps (gz (-1) N (4 * (N + 10)) (S h)) ++ G x :: t))
      (At (k ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) h) T w (N + 1) x t) /\
  5 * w = 24 * (16 ^ Z.of_nat h * (4 * (N + 10))) + 4 * N - 15 /\ T + 2 * w - 4 * (N + 1) + 1 = Dp N h.
Proof.
  intros He [Hf _]. pose proof He as (HN & [q Hq] & Hw0 & Hlow). unfold Dp.
  pose proof (M_eq N) as HM. pose proof (p4s N) as HP. pose proof (p4big N HN) as Hbig.
  destruct (gz_head (-1) N (16 * (4 * (N + 10))) h x t) as (z2 & t2 & Ht2).
  destruct (odd_run N x t HN h (k ++ [T0 + 2 * w0 - N + 25]) (N + 8) z2 t2) as (r & Hr & Hs); [rewrite Ht2; do 4 f_equal; lia | lia | |].
  { replace (5 * (N + 8) - N) with (4 * (N + 10)) by lia. exact Hf. }
  replace (5 * (N + 8) - N) with (4 * (N + 10)) in * by lia.
  exists (2 * 4 ^ (N + 1) + 6 * N + 7 - 12 * r), (24 * r - 4 * N - 3).
  split; [|split; [lia | rewrite (div5 _ (36 * r - 6 * N - 2)) by lia; lia]].
  cbn [gz gaps map app]. rewrite (div5 _ (- 6 * N - 74)) by lia. unfold gaps in Ht2. rewrite <- Ht2.
  eapply st_step. { unfold At. apply (s_inc _ _ _ _ _ _ (w0 - q + 1)); unfold low; lia. }
  eapply steps_trans. { eapply steps_eq; [|apply (mark_odd k (T0 + 2 * w0 - N + 3) (q - 1) N (2 * 4 ^ (N + 1) + (- 6 * N - 74)) (G z2 :: t2)); lia]. unfold At. cfg_eq. }
  eapply steps_trans.
  { eapply steps_eq; [|apply (mark_over k (T0 + 2 * w0 - N + 3 + 4 * N + 25) 0 (N + 1) (4 ^ (N + 1) - 5 * N - 46) z2 t2 (4 ^ (N + 1) - 5 * N - 46)); lia].
    cfg_eq. }
  eapply steps_eq; [|eapply steps_conv; [exact Hs|]].
  + cfg_eq.
  + rewrite <- app_assoc. cbn [app]. replace (16 * (N + 10)) with (4 * (4 * (N + 10))) by lia. reflexivity.
Qed.
Lemma late_block e T w n z t out : 0 <= e -> 2 <= n -> 0 <= z -> z / 2 + e <= w -> leavesC (At [] T w n z t) out ->
  wide (T + 2 * w - 4 * n + 1 + 6 * e + 12) out.
Proof.
  intros He Hn Hz0 Hz [k T1 v n1 z1 t0 c i Hs Hc Hc0 Hz1 _ Hn1].
  assert (HL : late e (T + 2 * w - 4 * n + 1) (Cfg k T1 v n1 z1 t0)).
  { apply (late_steps e _ _ _ He Hs); [unfold At; fields; lia|]. unfold At, late, reach. fields. left.
    split; [reflexivity|]. split; [lia|]. lia. }
  destruct HL as [(_ & _ & _ & Hl) | HR]; fields; [exfalso; pose proof (Z2_eq n1); pose proof (p4pos (n1 + 1)); Z.div_mod_to_equations; lia|].
  unfold roomy, reach in HR. fields. destruct k as [|b k]; cbn [app gaps map wide]; lia.
Qed.

(* odd to even: the first gap is at least Dp, and more when x is only 2*4^N - 2 *)
Lemma end_odd N T0 w0 h R b : entry N w0 -> full N h -> wide (B N) R -> visit N T0 w0 (odR N w0 (S h) R) b ->
  exists R', b = evR N w0 h R' /\ wide (Dp N h) R' /\ (forall r, R = G (B N) :: r -> wide (takes N h + 11) R').
Proof.
  intros He Hf HR (g & t & g1 & t1 & Ea & -> & _ & Ho). destruct R as [|[x|] R]; [destruct HR | | destruct HR]. pose proof He as (HN & _).
  unfold odR in Ea. apply Ginj in Ea as [<- <-]. cbn [wide] in HR.
  destruct (odd_full N h [] T0 w0 x R He Hf) as (T & w & Hs & Hw & HK).
  replace (2 * w0 - N + 15 - 11) with (2 * w0 - N + 4) in Ho by lia.
  apply (leaves_steps _ _ _ Hs) in Ho. unfold At in Ho. rewrite app_nil_l, <- (app_nil_r (_ :: gz _ _ _ _)) in Ho.
  apply leaves_unframe in Ho as (o1 & E1 & Ho). cbn [gaps map app] in E1. apply Ginj in E1 as [-> ->].
  fold (At [] T w (N + 1) x R) in Ho. exists o1. split; [|split].
  - unfold evR. f_equal. f_equal. lia.
  - apply leaves_reach in Ho as (g' & t' & -> & Hr); [|unfold At; fields; lia | reflexivity]. unfold reach, At in Hr. fields. cbn [wide]. lia.
  - intros r E. apply Ginj in E as [-> ->]. pose proof (p4s N). pose proof (p4big N HN). pose proof (Z2_eq N). destruct Hf as [_ Hf]. unfold B in *.
    pose proof (p16pos h).
    assert (HX : 1 * (N + 10) <= 16 ^ Z.of_nat h * (N + 10)) by (apply Z.mul_le_mono_nonneg_r; lia).
    apply (late_block (w - (4 ^ N - 1))) in Ho; [|lia|lia|lia| replace (2 * 4 ^ N - 2) with ((4 ^ N - 1) * 2) by lia; rewrite Z.div_mul by lia; lia].
    rewrite HK in Ho. destruct o1 as [|[y|] o1]; [destruct Ho | | destruct Ho]. cbn [wide] in *. eapply Z.le_trans; [|exact Ho].
    unfold takes, Dp. set (X := 16 ^ Z.of_nat h * (N + 10)) in *.
    replace (16 ^ Z.of_nat h * (4 * (4 * (N + 10)))) with (16 * X) by (unfold X; ring).
    replace (16 ^ Z.of_nat h * (4 * (N + 10))) with (4 * X) in * by (unfold X; ring).
    clearbody X. Z.div_mod_to_equations; lia.
Qed.

(* even to odd *)
Lemma end_even N T0 w0 h R b : entry N w0 -> full N (S h) -> fits N (S h) -> wide (Dp N (S h)) R -> visit N T0 w0 (evR N w0 (S h) R) b ->
  exists R', b = odR N w0 (S (S h)) R' /\ (exists r, R' = G (B N) :: r) /\
    (wide (takes N (S h) + 11) R -> exists g' t', 11 <= g' /\ R' = stairs (Z.to_nat N - 1) ++ E :: G g' :: t').
Proof.
  intros He [_ Hf] Hft HR (g & t & g1 & t1 & Ea & -> & _ & Ho). destruct R as [|[x|] R]; [destruct HR | | destruct HR]. pose proof He as (HN & _).
  unfold evR in Ea. apply Ginj in Ea as [<- <-]. cbn [wide] in *. unfold fits in Hft.
  pose proof (p4s N). pose proof (p4big N HN). pose proof (Z2_eq N). pose proof (p16pos (S h)) as Hp.
  assert (Hc : 6 * (16 ^ Z.of_nat (S h) * (N + 10)) <= 5 * 4 ^ N) by lia.
  destruct (die_level N h [] T0 w0 x R He Hc) as (T & w & r & Hs & Hr & HT & Hw). unfold even_group in Hs.
  assert (HX : 1 * (N + 10) <= 16 ^ Z.of_nat (S h) * (N + 10)) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (HD : T + 2 * w - 4 * N + 1 = 2 * 4 ^ (N + 1) + (6 * N - 10 + -1 * (9 * (16 ^ Z.of_nat (S h) * (4 * (N + 10))))) / 5)
    by (rewrite (div5 _ (- 36 * r - 6 * N - 2)) by lia; lia).
  assert (HDp : Dp N (S h) = 2 * 4 ^ (N + 1) + 144 * r + 30 * N - 2)
    by (unfold Dp; rewrite (div5 _ (144 * r + 30 * N - 2)) by lia; lia).
  replace (2 * w0 + 2 * N + 39 - 11) with (2 * w0 + 2 * N + 28) in Ho by lia.
  apply (leaves_steps _ _ _ Hs) in Ho. unfold At in Ho. rewrite app_nil_l, <- (app_nil_r (_ :: gz _ _ _ _)) in Ho.
  apply leaves_unframe in Ho as (o1 & E1 & Ho). cbn [gaps map app] in E1. apply Ginj in E1 as [-> ->]. fold (At [] T w N x R) in Ho.
  assert (Ho2 := Ho). apply cap_block in Ho as (o2 & ->); [|lia|lia|lia].
  exists (G (B N) :: o2). split; [|split; [eauto|]].
  - unfold odR. rewrite (gz_snoc (-1) N (S h)), gaps_app, <- app_assoc, <- HD. cbn [gaps map app]. f_equal. f_equal. lia.
  - intros Hx. unfold takes in Hx. rewrite (div5 _ r) in Hx by lia.
    apply dead_out in Ho2; [|lia|lia|lia]. exists (x - (2 * w + Z2 N + 9)), R. split; [lia|]. apply Ginj in Ho2 as [_ Ho2]. exact Ho2.
Qed.

Lemma visits_split N T0 w0 q p a b : visits N T0 w0 (p + q) a b -> exists c, visits N T0 w0 p a c /\ visits N T0 w0 q c b.
Proof.
  rewrite Nat.add_comm. revert b. induction q as [|q IH]; intros b H; [exists b; split; [exact H | constructor]|].
  cbn [Nat.add] in H. inversion H as [|? ? c ? H1 V]; subst. destruct (IH _ H1) as (d & Hd1 & Hd2).
  exists d. split; [exact Hd1 | econstructor; eassumption].
Qed.
Lemma visits_app N T0 w0 p q a b c : visits N T0 w0 p a b -> visits N T0 w0 q b c -> visits N T0 w0 (q + p) a c.
Proof. intros H1. induction 1; [exact H1|]. cbn [Nat.add]. econstructor; eauto. Qed.
Lemma visits_one N T0 w0 a b : visits N T0 w0 1 a b <-> visit N T0 w0 a b.
Proof. split; [intros H; inversion H as [|? ? c ? H1 V]; subst; inversion H1; subst; exact V | intros V; econstructor; [constructor | exact V]]. Qed.

(** Two more pairs of visits, and the level is full with its own staircase. *)
Lemma visits_clean N T0 w0 h a : entry N w0 -> full N (S h) -> fits N (S h) ->
  forall R, a = odR N w0 (S (S h)) R -> wide (B N) R -> forall b, visits N T0 w0 4 a b ->
  exists g' t', 11 <= g' /\ b = odR N w0 (S (S h)) (stairs (Z.to_nat N - 1) ++ E :: G g' :: t').
Proof.
  intros He Hf Hft R -> HR b H. inversion H as [|? ? b3 ? H3 V4]; subst. inversion H3 as [|? ? b2 ? H2 V3]; subst.
  inversion H2 as [|? ? b1 ? H1 V2]; subst. inversion H1 as [|? ? b0 ? H0 V1]; subst. inversion H0; subst.
  destruct (end_odd N T0 w0 (S h) R b1 He Hf HR V1) as (R1 & -> & HR1 & _).
  destruct (end_even N T0 w0 h R1 b2 He Hf Hft HR1 V2) as (R2 & -> & [r2 ->] & _).
  destruct (end_odd N T0 w0 (S h) (G (B N) :: r2) b3 He Hf ltac:(cbn [wide]; lia) V3) as (R3 & -> & HR3 & HC).
  destruct (end_even N T0 w0 h R3 b He Hf Hft HR3 V4) as (R4 & -> & _ & HC2).
  destruct (HC2 (HC r2 eq_refl)) as (g' & t' & Hg' & ->). exists g', t'. auto.
Qed.

(** ** k full levels become k + 1 full levels *)
Theorem full_level_emerges ls : start ls -> exists N w0 l, start (ls ++ [l]) /\ lN l = N /\ N + 3 = 2 ^ (Z.of_nat (length ls) + 4) /\
  forall g t s y, 11 <= g -> (s = 1%nat /\ 2 * w0 + 4 * N + 21 <= g) \/ (s = 2%nat /\ g <= 2 * w0 - 2 * N) ->
    cycles ((2 * lh l + 6 + s) * 2 ^ S (length ls)) (tape_of ls (zeros ls) g t) y ->
    exists g' t', 11 <= g' /\ y = tape_of (ls ++ [l]) (zeros ls ++ [true]) g' t'.
Proof.
  intros Hl. destruct (next_exists ls Hl) as (N & T0 & w0 & Hn). pose proof Hn as (K & He & HN & _ & Hs & _).
  destruct (level_exists N (Z.of_nat (length ls) + 4) T0 w0 ltac:(lia) HN He) as (h & T1 & w1 & _ & Hl2).
  specialize (Hl2 [] (lv_nil _ _ _)). exists N, w0, (Lev N (S h) T0 w0 (T1 - 3 * (2 * N + 3) - 14)). cbn [lh lN].
  assert (Hfull : full N (S h)) by (inversion Hl2; assumption).
  assert (Hfit := full_fits N (Z.of_nat (length ls) + 4) _ ltac:(lia) HN Hfull).
  split; [apply Hs, Hl2|]. split; [reflexivity|]. split; [exact HN|]. intros g t s y Hg Hs1 Hy.
  destruct (visits_cycles ls N T0 w0 Hl Hn _ (G g :: t) y Hg Hy) as (b & -> & Hv & _).
  replace (2 * S h + 6 + s)%nat with ((2 * S (S h) + s) + 4)%nat in Hv by lia.
  apply visits_split in Hv as (c & Hc1 & Hc2).
  destruct (visits_marks N T0 w0 (G g :: t) He s (first_visits _ _ _ _ _ _ He Hs1) (S (S h)) c) as (R & -> & HR);
    [intros j Hj; apply Hfit; lia | exact Hc1|].
  destruct (visits_clean N T0 w0 h _ He Hfull (Hfit (S h) ltac:(lia)) R eq_refl HR b Hc2) as (g' & t' & Hg' & ->).
  exists g', t'. split; [exact Hg'|]. unfold zeros. cbn [repeat app tape_of put odR]. unfold near. rewrite tape_snoc by apply repeat_length.
  unfold group, lead, odd_group. cbn [lN lw lh]. rewrite <- !app_assoc. reflexivity.
Qed.
Print Assumptions full_level_emerges.
