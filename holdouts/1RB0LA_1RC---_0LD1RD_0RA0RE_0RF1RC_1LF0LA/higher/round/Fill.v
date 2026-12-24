(** * A level that is still filling up

    Machine [1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA], round model of NearEnd.v.  A level has N digits and m even marks, or
    m odd marks and a staircase (NearEnd.v covers it when it is full: m = lh l + 1 odd marks, m = lh l even ones).
    - [die_fill], [pass_fill]: what one walker does at a level that is not full, even and odd;
    - [fill_even], [fill_odd]: the same as a whole restart, behind any number of full levels;
    - [level_fills]: so the level fills up, one change every 2^(levels + 1) restarts, until it is one more full level.
    The one thing assumed: the walker that passes the odd level dies somewhere behind it ([leaves]).  What it does there
    is not described; only the first gap that it leaves is bounded below ([leaves_room]).

    coqc -Q . BusyCoq NearEnd.v; coqc -Q . BusyCoq Fill.v (Coq 8.20.1, 25 s) *)
From Coq Require Import ZArith Lia List Bool.
From BusyCoq Require Import NearEnd.
Import ListNotations.
Open Scope Z_scope.

(** ** The first trail block that a walker leaves is at least B, whatever it meets *)
Definition reach (s : cfg) := T s + 2 * (M (n s) - v s) - (4 * n s - 1).
Definition roomy (B : Z) (s : cfg) := match ks s with [] => B <= reach s | b :: _ => B <= b end.
Lemma M_4 n : 0 <= n -> M (n + 4) = 256 * M n + 425.
Proof.
  intros. replace (n + 4) with (n + 1 + 1 + 1 + 1) by lia. rewrite !M_s by lia. lia.
Qed.
Lemma roomy_step B s s' : step s s' -> 0 <= n s -> roomy B s -> roomy B s' /\ 0 <= n s'.
Proof.
  unfold roomy, reach. induction 1; cbn [NearEnd.ks NearEnd.T NearEnd.v NearEnd.n NearEnd.z NearEnd.tl]; intros Hn H'; (split; [|lia]);
    destruct k as [|b k]; cbn [app]; try exact H'; rewrite ?M_s, ?M_4 by lia; try lia.
Qed.

Lemma roomy_steps B s s' : steps s s' -> 0 <= n s -> roomy B s -> roomy B s' /\ 0 <= n s'.
Proof. induction 1 as [|a b c Hs _ IH]; auto. intros Hn H. destruct (roomy_step _ _ _ Hs Hn H). auto. Qed.

(** ** Trail blocks already laid play no part *)
Lemma frame_step k0 s s' : step s s' ->
  step (Cfg (k0 ++ ks s) (T s) (v s) (n s) (z s) (tl s)) (Cfg (k0 ++ ks s') (T s') (v s') (n s') (z s') (tl s')).
Proof.
  destruct 1; cbn [NearEnd.ks NearEnd.T NearEnd.v NearEnd.n NearEnd.z NearEnd.tl]; rewrite ?app_assoc.
  - apply s_inc; assumption. - apply s_even; assumption. - apply s_evenE; assumption. - apply s_odd; assumption.
  - apply s_over; assumption. - eapply s_overe; eassumption.
Qed.
Lemma frame k0 s s' : steps s s' ->
  steps (Cfg (k0 ++ ks s) (T s) (v s) (n s) (z s) (tl s)) (Cfg (k0 ++ ks s') (T s') (v s') (n s') (z s') (tl s')).
Proof. induction 1 as [|a b c Hs _ IH]; [constructor|]. eapply st_step; [apply frame_step, Hs | exact IH]. Qed.

(** What a walker that enters a gap with trail T1, lack w1 and N1 digits makes of the tape behind the last block:
    it dies somewhere and leaves [out] ([z0] blanks of the present gap are left, t behind it). *)
Inductive leaves T1 w1 N1 z0 t : list tok -> Prop :=
| lvs k T v n z t' c i : steps (At [] T1 w1 N1 z0 t) (Cfg k T v n z t') ->
    c = M n - v -> 0 <= c -> 2 * c + Z2 n + 9 <= z -> n = Z.of_nat i + 1 -> 1 <= n ->
    leaves T1 w1 N1 z0 t (gaps (k ++ [T + 2 * c - (4 * n - 1)]) ++ stairs i ++ E :: G (z - (2 * c + Z2 n + 9)) :: t').
Lemma leaves_room T1 w1 N1 z0 t out : 0 <= N1 -> leaves T1 w1 N1 z0 t out ->
  exists g' t', out = G g' :: t' /\ T1 + 2 * w1 - (4 * N1 - 1) <= g'.
Proof.
  intros HN [k T v n z t' c i Hs Hc Hc0 _ _ _].
  destruct (roomy_steps (T1 + 2 * w1 - (4 * N1 - 1)) _ _ Hs) as [HR _].
  { exact HN. }
  { unfold roomy, reach, At. cbn [NearEnd.ks NearEnd.T NearEnd.v NearEnd.n]. lia. }
  unfold roomy, reach in HR. cbn [NearEnd.ks NearEnd.T NearEnd.v NearEnd.n] in HR.
  destruct k as [|b k]; cbn [app gaps map]; do 2 eexists; (split; [reflexivity|]); lia.
Qed.

Lemma steps_eq a a' b : a = a' -> steps a' b -> steps a b.
Proof. intros ->. auto. Qed.

(** ** One level that is not full: m even marks, or m odd marks and a staircase *)
Definition odd_marks N (m : nat) := gaps (gz (-1) N (4 * (N + 10)) m) ++ stairs (Z.to_nat N - 1) ++ [E].
Definition fits N (m : nat) := 32 * (16 ^ Z.of_nat m * (4 * (N + 10))) <= 23 * 4 ^ (N + 1).
(* what the walker takes from the gap behind when it dies there *)
Definition takes N (m : nat) := 2 * 4 ^ (N + 1) - 2 * (24 * ((16 ^ Z.of_nat m * (N + 10) - N) / 5) + 4 * N + 3) + Z2 N + 9.

Lemma die_fill N m k T0 w0 g t : entry N w0 -> fits N m -> takes N m <= g ->
  exists T w z0, steps (At k T0 w0 N (2 * w0 + 2 * N + 28) (even_group N m ++ G g :: t))
      (At (k ++ (T0 + 2 * w0 - 4 * N + 1) :: gz (-1) N (4 * (N + 10)) m) T w N z0 t)
  /\ 0 <= w /\ g - takes N m = z0 - (2 * w + Z2 N + 9) /\ takes N m <= 11 * 4 ^ N
  /\ T + 2 * w - (4 * N - 1) = 2 * 4 ^ (N + 1) + (6 * N - 10 + -1 * (9 * (16 ^ Z.of_nat m * (4 * (N + 10))))) / 5.
Proof.
  intros He Hf Hg. pose proof He as (HN & [q Hq] & Hw0 & Hlow). unfold fits, takes in *.
  pose proof (M_eq N) as HM. pose proof (p4s N) as HP. pose proof (p4big N HN) as Hbig. pose proof (Z2_eq N) as HZ.
  destruct m as [|c].
  - change (16 ^ Z.of_nat 0) with 1 in *. rewrite (div5 _ 2) in * by lia. rewrite (div5 _ (- 6 * N - 74)) by lia.
    exists (10 * N + 23), (4 ^ (N + 1) - 6 * N - 49), (g - 4 * N + 4). split; [|lia].
    unfold even_group. cbn [gz gaps map app].
    assert (Hd : (2 * w0 + 2 * N + 28) / 2 = w0 + N + 14)
      by (replace (2 * w0 + 2 * N + 28) with ((w0 + N + 14) * 2) by lia; apply Z.div_mul; lia).
    eapply step_conv.
    { unfold At. apply (s_overe _ _ _ _ _ _ _ w0 (N + 14) (2 * N - 2) (3 * (M N - (4 ^ (N + 1) - 6 * N - 49)))); try lia.
      - rewrite Z.mul_comm. apply Z_mod_mult.
      - rewrite Z.mul_comm, Z.div_mul by lia. lia.
      - rewrite Z.mul_comm, Z.div_mul by lia. unfold low. lia. }
    rewrite (Z.mul_comm 3), Z.div_mul by lia. cfg_eq.
  - assert (Hc : 6 * (16 ^ Z.of_nat (S c) * (N + 10)) <= 5 * 4 ^ N) by lia.
    destruct (die_level N c k T0 w0 g t He Hc) as (T & w & r & Hs & Hr & -> & ->).
    rewrite (div5 _ r) in * by lia. rewrite (div5 _ (- 36 * r - 6 * N - 2)) by lia.
    assert (0 <= 16 ^ Z.of_nat (S c) * (N + 10)) by (apply Z.mul_nonneg_nonneg; [pose proof (p16pos (S c)) |]; lia).
    do 3 eexists. split; [exact Hs|]. lia.
Qed.

(** The walker passes an odd level with m marks: it turns even, with m marks, and the walker comes out with one digit
    less than behind a full level.  Its lead T1 + 2 w1 is far more than the next visit takes. *)
Lemma pass_fill N m k T0 w0 g t : entry N w0 -> fits N m -> 11 <= g ->
  exists T1 w1, steps (At k T0 w0 N (2 * w0 - N + 4) (odd_marks N m ++ G g :: t))
      (At (k ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) m) T1 w1 (2 * N + 2) (g - 11) t)
  /\ 12 * 4 ^ N - 27 <= w1 /\ w1 <= 4 ^ (2 * N + 3) - 2 /\ 0 <= T1.
Proof.
  intros He Hf Hg. pose proof He as (HN & [q Hq] & Hw0 & Hlow). unfold fits in *.
  pose proof (M_eq N) as HM. pose proof (M_s N) as HMs. pose proof (p4s N) as HP.
  pose proof (p4s (N + 1)) as HP1. pose proof (p4big N HN) as Hbig. pose proof (p4s (N - 1)) as HPm.
  replace (N - 1 + 1) with N in HPm by lia.
  assert (Hi : exists i, Z.to_nat N = S (S (S i)) /\ Z.of_nat i = N - 3) by (exists (Z.to_nat (N - 3)); split; lia).
  destruct Hi as (i & Hi & Hzi). pose proof (p4s (Z.of_nat i + 2)) as HPi.
  replace (Z.of_nat i + 2) with (N - 1) in HPi by lia.
  (* after the overflow in the first gap of the staircase: J more increments *)
  assert (Tail : forall k T w J D, w + J = D -> 0 <= w -> 2 * N + 7 <= J ->
    20 * J <= 20 * 4 ^ N -> exists T1 w1,
    steps (At k T w (N + 1) (2 * D) (stairs (S i) ++ E :: G g :: t))
      (At (k ++ [T + 2 * w - (4 * (N + 1) - 1)]) T1 w1 (2 * N + 2) (g - 11) t)
    /\ 12 * 4 ^ N - 27 <= w1 /\ w1 <= 4 ^ (2 * N + 3) - 2 /\ 0 <= T1).
  { clear k Hf. intros k T w J D HJ Hw HJ1 HJ2.
    destruct (stair_run i (k ++ [T + 2 * w - (4 * (N + 1) - 1)]) (4 * (N + 1) - 1 + 2 * J) (4 * (4 ^ (N + 1) - J) + 5) (N + 1) g t)
      as (T1 & w1 & Hs & HT1 & Hlo & Hhi & _); [lia | replace (Z.of_nat i + 2) with (N - 1) by lia; lia | lia | exact Hg |].
    exists T1, w1. replace (N + 1 + Z.of_nat i + 4) with (2 * N + 2) in Hs by lia.
    replace (N + 1 + Z.of_nat i + 5) with (2 * N + 3) in Hhi by lia. pose proof (p4pos (Z.of_nat i + 3)).
    pose proof (p4s (Z.of_nat i)). pose proof (p4s (Z.of_nat i + 1)).
    replace (Z.of_nat i + 1 + 1) with (N - 1) in * by lia.
    split; [|lia]. eapply steps_trans; [|exact Hs]. cbn [stairs app].
    replace (2 * 4 ^ (Z.of_nat i + 2) - 2) with (2 * (4 ^ (Z.of_nat i + 2) - 1)) by lia.
    eapply steps_conv; [apply (mark_over _ _ _ _ _ _ _ J); lia|]. cfg_eq. }
  unfold odd_marks. replace (Z.to_nat N - 1)%nat with (S (S i)) by lia.
  (* the lead gap, up to its last blank *)
  assert (Lead : forall T1 c, c = 2 * w0 - N + 4 ->  steps (At k T0 w0 N c T1) (At k (T0 + 2 * w0 - N + 3) (q - 1) N 1 T1)).
  { intros T1 c ->. eapply step_conv; [apply (s_inc _ _ _ _ _ _ (w0 - q + 1)); unfold low; lia | cfg_eq]. }
  destruct (gz_head (-1) N (4 * (N + 10)) m (2 * 4 ^ N - 2) (stairs (S i) ++ E :: G g :: t)) as (z1 & t1 & Ht1).
  assert (Hst : gaps (gz (-1) N (4 * (N + 10)) m) ++ stairs (S (S i)) ++ [E] ++ G g :: t = G z1 :: t1).
  { rewrite Ht1. cbn [stairs app]. do 4 f_equal. replace (Z.of_nat (S i) + 2) with N by lia. reflexivity. }
  rewrite <- !app_assoc, Hst.
  assert (Hz1 : z1 = match m with O => 2 * 4 ^ N - 2 | S _ => 2 * 4 ^ (N + 1) - 6 * N - 74 end).
  { destruct m; cbn [gz gaps map app] in Ht1; apply Ginj in Ht1 as [-> _]; [reflexivity|]. rewrite (div5 _ (- 6 * N - 74)) by lia. lia. }
  assert (Lead2 : steps (At k T0 w0 N (2 * w0 - N + 4) (G z1 :: t1)) (At k (T0 + 2 * w0 + 3 * N + 28) 0 (N + 1) (z1 - 4 * N - 18) t1)).
  { eapply steps_trans; [apply Lead; reflexivity|]. eapply steps_conv; [apply (mark_odd _ _ (q - 1)); destruct m; lia | cfg_eq]. }
  destruct m as [|h].
  - cbn [gz gaps map app] in Ht1. apply Ginj in Ht1 as [_ ->].
    destruct (Tail k (T0 + 2 * w0 + 3 * N + 28) 0 (4 ^ N - 2 * N - 10) (4 ^ N - 2 * N - 10)) as (T1 & w1 & Hs & Hw1); try lia.
    exists T1, w1. split; [|exact Hw1]. eapply steps_trans; [exact Lead2|].
    replace (z1 - 4 * N - 18) with (2 * (4 ^ N - 2 * N - 10)) by lia. eapply steps_conv; [exact Hs|].
    cbn [gz]. cfg_eq.
  - destruct (gz_head (-1) N (16 * (4 * (N + 10))) h (2 * 4 ^ N - 2) (stairs (S i) ++ E :: G g :: t)) as (z2 & t2 & Ht2).
    assert (Et : t1 = G z2 :: t2).
    { rewrite Ht2. cbn [gz gaps map app] in Ht1. apply Ginj in Ht1 as [_ ->]. reflexivity. }
    rewrite p16s in Hf. pose proof (p16pos h).
    assert (1 * (N + 10) <= 16 ^ Z.of_nat h * (N + 10)) by (apply Z.mul_le_mono_nonneg_r; lia).
    destruct (odd_run N (2 * 4 ^ N - 2) (stairs (S i) ++ E :: G g :: t) HN h (k ++ [T0 + 2 * w0 - N + 25]) (N + 8) z2 t2)
      as (r & Hr & Hs); [rewrite Ht2; do 4 f_equal; lia | lia | |].
    { replace (5 * (N + 8) - N) with (4 * (N + 10)) by lia. lia. }
    replace (5 * (N + 8) - N) with (4 * (N + 10)) in * by lia.
    destruct (Tail ((k ++ [T0 + 2 * w0 - N + 25]) ++ gz 1 N (4 * (4 * (N + 10))) h) (2 * 4 ^ (N + 1) + 6 * N + 7 - 12 * r)
      (24 * r - 4 * N - 3) (4 ^ N - 1 - (24 * r - 4 * N - 3)) (4 ^ N - 1)) as (T1 & w1 & Hs2 & Hw1); try lia.
    exists T1, w1. split; [|exact Hw1]. eapply steps_trans; [exact Lead2|].
    eapply steps_trans.
    { rewrite Et. replace (z1 - 4 * N - 18) with (2 * (4 ^ (N + 1) - 5 * N - 46)) by lia.
      apply (mark_over _ _ _ _ _ _ _ (4 ^ (N + 1) - 5 * N - 46)); lia. }
    eapply steps_trans; [eapply steps_conv; [|reflexivity]|].
    { eapply steps_eq; [|exact Hs]. cfg_eq. }
    replace (2 * 4 ^ N - 2) with (2 * (4 ^ N - 1)) by lia. eapply steps_conv; [exact Hs2|].
    rewrite gz_snoc. rewrite <- !app_assoc. cbn [app]. replace (16 * (N + 10)) with (4 * (4 * (N + 10))) by lia.
    rewrite (div5 _ (36 * r - 6 * N - 2)) by lia. cfg_eq.
Qed.

(** ** Behind m full levels.  [exits ls K N T0 w0]: with all bits odd the walker comes out of the levels ls as the
    entry (N, T0, w0) of the next one, leaves all bits even, and lays the blocks K. *)
Lemma walk_out_all N T0 w0 ls : levels N T0 w0 ls -> entry N w0 -> exists K N' T1 w1, entry N' w1 /\
  N' + 3 = 2 ^ Z.of_nat (length ls) * (N + 3) /\ (forall l2, levels N' T1 w1 l2 -> levels N T0 w0 (ls ++ l2)) /\
  forall g t, 11 <= g ->
   (forall k x t1, tape 0 ls (map (fun _ => true) ls) g t = G x :: t1 -> steps (At k T0 w0 N (x - 11) t1) (At (k ++ K) T1 w1 N' (g - 11) t)) /\
   gaps K ++ G (g + (T1 - 3 * N' - 14)) :: t = tape (T0 - 3 * N - 14) ls (map (fun _ => false) ls) g t.
Proof.
  induction 1 as [|N T0 w0 h T1 w1 ls He Hf He1 Hpass Hdie Hl IH]; intros He0.
  - exists [], N, T0, w0. split; [assumption|]. split; [change (2 ^ Z.of_nat (length (@nil lev))) with 1; lia|].
    split; [auto|]. intros g t Hg. split; [|reflexivity]. intros k x t1 Hx. cbn [tape map] in Hx. apply Ginj in Hx as [<- <-].
    replace (g + 0 - 11) with (g - 11) by lia. rewrite app_nil_r. constructor.
  - destruct (IH He1) as (K & N' & T & w & Hen & HN & Hl2 & H).
    exists ((T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) (S h) ++ K), N', T, w. split; [exact Hen|]. split.
    { rewrite HN. cbn [length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
    split; [intros l2 H2; cbn [app]; apply (lv_cons _ _ _ _ _ w1); auto|].
    intros g t Hg. destruct (H g t Hg) as [Hs Heq]. split.
    + intros k x t1 Hx. cbn [tape map] in Hx. apply Ginj in Hx as [Hx Ht1].
      destruct (tape_head _ _ _ _ (map (fun _ => true) ls) g t Hl Hg) as (x' & t' & H5 & Hd).
      pose proof (Hd 0) as Ht. rewrite Z.add_0_r in Ht.
      specialize (Hs (k ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) (S h)) x' t' Ht).
      rewrite <- app_assoc in Hs. cbn [app] in Hs. eapply steps_trans; [|exact Hs]. unfold group, lead in *. cbn [lN lw lh] in *.
      rewrite <- Ht1, Ht. replace (x - 11) with (2 * w0 - N + 4) by lia. apply Hpass, H5.
    + cbn [tape map]. unfold group, lead. cbn [lN lw lh ld]. rewrite <- Heq. unfold gaps, even_group, gaps.
      cbn [map app]. rewrite map_app, <- app_assoc. f_equal. f_equal. lia.
Qed.

(** The tape: the levels ls with their bits, then the level that fills up, with its lead gap, its m marks (and
    staircase when it is odd), and any gap g and tape t behind it. *)
Definition ev N w0 (m : nat) (r : list tok) := G (2 * w0 + 2 * N + 39) :: even_group N m ++ r.
Definition od N w0 (m : nat) (r : list tok) := G (2 * w0 - N + 15) :: odd_marks N m ++ r.
Definition put ls bits (r : list tok) := match r with G g :: t => tape_of ls bits g t | _ => [] end.
Definition zeros (ls : list lev) := repeat false (S (length ls)).
Definition ones (ls : list lev) := repeat true (S (length ls)).

Definition next ls N T0 w0 := exists K, entry N w0 /\ N + 3 = 2 ^ (Z.of_nat (length ls) + 4) /\ (exists K0, K = 1320 :: K0) /\
  (forall l2, levels N T0 w0 l2 -> start (ls ++ l2)) /\ forall g t, 11 <= g ->
   (exists t0, tape_of ls (ones ls) g t = G 1257 :: t0 /\ steps (Cfg [] 74 2116 5 (1257 - 32) t0) (At K T0 w0 N (g - 11) t)) /\
   cut (gaps K) ++ G (g + (T0 - 3 * N - 14)) :: t = tape_of ls (zeros ls) g t.
Lemma next_exists ls : start ls -> exists N T0 w0, next ls N T0 w0.
Proof.
  intros Hl. assert (He : entry 13 57667301).
  { split; [lia|]. split; [exists 6; reflexivity|]. split; [lia|]. vm_compute. discriminate. }
  destruct (walk_out_all _ _ _ _ Hl He) as (K & N & T0 & w0 & He1 & HN & Hl2 & H).
  exists N, T0, w0, (1320 :: 8628 :: K). split; [exact He1|]. split; [rewrite HN, Z.pow_add_r by lia; lia|].
  split; [eexists; reflexivity|]. split; [exact Hl2|]. intros g t Hg. destruct (H g t Hg) as [Hs Heq].
  unfold ones, zeros. cbn [repeat tape_of]. rewrite !repeat_map. split.
  - destruct (tape_head _ _ _ _ (map (fun _ => true) ls) g t Hl Hg) as (x & t1 & H5 & Hd).
    pose proof (Hd 0) as Ht. rewrite Z.add_0_r in Ht. unfold near. rewrite Ht. eexists. split; [reflexivity|].
    eapply steps_trans; [exact (front_odd x t1 H5) | exact (Hs [1320; 8628] x t1 Ht)].
  - change (8684 - 3 * 13 - 14) with 8631 in Heq. unfold near, front, gaps in *. cbn [map cut app]. rewrite Heq. reflexivity.
Qed.

(** An even level: the walker dies behind it, it turns odd and has one mark more. *)
Theorem fill_even ls N T0 w0 m g t : next ls N T0 w0 -> fits N m -> takes N m <= g ->
  cycle (put ls (ones ls) (ev N w0 m (G g :: t))) (put ls (zeros ls) (od N w0 (S m) (G (g - takes N m) :: t))).
Proof.
  intros (K & He & _ & [K0 HK] & _ & H) Hf Hg. pose proof He as (HN & _ & Hw0 & _). unfold ev, od, put.
  destruct (H (2 * w0 + 2 * N + 39) (even_group N m ++ G g :: t) ltac:(lia)) as [(t0 & -> & Hs) _].
  destruct (H (2 * w0 - N + 15) (odd_marks N (S m) ++ G (g - takes N m) :: t) ltac:(lia)) as [_ <-].
  destruct (die_fill N m K T0 w0 g t He Hf Hg) as (T & w & z0 & Hs2 & Hw & Hz & _ & HT).
  replace (2 * w0 + 2 * N + 39 - 11) with (2 * w0 + 2 * N + 28) in Hs by lia.
  assert (Hs' := steps_trans _ _ _ Hs Hs2). unfold At at 1 in Hs'.
  assert (Hr : forall k0 r, hd 0 ((K ++ (T0 + 2 * w0 - 4 * N + 1) :: k0) ++ r) = 1320) by (intros; rewrite HK; reflexivity).
  pose proof (cyc 1257 _ _ _ _ _ _ _ w (Z.to_nat N - 1) ltac:(lia) Hs' ltac:(lia) Hw ltac:(lia) ltac:(lia) ltac:(lia)) as HC.
  rewrite Hr in HC. specialize (HC ltac:(lia)). rewrite HT, <- Hz in HC.
  match goal with |- cycle _ ?b => match type of HC with cycle _ ?c => replace b with c; [exact HC|] end end.
  unfold odd_marks. rewrite gz_snoc, !gaps_app. cbn [gaps map]. rewrite <- !app_assoc. cbn [app].
  replace (2 * w0 - N + 15 + (T0 - 3 * N - 14)) with (T0 + 2 * w0 - 4 * N + 1) by lia.
  rewrite <- ?app_assoc. rewrite HK; cbn [gaps map app cut]; rewrite <- ?app_assoc; reflexivity.
Qed.

(** An odd level: the walker passes it, it turns even with the same marks, and whatever the walker leaves behind it
    begins with a gap that is long enough for the next visit. *)
Theorem fill_odd ls N T0 w0 m g t : next ls N T0 w0 -> fits N m -> 11 <= g ->
  exists T1 w1, forall out, leaves T1 w1 (2 * N + 2) (g - 11) t out ->
    cycle (put ls (ones ls) (od N w0 m (G g :: t))) (put ls (zeros ls) (ev N w0 m out)) /\
    exists g' t', out = G g' :: t' /\ takes N m + 11 <= g'.
Proof.
  intros (K & He & _ & [K0 HK] & _ & H) Hf Hg. pose proof He as (HN & _ & Hw0 & _). unfold ev, od, put.
  destruct (pass_fill N m K T0 w0 g t He Hf Hg) as (T1 & w1 & Hs2 & Hlo & _ & HT1). exists T1, w1. intros out Hout. split.
  - destruct (H (2 * w0 - N + 15) (odd_marks N m ++ G g :: t) ltac:(lia)) as [(t0 & -> & Hs) _].
    destruct (H (2 * w0 + 2 * N + 39) (even_group N m ++ out) ltac:(lia)) as [_ <-].
    destruct Hout as [k T v n z t' c i Hw Hc Hc0 Hz Hn Hn1].
    replace (2 * w0 - N + 15 - 11) with (2 * w0 - N + 4) in Hs by lia.
    apply (frame (K ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) m)) in Hw.
    unfold At in Hw at 1 2 3 4 5 6. cbn [NearEnd.ks NearEnd.T NearEnd.v NearEnd.n NearEnd.z NearEnd.tl] in Hw. rewrite app_nil_r in Hw.
    assert (Hs' := steps_trans _ _ _ (steps_trans _ _ _ Hs Hs2) Hw).
    assert (Hr : forall k0 r, hd 0 ((K ++ (T0 + 2 * w0 - N + 25) :: k0) ++ r) = 1320) by (intros; rewrite HK; reflexivity).
    pose proof (cyc 1257 _ _ _ _ _ _ _ c i ltac:(lia) Hs' Hc Hc0 Hz Hn Hn1) as HC.
    rewrite <- (app_assoc K), <- app_comm_cons in HC.
    assert (Hr2 : hd 0 ((K ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) m ++ k) ++ [T + 2 * c - (4 * n - 1)]) = 1320) by apply Hr.
    rewrite Hr2 in HC. specialize (HC ltac:(lia)).
    match goal with |- cycle _ ?b => match type of HC with cycle _ ?x => replace b with x; [exact HC|] end end.
    unfold even_group. replace (2 * w0 + 2 * N + 39 + (T0 - 3 * N - 14)) with (T0 + 2 * w0 - N + 25) by lia.
    unfold gaps. rewrite HK; cbn [map app cut]; repeat (rewrite ?map_app, <- ?app_assoc; cbn [map app]); reflexivity.
  - destruct (leaves_room T1 w1 (2 * N + 2) _ _ _ ltac:(lia) Hout) as (g' & t' & -> & Hg'). exists g', t'. split; [reflexivity|].
    destruct (die_fill N m [] T0 w0 (takes N m) [] He Hf ltac:(lia)) as (_ & _ & _ & _ & _ & _ & Ht & _).
    pose proof (p4big N HN). lia.
Qed.

(** How a level begins: the walker that comes out of the full levels dies in the first gap behind them, if that gap is
    long enough, and leaves the level odd with no marks: its lead gap and its staircase. *)
Definition begins N w0 := 2 * w0 + Z2 N + 20.
Theorem level_begins ls N T0 w0 g t : next ls N T0 w0 -> begins N w0 <= g ->
  cycle (tape_of ls (ones ls) g t) (put ls (zeros ls) (od N w0 0 (G (g - begins N w0) :: t))).
Proof.
  intros (K & He & _ & [K0 HK] & _ & H) Hg. pose proof He as (HN & _ & Hw0 & _). unfold od, put, begins in *.
  pose proof (Z2_eq N) as HZ. pose proof (p4big N HN). pose proof (p4s N).
  destruct (H g t ltac:(lia)) as [(t0 & -> & Hs) _].
  destruct (H (2 * w0 - N + 15) (odd_marks N 0 ++ G (g - (2 * w0 + Z2 N + 20)) :: t) ltac:(lia)) as [_ <-].
  unfold At at 1 in Hs.
  pose proof (cyc 1257 _ _ _ _ _ _ _ w0 (Z.to_nat N - 1) ltac:(lia) Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HC.
  rewrite HK in HC at 1. specialize (HC ltac:(cbn [app hd]; lia)).
  match goal with |- cycle _ ?b => match type of HC with cycle _ ?c => replace b with c; [exact HC|] end end.
  unfold odd_marks. rewrite HK.
  replace (2 * w0 - N + 15 + (T0 - 3 * N - 14)) with (T0 + 2 * w0 - (4 * N - 1)) by lia.
  replace (g - 11 - (2 * w0 + Z2 N + 9)) with (g - (2 * w0 + Z2 N + 20)) by lia.
  cbn [gz]. unfold gaps. repeat (rewrite ?map_app, <- ?app_assoc; cbn [map app cut]). reflexivity.
Qed.

(** ** The whole filling of a level *)
Lemma full_fits N k h : 4 <= k -> N + 3 = 2 ^ k -> full N h -> forall m, (m <= h)%nat -> fits N m.
Proof.
  intros Hk HN [Hf _] m Hm. assert (H16 : 16 <= 2 ^ k) by (change 16 with (2 ^ 4); apply Z.pow_le_mono_r; lia).
  assert (Hh : 16 ^ Z.of_nat m <= 16 ^ Z.of_nat h) by (apply Z.pow_le_mono_r; lia).
  unfold fits. assert (H : 32 * (16 ^ Z.of_nat h * (4 * (N + 10))) <= 23 * 4 ^ (N + 1)).
  { assert (HA : 16 ^ Z.of_nat h * (4 * 2 ^ k) = 2 ^ (4 * Z.of_nat h + (2 + k))).
    { rewrite !Z.pow_add_r, Z.pow_mul_r by lia. reflexivity. }
    assert (HB : 4 ^ (N + 1) = 2 ^ (2 * (N + 1))) by (rewrite Z.pow_mul_r by lia; reflexivity).
    replace (N + 10) with (2 ^ k + 7) in * by lia. pose proof (p16pos h) as Hp.
    set (q := 16 ^ Z.of_nat h) in *. set (K := 2 ^ k) in *.
    assert (q * 16 <= q * K) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (Hc : 2 * (q * (4 * K)) <= 4 ^ (N + 1)); [|lia].
    destruct (Z_lt_le_dec (4 * Z.of_nat h + (2 + k)) (2 * (N + 1))) as [Hd|Hd].
    - rewrite HA, HB. rewrite <- Z.pow_succ_r by lia. apply Z.pow_le_mono_r; lia.
    - exfalso. apply (Z.pow_le_mono_r 2) in Hd; [|lia]. rewrite <- HA, <- HB in Hd. lia. }
  assert (16 ^ Z.of_nat m * (4 * (N + 10)) <= 16 ^ Z.of_nat h * (4 * (N + 10))) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.
Lemma tape_snoc l g t ls : forall bs d, length bs = length ls ->
  tape d (ls ++ [l]) (bs ++ [true]) g t = tape d ls bs (lead l true) (group l true ++ G g :: t).
Proof.
  induction ls as [|a ls IH]; intros [|b bs] d H; try discriminate; cbn [app tape].
  - rewrite Z.add_0_r. reflexivity.
  - rewrite IH by (cbn in H; lia). reflexivity.
Qed.
Lemma count_up ls g t : start ls -> 11 <= g -> cycles (2 ^ S (length ls) - 1) (tape_of ls (zeros ls) g t) (tape_of ls (ones ls) g t).
Proof.
  intros Hl Hg. rewrite <- (Nat.mul_1_l (2 ^ S (length ls) - 1)).
  apply (climb (S (length ls)) 1 (fun bs => tape_of ls bs g t)). intros bs Hb Hin.
  econstructor; [|constructor]. apply restart_adds_one; auto.
Qed.

(** Behind any full levels ls the next level fills up as follows, with c = 2^(length ls + 1) restarts for each change:
    - even, m marks -> odd, m + 1 marks, as soon as the gap behind is at least [takes N m];
    - odd, m marks -> even, m marks, whatever stands behind, if the walker that comes out of the level dies there;
      and the gap that it leaves is always long enough for the next change;
    - this goes on up to m = lh l; the odd level with lh l + 1 marks is full: one more bit of the near-end law. *)
Theorem level_fills ls : start ls -> exists N w0 l, start (ls ++ [l]) /\ lN l = N /\ N + 3 = 2 ^ (Z.of_nat (length ls) + 4) /\
  entry N w0 /\ (forall m, (m <= lh l)%nat -> fits N m) /\
  (forall m g t, (m <= lh l)%nat -> takes N m <= g ->
     cycles (2 ^ S (length ls)) (put ls (zeros ls) (ev N w0 m (G g :: t)))
       (put ls (zeros ls) (od N w0 (S m) (G (g - takes N m) :: t)))) /\
  (forall m g t, (m <= lh l)%nat -> 11 <= g -> exists T1 w1, forall out, leaves T1 w1 (2 * N + 2) (g - 11) t out ->
     cycles (2 ^ S (length ls)) (put ls (zeros ls) (od N w0 m (G g :: t))) (put ls (zeros ls) (ev N w0 m out)) /\
     exists g' t', out = G g' :: t' /\ takes N m + 11 <= g') /\
  (forall g t, put ls (zeros ls) (od N w0 (S (lh l)) (G g :: t)) = tape_of (ls ++ [l]) (zeros ls ++ [true]) g t).
Proof.
  intros Hl. destruct (next_exists ls Hl) as (N & T0 & w0 & Hn). pose proof Hn as (K & He & HN & _ & Hs & _).
  destruct (level_exists N (Z.of_nat (length ls) + 4) T0 w0 ltac:(lia) HN He) as (h & T1 & w1 & _ & Hl2).
  specialize (Hl2 [] (lv_nil _ _ _)). exists N, w0, (Lev N (S h) T0 w0 (T1 - 3 * (2 * N + 3) - 14)). cbn [lh lN].
  assert (Hfull : full N (S h)) by (inversion Hl2; assumption).
  assert (Hfit := full_fits N (Z.of_nat (length ls) + 4) _ ltac:(lia) HN Hfull). pose proof He as (H13 & _ & Hw0 & _).
  assert (Hc : (2 ^ S (length ls) = (2 ^ S (length ls) - 1) + 1)%nat) by (pose proof (Nat.pow_nonzero 2 (S (length ls)) ltac:(discriminate)); lia).
  split; [apply Hs, Hl2|]. split; [reflexivity|]. split; [exact HN|]. split; [exact He|]. split; [exact Hfit|]. split; [|split].
  - intros m g t Hm Hg. rewrite Hc. eapply cycles_trans; [apply count_up; [exact Hl | lia]|].
    econstructor; [|constructor]. apply (fill_even ls N T0); auto.
  - intros m g t Hm Hg. destruct (fill_odd ls N T0 w0 m g t Hn (Hfit m Hm) Hg) as (T2 & w2 & H). exists T2, w2. intros out Hout.
    destruct (H out Hout) as [HC HR]. split; [|exact HR]. rewrite Hc. eapply cycles_trans; [apply count_up; [exact Hl | lia]|].
    econstructor; [exact HC|constructor].
  - intros g t. unfold zeros. cbn [repeat app tape_of put od]. unfold near. rewrite tape_snoc by apply repeat_length. reflexivity.
Qed.
Print Assumptions level_fills.
