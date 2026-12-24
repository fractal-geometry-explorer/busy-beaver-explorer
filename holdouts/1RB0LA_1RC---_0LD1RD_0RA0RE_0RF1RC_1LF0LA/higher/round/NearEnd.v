(** * The near end of the restart tape is a binary counter

    Machine [1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA].  This file is about the round model
    (higher/round/model.py), a map on lists of gaps.  ../../busycoq/round/HoldRound.v proves that every step and every
    cycle of this file is a run of the machine, and states the near-end law for the machine.  The machine stays open.

    Proved, for every number of full levels and every gap g >= 11 and tape t behind them:
    - [restart_adds_one]: one restart adds 1 to the bits (one for the front part, one per level; odd = 1);
    - [near_end_law]: so 2^(m+1) - 1 restarts lead from all bits even to all bits odd, and nothing behind is touched;
    - [at_the_top]: the next walker leaves all bits even and goes on into g.
    Not covered: a level that is still filling up (only its even visits are, by [die_level]), and what stands behind.

    coqc NearEnd.v (Coq 8.20.1, 10 s); near_end_check.py compares the tapes with model.py. *)
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.

(** ** The model.  [G g] is a gap of g blanks followed by a mark 1^6; [E] is the staircase end 0^6 1^12 0^2 1^4. *)
Inductive tok := G (g : Z) | E.
Definition M (n : Z) := (2 * 4 ^ (n + 1) - 5) / 3.               (* the largest value of a counter with n digits *)
Definition Z2 (n : Z) := 12 + (2 * 4 ^ (n + 1) - 32) / 3.
Definition low (n v : Z) := M n - v <= 4 ^ (n + 1) - 2.          (* v is a value: digits -1..2 (not asked by model.py) *)

(** A walker in a gap: trail blocks [ks] (oldest first), trail length T, value v, n digits, z blanks of the present
    gap left, and the tape behind that gap's mark. *)
Record cfg := Cfg { ks : list Z; T : Z; v : Z; n : Z; z : Z; tl : list tok }.

Inductive step : cfg -> cfg -> Prop :=
| s_inc k T v n z t I : 0 <= I -> z = 2 * I \/ z = 2 * I + 1 -> v + I <= M n -> low n (v + I) ->
    step (Cfg k T v n z t) (Cfg k (T + 2 * I) (v + I) n (z - 2 * I) t)
| s_even k T v n g t : v <= M n -> low (n + 1) (4 * v) ->
    step (Cfg k T v n 0 (G g :: t)) (Cfg k (T + 6) (4 * v) (n + 1) g t)
| s_evenE k T v n g t : v <= M n -> 4 * v + 3 <= M (n + 1) -> 11 <= g -> low (n + 4) (64 * (4 * v) + 196) ->
    step (Cfg k T v n 0 (E :: G g :: t)) (Cfg k (T + 6 + 35) (64 * (4 * v) + 196) (n + 4) (g - 11) t)
| s_odd k T v n g t K : 1 <= n -> v <= M n -> K = Z.min ((g - 4) / 2) (M (n + 1) - 4 * (v - 2)) ->
    (v mod 4 = 0 -> 3 * (v / 4) + 4 ^ n <> 1 /\ 6 * (v / 4) <> 4 ^ n + 2) ->
    (v mod 4 = 3 -> 6 * (v / 4) <> 4 ^ n - 4) ->
    2 * n + 5 <= K -> low (n + 1) (4 * (v - 2) + K) ->
    step (Cfg k T v n 1 (G g :: t)) (Cfg k (T + 11 + 2 * K) (4 * (v - 2) + K) (n + 1) (g - 4 - 2 * K) t)
| s_over k T v n z t c J : 2 <= n -> c = M n - v -> 0 <= c -> c < z / 2 -> z < 2 * c + Z2 n + 9 ->
    J = Z.min (z / 2 - c) (4 ^ n) -> 2 * n + 5 <= J -> (3 * J - 5 - 4 ^ n) mod 3 = 0 ->
    low (n - 1) ((3 * J - 5 - 4 ^ n) / 3) ->
    step (Cfg k T v n z t)
         (Cfg (k ++ [T + 2 * c - (4 * n - 1)]) (4 * n - 7 + 2 * J) ((3 * J - 5 - 4 ^ n) / 3) (n - 1) (z - 2 * (c + J)) t)
| s_overe k T v n z g t c J K V : 2 <= n -> c = M n - v -> 0 <= c -> c < z / 2 -> z < 2 * c + Z2 n + 9 ->
    z = 2 * (c + J) -> 5 <= J -> J < 2 * n + 5 -> J <= 4 ^ n -> K = 2 * n - 2 -> 2 * K <= g ->
    V = 12 * J - 20 + 3 * K - 4 ^ (n + 1) -> V mod 3 = 0 -> V / 3 <= M n -> low n (V / 3) ->
    step (Cfg k T v n z (G g :: t))
         (Cfg (k ++ [T + 2 * c - (4 * n - 1)]) (4 * n - 1 + 2 * J + 2 * K) (V / 3) n (g - 2 * K) t).

Inductive steps : cfg -> cfg -> Prop :=
| st_refl c : steps c c
| st_step a b c : step a b -> steps b c -> steps a c.
Lemma steps_trans a b c : steps a b -> steps b c -> steps a c.
Proof. induction 1; eauto using steps. Qed.
Lemma steps_one a b : step a b -> steps a b.
Proof. eauto using steps. Qed.

(** The staircase below 2*4^(i+2): gaps 2*4^k - 2 for k = i+1, ..., 2. *)
Fixpoint stairs (i : nat) : list tok :=
  match i with O => [] | S i' => G (2 * 4 ^ (Z.of_nat i' + 2) - 2) :: stairs i' end.
Definition gaps (l : list Z) := map G l.
(** first trail block minus 24, then the rest *)
Definition cut (l : list tok) := match l with G g :: t => G (g - 24) :: t | _ => l end.

(** One cycle: from restart tape to restart tape.  The walker dies when the gap is long enough for it to run down. *)
Inductive cycle : list tok -> list tok -> Prop :=
| cyc g t k T v n z t' c i : 32 <= g ->
    steps (Cfg [] 74 2116 5 (g - 32) t) (Cfg k T v n z t') ->
    c = M n - v -> 0 <= c -> 2 * c + Z2 n + 9 <= z -> n = Z.of_nat i + 1 -> 1 <= n ->
    46 <= hd 0 (k ++ [T + 2 * c - (4 * n - 1)]) ->
    cycle (G g :: t)
          (cut (gaps (k ++ [T + 2 * c - (4 * n - 1)]) ++ stairs i ++ E :: G (z - (2 * c + Z2 n + 9)) :: t')).

(** ** Powers of 4 *)
Lemma p4s a : 0 <= a -> 4 ^ (a + 1) = 4 * 4 ^ a.
Proof. intros. rewrite Z.pow_add_r by lia. lia. Qed.
Lemma p4pos a : 0 <= a -> 1 <= 4 ^ a.
Proof. intros. pose proof (Z.pow_pos_nonneg 4 a). lia. Qed.
Lemma p4mod a : 0 <= a -> exists q, 4 ^ a = 3 * q + 1.
Proof.
  intros H. pattern a. apply natlike_ind; [exists 0; reflexivity| |exact H].
  intros x Hx [q Hq]. exists (4 * q + 1). unfold Z.succ. rewrite p4s by lia. lia.
Qed.
Lemma p4lin a : 0 <= a -> 3 * a + 1 <= 4 ^ a.
Proof.
  intros H. pattern a. apply natlike_ind; [simpl; lia| |exact H].
  intros x Hx IH. unfold Z.succ. rewrite p4s by lia. lia.
Qed.
Lemma M_eq n : 0 <= n -> 3 * M n = 2 * 4 ^ (n + 1) - 5.
Proof. intros. unfold M. destruct (p4mod (n + 1)) as [q Hq]; [lia|]. rewrite Hq.
  replace (2 * (3 * q + 1) - 5) with ((2 * q - 1) * 3) by lia. rewrite Z.div_mul; lia. Qed.
Lemma Z2_eq n : 0 <= n -> 3 * Z2 n = 2 * 4 ^ (n + 1) + 4.
Proof. intros. unfold Z2. destruct (p4mod (n + 1)) as [q Hq]; [lia|]. rewrite Hq.
  replace (2 * (3 * q + 1) - 32) with ((2 * q - 10) * 3) by lia. rewrite Z.div_mul; lia. Qed.

(** The same steps in terms of w = M n - v, what the counter lacks to its maximum. *)
Definition At k T w n z t := Cfg k T (M n - w) n z t.
Lemma M_s n : 0 <= n -> M (n + 1) = 4 * M n + 5.
Proof. intros. pose proof (M_eq n). pose proof (M_eq (n + 1)). rewrite (p4s (n + 1)) in * by lia. lia. Qed.

Lemma steps_conv a b b' : steps a b -> b = b' -> steps a b'.
Proof. intros H <-. exact H. Qed.
Lemma step_conv a b b' : step a b -> b = b' -> steps a b'.
Proof. intros H <-. apply steps_one, H. Qed.
Ltac cfg_eq := unfold At; f_equal; try reflexivity; try lia; repeat (f_equal; try reflexivity; try lia).

(** a mark reached without overflow *)
Lemma mark_even k T w n g h t : 0 <= n -> 0 <= g -> g <= w -> w <= 4 ^ (n + 1) - 2 ->
  steps (At k T w n (2 * g) (G h :: t)) (At k (T + 2 * g + 6) (4 * (w - g) + 5) (n + 1) h t).
Proof.
  intros. unfold At. pose proof (M_s n). eapply st_step. { apply (s_inc _ _ _ _ _ _ g); unfold low; lia. }
  replace (2 * g - 2 * g) with 0 by lia.
  eapply step_conv; [apply s_even | cfg_eq]; unfold low; rewrite ?(p4s (n + 1)) by lia; lia.
Qed.
(** a mark reached with one overflow *)
Lemma mark_over k T w n g h t J : 2 <= n -> 0 <= w -> g = w + J -> 2 * n + 5 <= J -> J <= 4 ^ n ->
  steps (At k T w n (2 * g) (G h :: t))
        (At (k ++ [T + 2 * w - (4 * n - 1)]) (4 * n - 1 + 2 * J) (4 * (4 ^ n - J) + 5) n h t).
Proof.
  intros. unfold At. pose proof (M_eq n). pose proof (M_eq (n - 1)). pose proof (Z2_eq n). pose proof (p4s n).
  pose proof (M_s (n - 1)). replace (n - 1 + 1) with n in * by lia.
  assert (Hd : (3 * J - 5 - 4 ^ n) / 3 = M (n - 1) - (4 ^ n - J)).
  { replace (3 * J - 5 - 4 ^ n) with ((M (n - 1) - (4 ^ n - J)) * 3) by lia. apply Z.div_mul; lia. }
  assert (Hg : 2 * g / 2 = g) by (rewrite Z.mul_comm; apply Z.div_mul; lia).
  eapply st_step.
  { apply (s_over _ _ _ _ _ _ w J); rewrite ?Hg, ?Hd; try lia.
    - replace (3 * J - 5 - 4 ^ n) with ((M (n - 1) - (4 ^ n - J)) * 3) by lia. apply Z_mod_mult.
    - unfold low. replace (n - 1 + 1) with n by lia. lia. }
  rewrite Hd. replace (2 * g - 2 * (w + J)) with 0 by lia.
  eapply step_conv; [apply s_even | cfg_eq]; unfold low; replace (n - 1 + 1) with n by lia; lia.
Qed.

(** ** The staircase *)
Lemma stair_run i : forall k T w n g t, 0 <= n -> 16 * 4 ^ (Z.of_nat i + 2) <= 15 * w -> w <= 4 ^ (n + 1) - 2 -> 11 <= g ->
  exists Tf wf, steps (At k T w n (2 * (4 ^ (Z.of_nat i + 2) - 1)) (stairs i ++ E :: G g :: t))
                      (At k Tf wf (n + Z.of_nat i + 4) (g - 11) t)
    /\ 3 * Tf = 3 * T + 2 * 4 ^ (Z.of_nat i + 3) + 12 * Z.of_nat i + 85
    /\ 768 * 4 ^ Z.of_nat i - 27 <= wf /\ wf <= 4 ^ (n + Z.of_nat i + 5) - 2
    /\ 15 * wf = 256 * (4 ^ Z.of_nat i * (15 * w - 16 * 4 ^ (Z.of_nat i + 2) + 45) + 211) - 54165.
Proof.
  induction i as [|i IH]; intros k T w n g t Hn Hw Hl Hg.
  - change (Z.of_nat 0) with 0 in *. change (4 ^ (0 + 2)) with 16 in *. change (4 ^ (0 + 3)) with 64. change (4 ^ 0) with 1.
    rewrite ?Z.add_0_r in *.
    pose proof (M_s n Hn). pose proof (M_s (n + 1)). pose proof (M_s (n + 1 + 1)). pose proof (M_s (n + 1 + 1 + 1)).
    replace (n + 1 + 1 + 1 + 1) with (n + 4) in * by lia.
    pose proof (p4s (n + 1)). pose proof (p4s (n + 1 + 1)). pose proof (p4s (n + 1 + 1 + 1)). pose proof (p4s (n + 1 + 1 + 1 + 1)).
    replace (n + 1 + 1 + 1 + 1) with (n + 4) in * by lia.
    exists (T + 30 + 41), (64 * (4 * (w - 15) + 5) - 91). split; [|replace (n + 5) with (n + 4 + 1) by lia; lia].
    unfold At. eapply st_step. { apply (s_inc _ _ _ _ _ _ 15); unfold low; lia. }
    replace (2 * (16 - 1) - 2 * 15) with 0 by lia. cbn [stairs app].
    eapply step_conv; [apply s_evenE | cfg_eq]; unfold low; lia.
  - rewrite Nat2Z.inj_succ in *. unfold Z.succ in *.
    replace (Z.of_nat i + 1 + 2) with (Z.of_nat i + 2 + 1) in * by lia.
    replace (Z.of_nat i + 1 + 3) with (Z.of_nat i + 2 + 1 + 1) by lia.
    replace (Z.of_nat i + 3) with (Z.of_nat i + 2 + 1) in * by lia.
    pose proof (p4s (Z.of_nat i + 2)). pose proof (p4s (Z.of_nat i + 2 + 1)). pose proof (p4s (Z.of_nat i)).
    pose proof (p4pos (Z.of_nat i + 2)). pose proof (p4s (n + 1)).
    set (q := 4 ^ (Z.of_nat i + 2)) in *.
    destruct (IH k (T + 2 * (4 * q - 1) + 6) (4 * (w - (4 * q - 1)) + 5) (n + 1) g t) as (Tf & wf & Hs & HT & Hlo & Hhi & He); try lia.
    exists Tf, wf. split; [|split; [lia|split; [|split]]].
    + eapply steps_trans; [|eapply steps_conv; [exact Hs | cfg_eq]].
      cbn [stairs app]. replace (4 ^ (Z.of_nat i + 2 + 1)) with (4 * q) by lia.
      eapply steps_conv; [apply mark_even; lia | fold q; cfg_eq].
    + rewrite H1 by lia.                (* the lower bound improves with every gap *)
      assert (4 ^ Z.of_nat i * 180 <= 4 ^ Z.of_nat i * (15 * (4 * (w - (4 * q - 1)) + 5) - 16 * q + 45))
        by (apply Z.mul_le_mono_nonneg_l; [pose proof (p4pos (Z.of_nat i)); lia | lia]). lia.
    + replace (n + (Z.of_nat i + 1) + 5) with (n + 1 + Z.of_nat i + 5) by lia. exact Hhi.
    + rewrite He. replace (4 ^ (Z.of_nat i + 1)) with (4 * 4 ^ Z.of_nat i) by lia. nia.
Qed.

(** ** A group of marks.  Level with N digits; the gaps are 2*4^(N+1) + D(m), 5 D(m) = 6N - 10 + 9 (N+10) (-4)^m.
    [gz s N y c]: c gaps, the first with (N+10) 4^m = y, s = -1 for odd m and 1 for even m. *)
Fixpoint gz (s N y : Z) (c : nat) : list Z :=
  match c with O => [] | S c' => 2 * 4 ^ (N + 1) + (6 * N - 10 + s * (9 * y)) / 5 :: gz s N (16 * y) c' end.
Lemma p16s c : 16 ^ Z.of_nat (S c) = 16 * 16 ^ Z.of_nat c.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r; lia. Qed.
Lemma p16pos c : 1 <= 16 ^ Z.of_nat c.
Proof. pose proof (Z.pow_pos_nonneg 16 (Z.of_nat c)). lia. Qed.
Lemma gz_snoc s N c : forall y, gz s N y (S c) =
  gz s N y c ++ [2 * 4 ^ (N + 1) + (6 * N - 10 + s * (9 * (16 ^ Z.of_nat c * y))) / 5].
Proof.
  induction c as [|c IH]; intros y; [cbn [gz app]; change (16 ^ Z.of_nat 0) with 1; do 5 f_equal; lia|].
  change (gz s N y (S (S c))) with (2 * 4 ^ (N + 1) + (6 * N - 10 + s * (9 * y)) / 5 :: gz s N (16 * y) (S c)).
  rewrite IH. cbn [gz app]. rewrite p16s. do 2 f_equal. do 5 f_equal. lia.
Qed.
Lemma div5 a b : a = b * 5 -> a / 5 = b.
Proof. intros ->. apply Z.div_mul. lia. Qed.
Lemma Ginj a b l l' : G a :: l = G b :: l' -> a = b /\ l = l'.
Proof. intros [= -> ->]. auto. Qed.

(** Odd group: the walker has N + 1 digits, every mark costs one overflow, and the trail it leaves is the even group.
    u = 5r - N is (N+10) 4^m of the mark before. *)
Lemma odd_run N h t : 13 <= N -> forall c k r z t0,
  G z :: t0 = gaps (gz (-1) N (16 * (5 * r - N)) c) ++ G h :: t -> N <= 5 * r ->
  6 * (16 ^ Z.of_nat c * (5 * r - N)) <= 5 * 4 ^ (N + 1) - 11 * N - 25 ->
  exists r', 5 * r' - N = 16 ^ Z.of_nat c * (5 * r - N) /\
  steps (At k (2 * 4 ^ (N + 1) + 6 * N + 7 - 12 * r) (24 * r - 4 * N - 3) (N + 1) z t0)
        (At (k ++ gz 1 N (4 * (5 * r - N)) c) (2 * 4 ^ (N + 1) + 6 * N + 7 - 12 * r') (24 * r' - 4 * N - 3) (N + 1) h t).
Proof.
  intros HN. induction c as [|c IH]; intros k r z t0 Hl Hr Hu.
  - exists r. split; [change (16 ^ Z.of_nat 0) with 1; lia|]. cbn [gz gaps map app] in Hl |- *. apply Ginj in Hl as [-> ->]. rewrite app_nil_r. constructor.
  - cbn [gz gaps map app] in Hl. apply Ginj in Hl as [Hz Ht]. rewrite p16s in *. pose proof (p16pos c).
    assert (H16 : 16 * (5 * r - N) <= 16 * 16 ^ Z.of_nat c * (5 * r - N)) by nia.
    rewrite (div5 _ (30 * N - 2 - 144 * r)) in Hz by lia.
    assert (E1 : exists z1 t1, t0 = G z1 :: t1) by (rewrite Ht; destruct c; cbn; eauto).
    destruct E1 as (z1 & t1 & ->).
    destruct (IH (k ++ [2 * 4 ^ (N + 1) + (6 * N - 10 + 1 * (9 * (4 * (5 * r - N)))) / 5]) (16 * r - 3 * N) z1 t1)
      as (r' & Hr' & Hs).
    + replace (16 * (5 * (16 * r - 3 * N) - N)) with (16 * (16 * (5 * r - N))) by lia. exact Ht.
    + lia.
    + replace (5 * (16 * r - 3 * N) - N) with (16 * (5 * r - N)) by lia. lia.
    + exists r'. split; [rewrite Hr'; lia|].
      eapply steps_trans; [|eapply steps_conv; [exact Hs|]].
      * replace z with (2 * (4 ^ (N + 1) + 15 * N - 1 - 72 * r)) by lia.
        eapply steps_conv; [apply (mark_over _ _ _ _ _ _ _ (4 ^ (N + 1) + 19 * N + 2 - 96 * r)); lia|].
        rewrite (div5 _ (36 * r - 6 * N - 2)) by lia. cfg_eq.
      * cbn [gz]. rewrite <- app_assoc. cbn [app].
        replace (4 * (5 * (16 * r - 3 * N) - N)) with (16 * (4 * (5 * r - N))) by lia. reflexivity.
Qed.
(** Even group: the walker has N digits, and it leaves the odd group.  Here u = 5r + N. *)
Lemma even_run N h t : 13 <= N -> forall c k r z t0,
  G z :: t0 = gaps (gz 1 N (16 * (5 * r + N)) c) ++ G h :: t -> 0 <= r ->
  6 * (16 ^ Z.of_nat c * (5 * r + N)) <= 5 * 4 ^ N ->
  exists r', 5 * r' + N = 16 ^ Z.of_nat c * (5 * r + N) /\
  steps (At k (6 * N + 3 + 12 * r) (4 ^ (N + 1) - (24 * r + 4 * N + 3)) N z t0)
        (At (k ++ gz (-1) N (4 * (5 * r + N)) c) (6 * N + 3 + 12 * r') (4 ^ (N + 1) - (24 * r' + 4 * N + 3)) N h t).
Proof.
  intros HN. pose proof (p4s N ltac:(lia)). induction c as [|c IH]; intros k r z t0 Hl Hr Hu.
  - exists r. split; [change (16 ^ Z.of_nat 0) with 1; lia|]. cbn [gz gaps map app] in Hl |- *. apply Ginj in Hl as [-> ->]. rewrite app_nil_r. constructor.
  - cbn [gz gaps map app] in Hl. apply Ginj in Hl as [Hz Ht]. rewrite p16s in *. pose proof (p16pos c).
    assert (H16 : 16 * (5 * r + N) <= 16 * 16 ^ Z.of_nat c * (5 * r + N)) by nia.
    rewrite (div5 _ (30 * N - 2 + 144 * r)) in Hz by lia.
    assert (E1 : exists z1 t1, t0 = G z1 :: t1) by (rewrite Ht; destruct c; cbn; eauto).
    destruct E1 as (z1 & t1 & ->).
    destruct (IH (k ++ [2 * 4 ^ (N + 1) + (6 * N - 10 + -1 * (9 * (4 * (5 * r + N)))) / 5]) (16 * r + 3 * N) z1 t1)
      as (r' & Hr' & Hs).
    + replace (16 * (5 * (16 * r + 3 * N) + N)) with (16 * (16 * (5 * r + N))) by lia. exact Ht.
    + lia.
    + replace (5 * (16 * r + 3 * N) + N) with (16 * (5 * r + N)) by lia. lia.
    + exists r'. split; [rewrite Hr'; lia|].
      eapply steps_trans; [|eapply steps_conv; [exact Hs|]].
      * replace z with (2 * (4 ^ (N + 1) + 15 * N - 1 + 72 * r)) by lia.
        eapply steps_conv; [apply (mark_over _ _ _ _ _ _ _ (96 * r + 19 * N + 2)); lia|].
        rewrite (div5 _ (- 36 * r - 6 * N - 2)) by lia. cfg_eq.
      * cbn [gz]. rewrite <- app_assoc. cbn [app].
        replace (4 * (5 * (16 * r + 3 * N) + N)) with (16 * (4 * (5 * r + N))) by lia. reflexivity.
Qed.

Lemma p4big N : 13 <= N -> 1000 * N + 1000 <= 4 ^ N.
Proof.
  intros H. replace N with (13 + (N - 13)) by lia. assert (H1 : 0 <= N - 13) by lia. revert H1.
  generalize (N - 13). intros x Hx. pattern x. apply natlike_ind; [vm_compute; discriminate| |exact Hx].
  intros y Hy IH. unfold Z.succ. rewrite Z.add_assoc, p4s by lia. lia.
Qed.

(** ** One level.  A walker enters level N with trail T0, lack w0, N digits. *)
Definition odd_group N (h : nat) := gaps (gz (-1) N (4 * (N + 10)) (S h)) ++ stairs (Z.to_nat N - 1) ++ [E].
Definition even_group N (h : nat) := gaps (gz 1 N (16 * (N + 10)) h).
Definition entry N w0 := 13 <= N /\ (exists q, N = 2 * q + 1) /\ N <= w0 /\ w0 <= 4 ^ (N + 1) - 2.
(** the group is full: h + 1 odd marks *)
Definition full N (h : nat) := 6 * (16 ^ Z.of_nat h * (4 * (N + 10))) <= 5 * 4 ^ (N + 1) - 11 * N - 25
                            /\ 4 ^ (N + 1) <= 16 * (16 ^ Z.of_nat h * (4 * (N + 10))).

Lemma gz_head s N y c h t : exists z1 t1, G z1 :: t1 = gaps (gz s N y c) ++ G h :: t.
Proof. destruct c; cbn; eauto. Qed.
(** a first odd mark, reached with a full counter to come *)
Lemma mark_odd k T0 w0 N g t : 13 <= N -> 2 * w0 = N - 3 -> 4 * N + 18 <= g -> 1000 * N <= 4 ^ N ->
  steps (At k T0 w0 N 1 (G g :: t)) (At k (T0 + 4 * N + 25) 0 (N + 1) (g - 4 * N - 18) t).
Proof.
  intros HN Hw Hg Hb. pose proof (M_eq N) as HM. pose proof (M_s N) as HMs. pose proof (p4s N) as HP. pose proof (p4s (N + 1)).
  assert (HK : 2 * N + 7 = Z.min ((g - 4) / 2) (M (N + 1) - 4 * (M N - w0 - 2))).
  { assert (2 * N + 7 <= (g - 4) / 2) by (apply Z.div_le_lower_bound; lia). lia. }
  pose proof (Z.div_mod (M N - w0) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (M N - w0) 4 ltac:(lia)).
  unfold At. eapply step_conv; [apply (s_odd _ _ _ _ _ _ (2 * N + 7)); try exact HK; try (unfold low; lia) | cfg_eq].
  all: intros; try split; lia.
Qed.

Definition hide (P : Prop) := P.   (* keeps a nonlinear fact out of lia's sight *)
(** Through an odd level: it becomes even, and the walker comes out as the entry of level 2N + 3. *)
Lemma pass_level N h k T0 w0 g t : entry N w0 -> full N h -> 11 <= g ->
  exists T1 w1 r, steps (At k T0 w0 N (2 * w0 - N + 4) (odd_group N h ++ G g :: t))
      (At (k ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) h) T1 w1 (2 * N + 3) (g - 11) t)
  /\ entry (2 * N + 3) w1 /\ 5 * r - N = 16 ^ Z.of_nat h * (4 * (N + 10))
  /\ 3 * T1 = 8 * 4 ^ (N + 1) + 30 * N + 82 - 36 * r
  /\ 15 * w1 = 256 * (4 ^ (N - 2) * (15 * (24 * r - 4 * N - 3) - 16 * 4 ^ N + 45) + 211) - 54165.
Proof.
  intros (HN & [q Hq] & Hw0 & Hlow) [Hf1 Hf2] Hg.
  pose proof (M_eq N) as HM. pose proof (M_s N) as HMs. pose proof (p4s N) as HP. pose proof (p4lin N) as Hlin.
  pose proof (p4s (N + 1)) as HP1. pose proof (p4big N HN) as Hbig.
  assert (Hi : exists i, Z.to_nat N = S (S i) /\ Z.of_nat i = N - 2).
  { exists (Z.to_nat (N - 2)). split; lia. }
  destruct Hi as (i & Hi & Hzi).
  destruct (gz_head (-1) N (16 * (4 * (N + 10))) h (2 * (4 ^ (Z.of_nat i + 2) - 1)) (stairs i ++ E :: G g :: t)) as (z1 & t1 & Ht1).
  destruct (odd_run N (2 * (4 ^ (Z.of_nat i + 2) - 1)) (stairs i ++ E :: G g :: t) HN h (k ++ [T0 + 2 * w0 - N + 25]) (N + 8) z1 t1)
    as (r & Hr & Hs); [rewrite Ht1; do 4 f_equal; lia | lia | |].
  { replace (5 * (N + 8) - N) with (4 * (N + 10)) by lia. exact Hf1. }
  replace (5 * (N + 8) - N) with (4 * (N + 10)) in * by lia.
  destruct (stair_run i ((k ++ [T0 + 2 * w0 - N + 25]) ++ gz 1 N (4 * (4 * (N + 10))) h) (2 * 4 ^ (N + 1) + 6 * N + 7 - 12 * r)
     (24 * r - 4 * N - 3) (N + 1) g t) as (T1 & w1 & Hs2 & HT & Hlo & Hhi & Hw1); [lia | | lia | lia |].
  { replace (Z.of_nat i + 2) with N by lia. lia. }
  change (hide (15 * w1 = 256 * (4 ^ Z.of_nat i * (15 * (24 * r - 4 * N - 3) - 16 * 4 ^ (Z.of_nat i + 2) + 45) + 211) - 54165)) in Hw1.
  replace (N + 1 + Z.of_nat i + 4) with (2 * N + 3) in * by lia.
  replace (N + 1 + Z.of_nat i + 5) with (2 * N + 3 + 1) in * by lia.
  replace (Z.of_nat i + 3) with (N + 1) in * by lia.
  exists T1, w1, r. split; [|split; [|split; [exact Hr|split; [lia|]]]].
  3:{ unfold hide in Hw1. replace (Z.of_nat i + 2) with N in Hw1 by lia. rewrite Hzi in Hw1. exact Hw1. }
  2:{ pose proof (p4lin (Z.of_nat i)). split; [lia|]. split; [exists (N + 1); lia|]. split; [lia|exact Hhi]. }
  eapply steps_trans; [|eapply steps_trans; [exact Hs|eapply steps_conv; [exact Hs2|]]].
  2:{ rewrite <- app_assoc. cbn [app]. do 4 f_equal. replace (4 * (4 * (N + 10))) with (16 * (N + 10)) by lia. reflexivity. }
  unfold odd_group. replace (Z.to_nat N - 1)%nat with (S i) by lia.
  cbn [gz gaps map app stairs]. rewrite (div5 _ (- 6 * N - 74)) by lia.
  replace (2 * 4 ^ (Z.of_nat i + 2) - 2) with (2 * (4 ^ (Z.of_nat i + 2) - 1)) by lia.
  rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc. cbn [app]. unfold gaps in Ht1. rewrite <- Ht1.
  (* the lead gap, up to its last blank *)
  eapply st_step. { apply (s_inc _ _ _ _ _ _ (w0 - q + 1)); unfold low; lia. }
  replace (2 * w0 - N + 4 - 2 * (w0 - q + 1)) with 1 by lia.
  replace (M N - w0 + (w0 - q + 1)) with (M N - (q - 1)) by lia.
  eapply steps_trans; [apply (mark_odd _ _ (q - 1)); lia|].
  replace (2 * 4 ^ (N + 1) + (- 6 * N - 74) - 4 * N - 18) with (2 * (4 ^ (N + 1) - 5 * N - 46)) by lia.
  eapply steps_conv; [apply (mark_over _ _ _ _ _ _ _ (4 ^ (N + 1) - 5 * N - 46)); lia|]. cfg_eq.
Qed.

(** At an even level with S c marks (full or not) the walker dies in the next gap, and leaves an odd level. *)
Lemma die_level N c k T0 w0 g t : entry N w0 -> 6 * (16 ^ Z.of_nat (S c) * (N + 10)) <= 5 * 4 ^ N ->
  exists T1 w1 r, steps (At k T0 w0 N (2 * w0 + 2 * N + 28) (even_group N (S c) ++ G g :: t))
      (At (k ++ (T0 + 2 * w0 - 4 * N + 1) :: gz (-1) N (4 * (N + 10)) (S c)) T1 w1 N g t)
  /\ 5 * r + N = 16 ^ Z.of_nat (S c) * (N + 10) /\ T1 = 6 * N + 3 + 12 * r /\ w1 = 4 ^ (N + 1) - (24 * r + 4 * N + 3).
Proof.
  intros (HN & [q Hq] & Hw0 & Hlow) Hc.
  pose proof (M_eq N) as HM. pose proof (p4s N) as HP. pose proof (p4big N HN) as Hbig. pose proof (Z2_eq N) as HZ.
  destruct (gz_head 1 N (16 * (16 * (N + 10))) c g t) as (z1 & t1 & Ht1).
  destruct (even_run N g t HN c (k ++ [T0 + 2 * w0 - 4 * N + 1] ++ [2 * 4 ^ (N + 1) - 6 * N - 74]) (3 * N + 32) z1 t1)
    as (r & Hr & Hs); [rewrite Ht1; do 4 f_equal; lia | lia | |].
  { replace (5 * (3 * N + 32) + N) with (16 * (N + 10)) by lia. rewrite p16s in Hc. lia. }
  replace (5 * (3 * N + 32) + N) with (16 * (N + 10)) in * by lia.
  exists (6 * N + 3 + 12 * r), (4 ^ (N + 1) - (24 * r + 4 * N + 3)), r. split; [|split; [rewrite p16s; lia | split; reflexivity]].
  eapply steps_trans; [|eapply steps_conv; [exact Hs|]].
  2:{ rewrite <- !app_assoc. cbn [app gz]. rewrite (div5 _ (- 6 * N - 74)) by lia.
      replace (2 * 4 ^ (N + 1) + (- 6 * N - 74)) with (2 * 4 ^ (N + 1) - 6 * N - 74) by lia.
      replace (16 * (4 * (N + 10))) with (4 * (16 * (N + 10))) by lia. reflexivity. }
  unfold even_group. cbn [gz gaps map app]. rewrite (div5 _ (30 * N + 286)) by lia.
  unfold gaps in Ht1. rewrite <- Ht1.
  assert (Hd : (2 * w0 + 2 * N + 28) / 2 = w0 + N + 14)
    by (replace (2 * w0 + 2 * N + 28) with ((w0 + N + 14) * 2) by lia; apply Z.div_mul; lia).
  eapply st_step.
  { unfold At. apply (s_overe _ _ _ _ _ _ _ w0 (N + 14) (2 * N - 2) (3 * (M N - (4 ^ (N + 1) - 6 * N - 49)))); try lia.
    - rewrite Z.mul_comm. apply Z_mod_mult.
    - rewrite Z.mul_comm, Z.div_mul by lia. lia.
    - rewrite Z.mul_comm, Z.div_mul by lia. unfold low. lia. }
  rewrite (Z.mul_comm 3), Z.div_mul by lia.
  replace (2 * 4 ^ (N + 1) + (30 * N + 286) - 2 * (2 * N - 2)) with (2 * (4 ^ (N + 1) + 13 * N + 145)) by lia.
  eapply steps_conv; [apply (mark_over _ _ _ _ _ _ _ (19 * N + 194)); lia|].
  rewrite <- app_assoc. cfg_eq. cbn [app]. repeat (f_equal; try reflexivity; try lia).
Qed.

(** ** Full levels exist at every size: the threshold compares two powers of 2, so it is never close *)
Lemma full_exists N k : 4 <= k -> N + 3 = 2 ^ k -> exists h, full N h.
Proof.
  intros Hk HN. assert (H16 : 16 <= 2 ^ k) by (change 16 with (2 ^ 4); apply Z.pow_le_mono_r; lia).
  pose proof (p4big N ltac:(lia)) as Hbig. pose proof (p4s N ltac:(lia)) as HP.
  set (A := fun h => 16 ^ Z.of_nat h * (4 * 2 ^ k)).
  assert (Hcmp : forall h, 2 * A h <= 4 ^ (N + 1) \/ 4 ^ (N + 1) <= A h).
  { intros h. assert (HA : A h = 2 ^ (4 * Z.of_nat h + (2 + k))).
    { unfold A. rewrite !Z.pow_add_r, Z.pow_mul_r by lia. reflexivity. }
    assert (HB : 4 ^ (N + 1) = 2 ^ (2 * (N + 1))) by (rewrite Z.pow_mul_r by lia; reflexivity).
    rewrite HA, HB. clear HA HB A.
    destruct (Z_lt_le_dec (4 * Z.of_nat h + (2 + k)) (2 * (N + 1))) as [H|H]; [left|right; apply Z.pow_le_mono_r; lia].
    rewrite <- Z.pow_succ_r by lia. apply Z.pow_le_mono_r; lia. }
  assert (Hmax : forall m, 4 ^ (N + 1) <= A m -> exists h, 2 * A h <= 4 ^ (N + 1) /\ 4 ^ (N + 1) <= A (S h)).
  { induction m as [|m IH]; intros Hm.
    - unfold A in Hm. change (16 ^ Z.of_nat 0) with 1 in Hm. lia.
    - destruct (Hcmp m) as [H|H]; [exists m; auto | apply IH, H]. }
  destruct (Hmax (Z.to_nat (N + 1))) as (h & H1 & H2).
  { unfold A. rewrite Z2Nat.id by lia. pose proof (Z.pow_le_mono_l 4 16 (N + 1) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 16 (N + 1)). nia. }
  exists h. unfold full, A in *. rewrite p16s in H2. pose proof (p16pos h) as Hp.
  replace (N + 10) with (2 ^ k + 7) by lia. set (q := 16 ^ Z.of_nat h) in *. set (K := 2 ^ k) in *.
  assert (q * 16 <= q * K) by (apply Z.mul_le_mono_nonneg_l; lia). split; lia.
Qed.

(** ** All levels.  A level: digits N, h marks (h + 1 when odd), entry trail T0 and lack w0, and the drop d of the
    lead gap behind it whenever the level turns odd. *)
Record lev := Lev { lN : Z; lh : nat; lT : Z; lw : Z; ld : Z }.
Inductive levels : Z -> Z -> Z -> list lev -> Prop :=
| lv_nil N T0 w0 : levels N T0 w0 []
| lv_cons N T0 w0 h T1 w1 ls : entry N w0 -> full N (S h) -> entry (2 * N + 3) w1 ->
    (forall k g t, 11 <= g -> steps (At k T0 w0 N (2 * w0 - N + 4) (odd_group N (S h) ++ G g :: t))
       (At (k ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) (S h)) T1 w1 (2 * N + 3) (g - 11) t)) ->
    (forall k g t, exists T w, steps (At k T0 w0 N (2 * w0 + 2 * N + 28) (even_group N (S h) ++ G g :: t))
       (At (k ++ (T0 + 2 * w0 - 4 * N + 1) :: gz (-1) N (4 * (N + 10)) (S h)) T w N g t) /\ 0 <= w /\
       2 * w + Z2 N + 9 = T1 - 3 * (2 * N + 3) - 14 /\
       T + 2 * w - (4 * N - 1) = 2 * 4 ^ (N + 1) + (6 * N - 10 + -1 * (9 * (16 ^ Z.of_nat (S h) * (4 * (N + 10))))) / 5) ->
    levels (2 * N + 3) T1 w1 ls -> levels N T0 w0 (Lev N (S h) T0 w0 (T1 - 3 * (2 * N + 3) - 14) :: ls).

(** The tape: one bit per level (true = odd); a level below that is even lengthens the lead gap by d.  Behind the last
    level stands any gap g and any tape t. *)
Definition lead l (b : bool) := if b then 2 * lw l - lN l + 15 else 2 * lw l + 2 * lN l + 39.
Definition group l (b : bool) := if b then odd_group (lN l) (lh l) else even_group (lN l) (lh l).
Fixpoint tape (d : Z) (ls : list lev) (bs : list bool) (g : Z) (t : list tok) : list tok :=
  match ls, bs with
  | l :: ls, b :: bs => G (lead l b + d) :: group l b ++ tape (if b then 0 else ld l) ls bs g t
  | _, _ => G (g + d) :: t
  end.
Lemma tape_head N T0 w0 ls bs g t : levels N T0 w0 ls -> 11 <= g ->
  exists x t1, 11 <= x /\ forall d, tape d ls bs g t = G (x + d) :: t1.
Proof.
  intros H Hg. destruct H as [|N T0 w0 h T1 w1 ls He]; [exists g, t; auto|]. destruct bs as [|b bs]; [exists g, t; auto|].
  cbn [tape]. do 2 eexists. split; [|reflexivity]. destruct He as (? & _ & ? & _). destruct b; unfold lead; cbn [lN lw]; lia.
Qed.

Lemma level_exists N k T0 w0 : 4 <= k -> N + 3 = 2 ^ k -> entry N w0 ->
  exists h T1 w1, entry (2 * N + 3) w1 /\ forall ls, levels (2 * N + 3) T1 w1 ls -> levels N T0 w0 (Lev N (S h) T0 w0 (T1 - 3 * (2 * N + 3) - 14) :: ls).
Proof.
  intros Hk HN He. destruct (full_exists N k Hk HN) as ([|h] & Hf); pose proof He as (H13 & _).
  { pose proof (p4big N H13). pose proof (p4s N). destruct Hf as [_ Hf]. change (16 ^ Z.of_nat 0) with 1 in Hf. lia. }
  destruct (pass_level N (S h) [] T0 w0 11 [] He Hf ltac:(lia)) as (T1 & w1 & r & _ & He1 & Hr & HT & Hw).
  exists h, T1, w1. split; [exact He1|]. intros ls Hl. apply (lv_cons _ _ _ _ _ w1); auto.
  - intros k0 g t Hg. destruct (pass_level N (S h) k0 T0 w0 g t He Hf Hg) as (T1' & w1' & r' & Hs & _ & Hr' & HT' & Hw').
    assert (r' = r) by lia. subst r'. assert (T1' = T1) by (clear Hw Hw'; lia). subst T1'.
    assert (w1' = w1) by (rewrite <- Hw' in Hw; clear - Hw; lia). subst w1'. exact Hs.
  - clear Hw. intros k0 g t. pose proof (p4s N). pose proof (p4big N H13).
    assert (Hc : 6 * (16 ^ Z.of_nat (S h) * (N + 10)) <= 5 * 4 ^ N) by (destruct Hf; lia).
    destruct (die_level N h k0 T0 w0 g t He Hc) as (T & w & r' & Hs & Hr' & -> & ->).
    do 2 eexists. split; [exact Hs|]. pose proof (Z2_eq N). pose proof (p16pos (S h)).
    set (q := 16 ^ Z.of_nat (S h)) in *. assert (0 <= q * (N + 10)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (r = 4 * r' + N) by lia.
    split; [|split]; [lia|lia|]. rewrite (div5 _ (- 36 * r' - 6 * N - 2)) by lia. lia.
Qed.
(** any number of full levels stands on the first one *)
Lemma levels_exist m : forall N k T0 w0, 4 <= k -> N + 3 = 2 ^ k -> entry N w0 ->
  exists ls, levels N T0 w0 ls /\ length ls = m.
Proof.
  induction m as [|m IH]; intros N k T0 w0 Hk HN He; [exists []; split; [constructor|reflexivity]|].
  destruct (level_exists N k T0 w0 Hk HN He) as (h & T1 & w1 & He1 & Hl).
  destruct (IH (2 * N + 3) (k + 1) T1 w1) as (ls & Hls & Hm); [lia | rewrite Z.pow_add_r by lia; lia | exact He1 |].
  eexists. split; [exact (Hl _ Hls) | cbn; lia].
Qed.

(** ** The binary counter *)
Fixpoint inc (bs : list bool) := match bs with [] => [] | true :: bs => false :: inc bs | false :: bs => true :: bs end.
Lemma gaps_app a b : gaps (a ++ b) = gaps a ++ gaps b.
Proof. apply map_app. Qed.

(** A walker that enters the levels passes the odd ones, turns them even, dies at the first even one and turns it odd. *)
Lemma walk_die N T0 w0 ls : levels N T0 w0 ls -> forall bs k g t x t1,
  length bs = length ls -> In false bs -> 11 <= g -> tape 0 ls bs g t = G x :: t1 ->
  exists k' T w n i z t', steps (At k T0 w0 N (x - 11) t1) (At k' T w n z t') /\ n = Z.of_nat i + 1 /\ 1 <= n /\ 0 <= w /\
    2 * w + Z2 n + 9 <= z /\
    gaps (k' ++ [T + 2 * w - (4 * n - 1)]) ++ stairs i ++ E :: G (z - (2 * w + Z2 n + 9)) :: t'
      = gaps k ++ tape (T0 - 3 * N - 14) ls (inc bs) g t.
Proof.
  induction 1 as [|N T0 w0 h T1 w1 ls He Hf He1 Hpass Hdie Hl IH]; intros bs k g t x t1 Hlen Hin Hg Hx.
  { destruct bs; [destruct Hin|discriminate]. }
  destruct bs as [|b bs]; [discriminate|].
  pose proof He as (H13 & _). cbn [tape] in Hx. apply Ginj in Hx as [Hx Ht1].
  destruct (tape_head _ _ _ _ bs g t Hl Hg) as (x' & t' & H5 & Hd).
  pose proof (Hd 0) as Ht. rewrite Z.add_0_r in Ht.
  destruct b.
  - destruct (IH bs (k ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) (S h)) g t x' t') as (k' & T & w & n & i & z & t2 & Hs & Hn & H1 & Hw & Hz & Heq);
      [cbn in Hlen; lia | destruct Hin; [discriminate|assumption] | exact Hg | exact Ht |].
    exists k', T, w, n, i, z, t2. split; [|do 4 (split; [assumption|]); rewrite Heq].
    + eapply steps_trans; [|exact Hs]. unfold group, lead in *. cbn [lN lw lh] in *.
      rewrite <- Ht1, Ht. replace (x - 11) with (2 * w0 - N + 4) by lia. apply Hpass, H5.
    + rewrite gaps_app, <- app_assoc. cbn [inc tape]. unfold group, lead. cbn [lN lw lh ld].
      f_equal. cbn [gaps map app]. f_equal. f_equal. lia.
  - destruct (Hdie k (x' + (T1 - 3 * (2 * N + 3) - 14)) t') as (T & w & Hs & Hw & Hz & HT).
    pose proof (Z2_eq N). pose proof (p4pos (N + 1)).
    exists (k ++ (T0 + 2 * w0 - 4 * N + 1) :: gz (-1) N (4 * (N + 10)) (S h)), T, w, N, (Z.to_nat N - 1)%nat, (x' + (T1 - 3 * (2 * N + 3) - 14)), t'.
    split; [|split; [lia|split; [lia|split; [lia|split; [lia|]]]]].
    + unfold group, lead in *. cbn [lN lw lh ld] in *. rewrite <- Ht1, Hd.
      replace (x - 11) with (2 * w0 + 2 * N + 28) by lia. exact Hs.
    + cbn [inc tape]. unfold group, lead, odd_group. cbn [lN lw lh ld]. rewrite Ht, (gz_snoc (-1) N (S h)), HT, Hz.
      replace (x' + (T1 - 3 * (2 * N + 3) - 14) - (T1 - 3 * (2 * N + 3) - 14)) with x' by lia.
      rewrite !gaps_app. unfold gaps. cbn [map app]. rewrite <- !app_assoc. cbn [app]. f_equal.
      replace (T0 + 2 * w0 - 4 * N + 1) with (2 * w0 - N + 15 + (T0 - 3 * N - 14)) by lia. f_equal.
Qed.

(** With all levels odd it leaves them all even, and goes on into whatever stands behind as an [entry] of the next size. *)
Lemma walk_out N T0 w0 ls : levels N T0 w0 ls -> entry N w0 -> forall k g t x t1,
  11 <= g -> tape 0 ls (map (fun _ => true) ls) g t = G x :: t1 ->
  exists k' N' T1 w1, steps (At k T0 w0 N (x - 11) t1) (At (k ++ k') T1 w1 N' (g - 11) t) /\ entry N' w1 /\
    N' + 3 = 2 ^ Z.of_nat (length ls) * (N + 3) /\
    gaps k' ++ G (g + (T1 - 3 * N' - 14)) :: t = tape (T0 - 3 * N - 14) ls (map (fun _ => false) ls) g t.
Proof.
  induction 1 as [|N T0 w0 h T1 w1 ls He Hf He1 Hpass Hdie Hl IH]; intros He0 k g t x t1 Hg Hx.
  - cbn [tape map] in Hx. apply Ginj in Hx as [<- <-]. exists [], N, T0, w0. replace (g + 0 - 11) with (g - 11) by lia.
    rewrite app_nil_r. split; [constructor|]. split; [assumption|]. split; [change (2 ^ Z.of_nat (length (@nil lev))) with 1; lia | reflexivity].
  - cbn [tape map] in Hx. apply Ginj in Hx as [Hx Ht1].
    destruct (tape_head _ _ _ _ (map (fun _ => true) ls) g t Hl Hg) as (x' & t' & H5 & Hd).
    pose proof (Hd 0) as Ht. rewrite Z.add_0_r in Ht.
    destruct (IH He1 (k ++ (T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) (S h)) g t x' t' Hg Ht) as (k' & N' & T & w & Hs & Hen & HN & Heq).
    exists ((T0 + 2 * w0 - N + 25) :: gz 1 N (16 * (N + 10)) (S h) ++ k'), N', T, w. split; [|split; [exact Hen|split]].
    + rewrite <- app_assoc in Hs. cbn [app] in Hs. eapply steps_trans; [|exact Hs]. unfold group, lead in *. cbn [lN lw lh] in *.
      rewrite <- Ht1, Ht. replace (x - 11) with (2 * w0 - N + 4) by lia. apply Hpass, H5.
    + rewrite HN. cbn [length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
    + cbn [tape map]. unfold group, lead. cbn [lN lw lh ld]. rewrite <- Heq. unfold gaps, even_group, gaps.
      cbn [map app]. rewrite map_app, <- app_assoc. f_equal. f_equal. lia.
Qed.

(** ** The part in front of level 0 is one more bit *)
Definition front (b : bool) := if b then gaps [1257; 8088; 6468] ++ stairs 4 ++ [E] else gaps [1296; 8628].
Definition near ls (b : bool) (bs : list bool) g t := front b ++ tape (if b then 0 else 8631) ls bs g t.
Definition start := levels 13 8684 57667301.

Lemma step_to a b b' c : step a b -> b = b' -> steps b' c -> steps a c.
Proof. intros H <-. apply st_step, H. Qed.
Ltac num := try reflexivity; try (unfold low; vm_compute; intuition discriminate); try lia.
Tactic Notation "to" uconstr(r) constr(k) constr(T) constr(v) constr(n) constr(z) :=
  eapply (step_to _ _ (Cfg k T v n z _)); [apply r; num | num |].

Lemma front_even ls bs g t : start ls -> 11 <= g -> cycle (near ls false bs g t) (near ls true bs g t).
Proof.
  intros Hl Hg. destruct (tape_head _ _ _ _ bs g t Hl Hg) as (x & t1 & H5 & Hd).
  unfold near. rewrite !Hd, Z.add_0_r. unfold front, gaps. cbn [map app].
  assert (Hs : steps (Cfg [] 74 2116 5 (1296 - 32) (G 8628 :: G (x + 8631) :: t1)) (Cfg [1281; 8088] 597 (-216) 5 (x + 8631) t1)).
  { change (1296 - 32) with 1264.
    to (s_over _ _ _ _ _ _ 613 19) [1281] 51 (-324) 4 (0).
    to (s_even _ _ _ _ 8628) [1281] 57 (-1296) 5 (8628).
    to (s_over _ _ _ _ _ _ 4025 289) [1281; 8088] 591 (-54) 4 (0).
    to (s_even _ _ _ _ (x + 8631)) [1281; 8088] 597 (-216) 5 (x + 8631).
    constructor. }
  pose proof (cyc 1296 _ _ _ _ _ _ _ 2945 4 ltac:(lia) Hs eq_refl ltac:(lia)) as H.
  change (Z2 5) with 2732 in H. specialize (H ltac:(lia) eq_refl ltac:(lia) ltac:(cbn; lia)).
  replace (x + 8631 - (2 * 2945 + 2732 + 9)) with x in H by lia. exact H.
Qed.

Lemma front_odd x t : 11 <= x ->
  steps (Cfg [] 74 2116 5 (1257 - 32) (List.tl (gaps [1257; 8088; 6468] ++ stairs 4 ++ [E]) ++ G x :: t))
        (At [1320; 8628] 8684 57667301 13 (x - 11) t).
Proof.
  intros H5. unfold At. change (M 13 - 57667301) with 121289668. change (1257 - 32) with 1225. cbn [gaps map app List.tl].
  replace (stairs 4) with [G 2046; G 510; G 126; G 30] by reflexivity. cbn [app].
  to (s_inc _ _ _ _ _ _ 612) (@nil Z) 1298 (2728) 5 (1).
  to (s_odd _ _ _ _ 8088 _ 17) (@nil Z) 1343 (10921) 6 (8050).
  to (s_over _ _ _ _ _ _ 0 4025) [1320] 8067 (2658) 5 (0).
  to (s_even _ _ _ _ 6468) [1320] 8073 (10632) 6 (6468).
  to (s_over _ _ _ _ _ _ 289 2945) [1320; 8628] 5907 (1578) 5 (0).
  to (s_even _ _ _ _ 2046) [1320; 8628] 5913 (6312) 6 (2046).
  to (s_inc _ _ _ _ _ _ 1023) [1320; 8628] 7959 (7335) 6 (0).
  to (s_even _ _ _ _ 510) [1320; 8628] 7965 (29340) 7 (510).
  to (s_inc _ _ _ _ _ _ 255) [1320; 8628] 8475 (29595) 7 (0).
  to (s_even _ _ _ _ 126) [1320; 8628] 8481 (118380) 8 (126).
  to (s_inc _ _ _ _ _ _ 63) [1320; 8628] 8607 (118443) 8 (0).
  to (s_even _ _ _ _ 30) [1320; 8628] 8613 (473772) 9 (30).
  to (s_inc _ _ _ _ _ _ 15) [1320; 8628] 8643 (473787) 9 (0).
  to (s_evenE _ _ _ _ x) [1320; 8628] 8684 (121289668) 13 (x - 11).
  constructor.
Qed.

(** ** The theorem.  Bits of a tape: the front part first, then one per level. *)
Definition tape_of ls (bits : list bool) g t := match bits with b :: bs => near ls b bs g t | [] => [] end.

(** One restart adds 1 to the bits, whatever stands behind the last level. *)
Theorem restart_adds_one ls bits g t : start ls -> length bits = S (length ls) -> In false bits -> 11 <= g ->
  cycle (tape_of ls bits g t) (tape_of ls (inc bits) g t).
Proof.
  intros Hl Hlen Hin Hg. destruct bits as [|[|] bs]; [discriminate| |apply front_even; assumption].
  cbn [tape_of inc]. destruct (tape_head _ _ _ _ bs g t Hl Hg) as (x & t1 & H5 & Hd).
  pose proof (Hd 0) as Ht. rewrite Z.add_0_r in Ht. injection Hlen as Hlen.
  destruct (walk_die _ _ _ _ Hl bs [1320; 8628] g t x t1 Hlen) as (k & T & w & n & i & z & t2 & Hs & Hn & H1 & Hw & Hz & Heq);
    [destruct Hin; [discriminate|assumption] | exact Hg | exact Ht |].
  change (8684 - 3 * 13 - 14) with 8631 in Heq.
  assert (Hs' := steps_trans _ _ _ (front_odd x t1 H5) Hs). unfold At at 1 in Hs'.
  assert (Hh : hd 0 (k ++ [T + 2 * w - (4 * n - 1)]) = 1320).
  { destruct k; cbn [app gaps map] in Heq; apply Ginj in Heq as [Heq _]; exact Heq. }
  pose proof (cyc 1257 _ _ _ _ _ _ _ w i ltac:(lia) Hs' ltac:(lia) Hw Hz Hn H1 ltac:(lia)) as H.
  rewrite Heq in H. unfold near. rewrite Ht. exact H.
Qed.

(** From all bits even to all bits odd in 2^L - 1 restarts, L = 1 + the number of levels. *)
Inductive cycles : nat -> list tok -> list tok -> Prop :=
| cs_0 a : cycles 0 a a
| cs_S m a b c : cycle a b -> cycles m b c -> cycles (S m) a c.
Lemma cycles_trans m m' a b c : cycles m a b -> cycles m' b c -> cycles (m + m') a c.
Proof. induction 1; cbn; eauto using cycles. Qed.
Lemma climb L : forall c (P : list bool -> list tok),
  (forall bs, length bs = L -> In false bs -> cycles c (P bs) (P (inc bs))) ->
  cycles (c * (2 ^ L - 1)) (P (repeat false L)) (P (repeat true L)).
Proof.
  induction L as [|L IH]; intros c P H; cbn [repeat].
  - rewrite Nat.mul_0_r. constructor.
  - replace (c * (2 ^ S L - 1))%nat with ((c + c) * (2 ^ L - 1) + c)%nat
      by (cbn [Nat.pow]; pose proof (Nat.pow_nonzero 2 L); nia).
    eapply cycles_trans.
    + apply (IH (c + c)%nat (fun bs => P (false :: bs))). intros bs Hb Hin.
      eapply cycles_trans; [apply (H (false :: bs)) | apply (H (true :: bs))]; cbn; auto.
    + apply (H (false :: repeat true L)); cbn; auto. rewrite repeat_length. reflexivity.
Qed.

(** The near-end law: for any number m of levels there is a tape with m full levels on which the walkers count in
    binary from 0 to the top, one restart for each step, and none of them reaches what stands behind (g, t). *)
Theorem near_end_law m : exists ls, length ls = m /\ start ls /\ forall g t, 11 <= g ->
  cycles (2 ^ S m - 1) (tape_of ls (repeat false (S m)) g t) (tape_of ls (repeat true (S m)) g t).
Proof.
  destruct (levels_exist m 13 4 8684 57667301) as (ls & Hl & Hm); [lia | reflexivity | |].
  { split; [lia|]. split; [exists 6; reflexivity|]. split; [lia|]. vm_compute. discriminate. }
  exists ls. split; [exact Hm|]. split; [exact Hl|]. intros g t Hg.
  rewrite <- (Nat.mul_1_l (2 ^ S m - 1)). apply (climb (S m) 1 (fun bs => tape_of ls bs g t)). intros bs Hb Hin.
  econstructor; [|constructor]. apply restart_adds_one; auto. rewrite Hb, Hm. reflexivity.
Qed.
Lemma repeat_map (b : bool) (ls : list lev) : repeat b (length ls) = map (fun _ => b) ls.
Proof. induction ls as [|a l IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
(** At the top the next walker leaves all bits even and enters what stands behind with 2^(m+4) - 3 digits. *)
Theorem at_the_top ls g t : start ls -> 11 <= g ->
  exists t0 k N T1 w1, tape_of ls (repeat true (S (length ls))) g t = G 1257 :: t0 /\
    steps (Cfg [] 74 2116 5 (1257 - 32) t0) (At k T1 w1 N (g - 11) t) /\ entry N w1 /\ N + 3 = 2 ^ (Z.of_nat (length ls) + 4) /\
    cut (gaps k) ++ G (g + (T1 - 3 * N - 14)) :: t = tape_of ls (repeat false (S (length ls))) g t.
Proof.
  intros Hl Hg.
  destruct (tape_head _ _ _ _ (map (fun _ => true) ls) g t Hl Hg) as (x & t1 & H5 & Hd).
  pose proof (Hd 0) as Ht. rewrite Z.add_0_r in Ht.
  assert (He : entry 13 57667301).
  { split; [lia|]. split; [exists 6; reflexivity|]. split; [lia|]. vm_compute. discriminate. }
  destruct (walk_out _ _ _ _ Hl He [1320; 8628] g t x t1 Hg Ht) as (k & N & T1 & w1 & Hs & He1 & HN & Heq).
  change (8684 - 3 * 13 - 14) with 8631 in Heq.
  cbn [repeat tape_of]. rewrite !repeat_map. unfold near. rewrite Ht.
  do 5 eexists. split; [reflexivity|]. split; [eapply steps_trans; [exact (front_odd x t1 H5)|exact Hs]|].
  split; [exact He1|]. split; [rewrite HN, Z.pow_add_r by lia; lia|].
  unfold front, gaps in *. cbn [map cut app]. rewrite Heq. reflexivity.
Qed.
Print Assumptions near_end_law.
Print Assumptions at_the_top.
