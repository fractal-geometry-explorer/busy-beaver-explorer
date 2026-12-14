(* The steady level law of the lone-top counter 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA, on Round.Run.
   Notation: after an overflow at counter length a+2 the counter has a+1 digits and deficit u, i.e.
   Y a u v: 3v = 2 4^(a+2) - 5 - 3u  (v = M(a+1) - u with M(k) = (2 4^(k+1) - 5)/3).
   step: the marker 1^6 and a gap of 2(4u+5) + 2(4^(a+2) - u') zeros take the counter through exactly one more
   overflow at length a+2, to deficit u'; the pushed trail block is 2 4^(a+2) + 6u + 10 (blk), whatever u' is.
   chain: a list of such steps.
   The law (thread "Finish the lone-top counter proof", 14 Dec 2026): at a level with A size n, an A round runs
   through u_1, u_2, ... with u_1 = 10n + 51, u_(i+1) = 16u_i + 27 - 6n (uA), a B round (size n-1) through the
   deficits 4^(n-1) - J_i with 4J_i = u_i - 2n + 9 (jB). a_gap / b_gap: the gap the A round reads between two
   overflows is the block the B round pushed there, and vice versa; so each round reproduces the other's input,
   and a_run / b_run are Runs as long as u_i + 2n + 5 <= 4^n. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr
  OddX OddX2 Climb MarkX Bridge GapStep Middle LeadDesc Overflow TailC RoundEnd Round.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module LevelLaw.
Import Round.

Definition Y a (u : nat) (v : Z) : Prop := (3 * v = 2 * 4 ^ Z.of_nat (S (S a)) - 5 - 3 * Z.of_nat u)%Z.

Lemma pow_nat a: Z.of_nat (4 ^ a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite Nat2Z.inj_pow. reflexivity. Qed.

Lemma Y_ex a u: u <= 4 ^ S (S a) -> exists v, Y a u v.
Proof.
  intros H. unfold Y. exists ((2 * 4 ^ Z.of_nat (S (S a)) - 5 - 3 * Z.of_nat u) / 3)%Z.
  rewrite <- Z_div_exact_full_2; [reflexivity | lia |].
  replace (2 * 4 ^ Z.of_nat (S (S a)) - 5 - 3 * Z.of_nat u)%Z
    with (2 * (4 ^ Z.of_nat (S (S a)) - 1) + (- 1 - Z.of_nat u) * 3)%Z by lia.
  rewrite Z_mod_plus_full.
  assert (Hm: forall k, ((4 ^ Z.of_nat k - 1) mod 3 = 0)%Z).
  { induction k as [|k IH]; [reflexivity|].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (4 * 4 ^ Z.of_nat k - 1)%Z with ((4 ^ Z.of_nat k - 1) + 4 ^ Z.of_nat k * 3)%Z by lia.
    rewrite Z_mod_plus_full. exact IH. }
  rewrite Z.mul_mod, Hm by lia. reflexivity.
Qed.

Definition gap a u u' : list Sym := [1;1;1;1;1;1] ++ [0]^^(2 * (4 * u + 5)) ++ [0]^^(2 * (4 ^ S (S a) - u')).

Lemma step ks T v n seg ks1 T1 v1 a u u':
  Run ks T v n seg ks1 T1 v1 (S a) -> Y a u v1 -> u <= 4 ^ S (S a) -> 2 * a + 9 + u' <= 4 ^ S (S a) ->
  forall v2, Y a u' v2 ->
  Run ks T v n (seg ++ gap a u u') ((T1 + 6 + 2 * (4 * u + 5) - (4 * a + 7)) :: ks1)
    (4 * a + 1 + 2 * (4 ^ S (S a) - u')) v2 (S a).
Proof.
  intros Hr Hy Hu HI v2 Hy2. unfold Y, gap in *.
  pose proof (pow_nat (S (S a))) as Hp.
  assert (Hq: (4 ^ Z.of_nat (S (S (S a))) = 4 * 4 ^ Z.of_nat (S (S a)))%Z)
    by (rewrite (Nat2Z.inj_succ (S (S a))), Z.pow_succ_r by lia; lia).
  assert (He: Run ks T v n (seg ++ [1;1;1;1;1;1]) ks1 (T1 + 6) (4 * v1)%Z (S (S a))).
  { apply R_even; [exact Hr | unfold cap; lia]. }
  rewrite app_assoc.
  replace (T1 + 6 + 2 * (4 * u + 5) - (4 * a + 7)) with ((T1 + 6) + 2 * (4 * u + 5) - (4 * a + 7)) by lia.
  apply (R_over ks T v n (seg ++ [1;1;1;1;1;1]) ks1 (T1 + 6) (4 * v1)%Z a (4 * u + 5) (4 ^ S (S a) - u') v2 He).
  - rewrite Hq, Nat2Z.inj_add, Nat2Z.inj_mul. lia.
  - lia.
  - lia.
  - rewrite Nat2Z.inj_sub, Hp by lia. lia.
Qed.

Lemma blk a u: u <= 4 ^ S (S a) ->
  4 * a + 1 + 2 * (4 ^ S (S a) - u) + 6 + 2 * (4 * u + 5) - (4 * a + 7) = 2 * 4 ^ S (S a) + 6 * u + 10.
Proof. lia. Qed.

(* a chain of steps through the deficits u :: us; pushes one block 2 4^(a+2) + 6u + 10 per step *)
Fixpoint segs a (u : nat) (us : list nat) : list Sym :=
  match us with [] => [] | u' :: us' => gap a u u' ++ segs a u' us' end.
Fixpoint blks a (u : nat) (us : list nat) : list nat :=
  match us with [] => [] | u' :: us' => blks a u' us' ++ [2 * 4 ^ S (S a) + 6 * u + 10] end.
Fixpoint last' (u : nat) (us : list nat) : nat := match us with [] => u | u' :: us' => last' u' us' end.

Lemma chain a us: forall ks T v n seg ks1 v1 u,
  Run ks T v n seg ks1 (4 * a + 1 + 2 * (4 ^ S (S a) - u)) v1 (S a) -> Y a u v1 ->
  Forall (fun w => 2 * a + 9 + w <= 4 ^ S (S a)) (u :: us) ->
  exists v2, Y a (last' u us) v2 /\
  Run ks T v n (seg ++ segs a u us) (blks a u us ++ ks1) (4 * a + 1 + 2 * (4 ^ S (S a) - last' u us)) v2 (S a).
Proof.
  induction us as [|u' us IH]; intros ks T v n seg ks1 v1 u Hr Hy Hall.
  - exists v1. cbn. rewrite app_nil_r. auto.
  - inversion Hall as [|? ? Hu Hall']; subst. inversion Hall' as [|? ? Hu' _]; subst.
    destruct (Y_ex a u') as [v2 Hy2]; [lia|].
    pose proof (step _ _ _ _ _ _ _ _ a u u' Hr Hy ltac:(lia) Hu' v2 Hy2) as Hs.
    rewrite blk in Hs by lia.
    destruct (IH _ _ _ _ _ _ _ u' Hs Hy2 Hall') as [v3 [Hy3 Hr3]].
    exists v3. split; [exact Hy3|]. cbn [segs blks last'].
    rewrite app_assoc, <- app_assoc with (l := blks a u' us). exact Hr3.
Qed.

(* the law *)
Fixpoint uA (n i : nat) : nat := match i with O => 10 * n + 51 | S i => 16 * uA n i + 27 - 6 * n end.
Definition jB (n i : nat) : nat := (uA n i + 9 - 2 * n) / 4.

Lemma uA_big n i: 6 * n <= uA n i.
Proof. induction i; cbn; lia. Qed.
Lemma jB_spec n i: 4 * jB n i = uA n i + 9 - 2 * n.
Proof.
  unfold jB. destruct i as [|i]; cbn [uA].
  - replace (10 * n + 51 + 9 - 2 * n) with ((2 * n + 15) * 4) by lia. rewrite Nat.div_mul by lia. lia.
  - pose proof (uA_big n i).
    replace (16 * uA n i + 27 - 6 * n + 9 - 2 * n) with ((4 * uA n i + 9 - 2 * n) * 4) by lia.
    rewrite Nat.div_mul by lia. lia.
Qed.
Lemma jB_first n: jB n 0 = 2 * n + 15.
Proof. pose proof (jB_spec n 0). cbn [uA] in H. lia. Qed.
Lemma uA_succ n i: uA n (S i) = 4 * uA n i + 3 * jB n (S i).
Proof. pose proof (jB_spec n (S i)). pose proof (uA_big n i). cbn [uA] in *. lia. Qed.

(* the A round (size n = a+2) reads, between its overflows i and i+1, the gap 2 4^n - 6 J_(i+1) + 10 that the
   B round pushed there (B's block for deficit 4^(n-1) - J_(i+1), at size a+1), and splits it as gap a u_i u_(i+1) *)
Lemma a_gap a i: uA (S (S a)) (S i) <= 4 ^ S (S a) ->
  2 * (4 * uA (S (S a)) i + 5) + 2 * (4 ^ S (S a) - uA (S (S a)) (S i)) + 6 * jB (S (S a)) (S i)
  = 2 * 4 ^ S (S a) + 10.
Proof. intros H. rewrite (uA_succ _ i) in *. lia. Qed.

(* the B round (size a+1, deficits w_i = 4^(a+1) - J_i) reads, between its overflows i and i+1, the block
   2 4^(a+2) + 6 u_i + 10 that the A round pushed there, and splits it as gap (a-1) w_i w_(i+1)
   (written for a = S b: B size b+2) *)
Lemma b_gap b i: jB (S (S (S b))) (S i) <= 4 ^ S (S b) -> jB (S (S (S b))) i <= 4 ^ S (S b) ->
  2 * (4 * (4 ^ S (S b) - jB (S (S (S b))) i) + 5) + 2 * (4 ^ S (S b) - (4 ^ S (S b) - jB (S (S (S b))) (S i)))
  = 2 * 4 ^ S (S (S b)) + 6 * uA (S (S (S b))) i + 10.
Proof.
  intros H1 H0. pose proof (jB_spec (S (S (S b))) i). pose proof (jB_spec (S (S (S b))) (S i)).
  pose proof (uA_big (S (S (S b))) i). cbn [uA] in *. cbn [Nat.pow] in *. lia.
Qed.

(* the first overflows: the B round's first J is 2n_B + 17 (n_B = n - 1) and the A round's first deficit is
   u_1 = 10 n + 51 = 4 J_1 + 2n - 9, i.e. 4^n - I' = 10 n + 51 (identities (a), (b) of the 8 Dec notes) *)
Lemma firsts n: jB (S n) 0 = 2 * n + 17 /\ uA (S n) 0 = 4 * jB (S n) 0 + 2 * S n - 9.
Proof. rewrite jB_first. cbn [uA]. lia. Qed.

(* the A list ends cleanly: no u_i lands in the window (4^n - 2n - 5, 4^n] where the overflow would have I < 2n+5 *)
Lemma uA_closed n i: (15 * Z.of_nat (uA n i) = (144 * Z.of_nat n + 792) * 16 ^ Z.of_nat i + 6 * Z.of_nat n - 27)%Z.
Proof.
  induction i as [|i IH]; [cbn [uA]; rewrite Z.pow_0_r; lia|].
  pose proof (uA_big n i). cbn [uA]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  rewrite Nat2Z.inj_sub by lia. lia.
Qed.

Lemma m144 k: (15 * 4 ^ Z.of_nat (S (S k)) mod 144 = 96)%Z.
Proof.
  induction k as [|k IH]; [reflexivity|].
  rewrite (Nat2Z.inj_succ (S (S k))), Z.pow_succ_r by lia.
  replace (15 * (4 * 4 ^ Z.of_nat (S (S k))))%Z with (4 * (15 * 4 ^ Z.of_nat (S (S k))))%Z by ring.
  rewrite Z.mul_mod, IH by lia. reflexivity.
Qed.

Lemma p16 i: (1 + 15 * Z.of_nat i <= 16 ^ Z.of_nat i)%Z.
Proof.
  induction i as [|i IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Lemma p4 k: (192 * Z.of_nat (3 + k) - 512 <= 4 ^ Z.of_nat (3 + k))%Z.
Proof.
  induction k as [|k IH]; [cbn; lia|].
  replace (3 + S k) with (S (3 + k)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Lemma uA_end n i: 6 <= n -> ~ (4 ^ n - (2 * n + 5) < uA n i /\ uA n i <= 4 ^ n).
Proof.
  intros Hn [H1 H2]. pose proof (uA_closed n i) as Hc. pose proof (pow_nat n) as Hp.
  assert (Hb: 2 * n + 5 <= 4 ^ n).
  { replace n with (3 + (n - 3)) by lia. pose proof (p4 (n - 3)). rewrite <- pow_nat in H. lia. }
  assert (Hw: (- 30 * Z.of_nat n - 75 < 15 * Z.of_nat (uA n i) - 15 * 4 ^ Z.of_nat n <= 0)%Z) by lia.
  clear H1 H2 Hb. rewrite Hc in Hw.
  assert (H16: (16 ^ Z.of_nat i = 4 ^ Z.of_nat (2 * i))%Z)
    by (rewrite Nat2Z.inj_mul, Z.pow_mul_r by lia; reflexivity).
  destruct (Nat.le_gt_cases n (2 * i)) as [Hle|Hgt].
  - (* 16^i >= 4^n *)
    assert (Hge: (4 ^ Z.of_nat n <= 16 ^ Z.of_nat i)%Z).
    { rewrite H16. apply Z.pow_le_mono_r; lia. }
    assert (0 < 4 ^ Z.of_nat n)%Z by (apply Z.pow_pos_nonneg; lia).
    assert (((144 * Z.of_nat n + 792) * 4 ^ Z.of_nat n <= (144 * Z.of_nat n + 792) * 16 ^ Z.of_nat i)%Z)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (0 <= Z.of_nat n * 4 ^ Z.of_nat n)%Z by (apply Z.mul_nonneg_nonneg; lia). lia.
  - set (k := n - 2 * i).
    assert (HQ: (4 ^ Z.of_nat n = 16 ^ Z.of_nat i * 4 ^ Z.of_nat k)%Z).
    { rewrite H16, <- Z.pow_add_r by lia. f_equal. lia. }
    rewrite HQ in Hw. set (P := (16 ^ Z.of_nat i)%Z) in *. set (R := (4 ^ Z.of_nat k)%Z) in *.
    assert (HP: (1 + 15 * Z.of_nat i <= P)%Z) by apply p16.
    destruct k as [|[|k']] eqn:Ek; [lia| |].
    + (* k = 1: d > 0 *) assert (R = 4)%Z by (subst R; reflexivity). rewrite H in Hw.
      assert (0 <= Z.of_nat n * P)%Z by (apply Z.mul_nonneg_nonneg; lia). lia.
    + pose proof (m144 k') as Hm. fold R in Hm.
      assert (Hd: exists t, (144 * Z.of_nat n + 792 - 15 * R = 144 * t + 120)%Z).
      { exists (Z.of_nat n + 4 - (15 * R) / 144)%Z. pose proof (Z.div_mod (15 * R) 144). lia. }
      destruct Hd as [t Ht].
      replace ((144 * Z.of_nat n + 792) * P + 6 * Z.of_nat n - 27 - 15 * (P * R))%Z
        with ((144 * Z.of_nat n + 792 - 15 * R) * P + 6 * Z.of_nat n - 27)%Z in Hw by ring.
      rewrite Ht in Hw.
      assert (Ht1: (t <= -1)%Z).
      { destruct (Z_lt_le_dec t 0) as [|Ht0]; [lia|].
        assert (0 <= (144 * t + 120) * P)%Z by (apply Z.mul_nonneg_nonneg; lia). lia. }
      assert (((144 * t + 120) * P <= (-24) * P)%Z) by (apply Z.mul_le_mono_nonneg_r; lia).
      assert (((144 * t + 120) * P <= (144 * t + 120) * 1)%Z) by (apply Z.mul_le_mono_nonpos_l; lia).
      assert (H24: (24 * P < 36 * Z.of_nat n + 48)%Z) by lia.
      assert (HR: (15 * R < 180 * Z.of_nat n + 840)%Z) by lia.
      assert (Hn2: n = 2 * i + S (S k')) by lia.
      destruct k' as [|k''].
      * (* k = 2 *) subst R. cbn in HR. lia.
      * pose proof (p4 k'') as H4. replace (3 + k'') with (S (S (S k''))) in H4 by lia. fold R in H4. lia.
Qed.

End LevelLaw.
Print Assumptions LevelLaw.chain.
Print Assumptions LevelLaw.a_gap.
Print Assumptions LevelLaw.b_gap.
Print Assumptions LevelLaw.uA_end.
