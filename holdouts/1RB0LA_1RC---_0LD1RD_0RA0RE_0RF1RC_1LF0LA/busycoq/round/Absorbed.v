(* The real run: the round model behind the listed gaps, the remains of the old counter at their end.  A walker that dies
   on the way is a cycle of the round model; a walker that arrives is absorbed (Join.v, Open.v) and leaves its blocks,
   one long gap and new remains.  So the levels fill up without end on the machine's own tape. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD TailH HoldRound.
From BusyCoq Require NearEnd Fill Emerge Clean Grow.
From BusyCoq Require Import Return Count Remains Join Marks Open.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Module Absorbed.
Import Ours. Import Remains.Rem Join.Join Open.Open HoldRound.HoldRound.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

#[local] Instance real : Emerge.Absorb := {| Emerge.merge := fun T v n z g => (T + 8 * (NearEnd.M n - v) + 2 * 4 ^ (n + 2) <= g)%Z;
  Emerge.merge_big := fun T v n z g H => H |}.

(* the walker's digit count n, its value v and the blanks z it has left, against remains of m digits *)
Definition room (m : nat) (n v z : Z) : Prop := (3 <= n /\ v <= NearEnd.M n /\
  (z = 0 /\ 5 * 4 ^ n <= 4 ^ Z.of_nat m * (4 * 4 ^ n + 3 * v - 6) \/
   z = 1 /\ 8 * 4 ^ n <= 4 ^ Z.of_nat m * (40 * 4 ^ n + 30 * v - 220 - 64 * 4 ^ Z.of_nat m)))%Z.
Lemma cls_le W : cls W <= 9 * length W.
Proof. induction W as [|d W IH]; [auto|]. cbn [cls length]. destruct d; cbn [cl]; lia. Qed.
Lemma pos_part P Y : (0 < P -> 0 < P * Y -> 1 <= Y /\ P <= P * Y)%Z.
Proof. intros H1 H2. apply Z.lt_0_mul in H2. assert (1 <= Y)%Z by lia. split; [assumption|]. rewrite <- (Z.mul_1_r P) at 1. apply Z.mul_le_mono_nonneg_l; lia. Qed.
Theorem absorbed k T v n z c m q s : Conf (NearEnd.Cfg k T v n z []) (Rm q s) c -> remains m q s -> room m n v z -> k = [] \/ (46 <= hd 0 k)%Z ->
  exists g m' q' s', remains m' q' s' /\ Emerge.merge T v n z g /\ (46 <= hd 0 (k ++ [g]))%Z /\ (0 <= g)%Z /\
    c -->* RS (enc (NearEnd.cut (NearEnd.gaps (k ++ [g]))) (Rm q' s')).
Proof.
  intros (x & ws & d0 & HInv & Hd0 & Hl & Hw & HT & Hz0 & _ & Hks & ->) Hr (Hn3 & HvM & Hroom) Hk.
  cbn [NearEnd.n NearEnd.v NearEnd.T NearEnd.z NearEnd.tl NearEnd.ks enc] in *. pose proof (M_nat (length ws)) as HM. rewrite Hl in HM.
  pose proof (cls_le (ws ++ [d0])) as Hcl. rewrite app_length in Hcl. cbn [length] in Hcl.
  pose proof (NearEnd.p4lin (Z.of_nat m) ltac:(lia)) as Hm4. pose proof (NearEnd.p4lin n ltac:(lia)) as Hn4. pose proof Hr as (Hm & _).
  assert (HP : (4 <= 4 ^ Z.of_nat m)%Z) by (change 4%Z with (4 ^ 1)%Z at 1; apply Z.pow_le_mono_r; lia).
  assert (HW : (64 <= 4 ^ n)%Z) by (change 64%Z with (4 ^ 3)%Z; apply Z.pow_le_mono_r; lia).
  assert (E16 : (4 ^ (n + 2) = 16 * 4 ^ n)%Z) by (rewrite Z.pow_add_r by lia; lia).
  assert (E4 : (4 ^ Z.of_nat (S (length ws)) = 4 * 4 ^ n)%Z) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r, Hl by lia; reflexivity). rewrite E4 in HM.
  set (P := (4 ^ Z.of_nat m)%Z) in *. set (W4 := (4 ^ n)%Z) in *. set (F := rev (map Z.to_nat k)).
  assert (EF : map Z.of_nat (rev F) = k).
  { unfold F. rewrite rev_involutive, map_map. clear -Hks. induction Hks as [|y k Hy _ IH]; [reflexivity|]. cbn [map]. rewrite IH, Z2Nat.id by exact Hy. reflexivity. }
  assert (Hlong : forall g : nat, (46 <= Z.of_nat g)%Z -> long F g /\ (46 <= hd 0 (k ++ [Z.of_nat g]))%Z).
  { intros g Hg. unfold long, F. rewrite rev_involutive. destruct k as [|k0 k]; cbn [map app hd] in *; [lia|]. destruct Hk as [Hk|Hk]; [discriminate | lia]. }
  enough (exists r m' q' s', remains m' q' s' /\ (T + 8 * (NearEnd.M n - v) + 2 * 4 ^ (n + 2) <= Z.of_nat (x + 3 * r + 3 * m' + 8))%Z /\
    (long F (x + 3 * r + 3 * m' + 8) -> RecT (L F x) TLone ws d0 ([0]^^(Z.to_nat z) *> [1;1;1;1;1;1] *> Rm q s) -->* Restart F (x + 3 * r + 3 * m' + 8) q' s')) as (r & m' & q' & s' & H1 & H2 & H3).
  { exists (Z.of_nat (x + 3 * r + 3 * m' + 8)), m', q', s'. destruct (Hlong (x + 3 * r + 3 * m' + 8) ltac:(lia)) as [L1 L2].
    split; [exact H1|]. split; [exact H2|]. split; [exact L2|]. split; [lia|]. specialize (H3 L1). unfold Restart in H3. rewrite EF in H3. exact H3. }
  destruct Hroom as [[-> Hroom] | [-> Hroom]].
  - destruct (joins ws d0 m q s HInv Hr) as (m' & q' & s' & r & Em & Hr' & HB & HR). exists r, m', q', s'. split; [exact Hr'|]. split; [|intros HL; exact (HR F x HL)].
    rewrite Hl, Hw in HB. fold P W4 in HB. rewrite E16.
    destruct (pos_part P (4 * W4 + 3 * v - 6) ltac:(lia) ltac:(lia)) as [HX HX2].
    replace (256 * W4 * P + (192 * v - 384) * P)%Z with (64 * (P * (4 * W4 + 3 * v - 6)))%Z in HB by ring.
    set (PY := (P * (4 * W4 + 3 * v - 6))%Z) in *. lia.
  - destruct (pos_part P (40 * W4 + 30 * v - 220 - 64 * P) ltac:(lia) ltac:(lia)) as [HX HX2].
    destruct (freed ws d0 m q s Hr) as (m' & q' & s' & r & Em & Hr' & HB & HR); [apply (scan_rn (ws ++ [d0]) false); [apply Inv_word, HInv | discriminate | discriminate] | unfold slack; rewrite Hl, Hw; fold P W4; lia|].
    exists r, m', q', s'. split; [exact Hr'|]. split; [|intros HL; exact (HR F x HL)].
    fold P in HB. rewrite E16.
    assert (ES : slack (length ws) m (wv (ws ++ [d0])) = (40 * W4 + 30 * v - 220 - 64 * P)%Z) by (unfold slack; rewrite Hl, Hw; reflexivity).
    rewrite ES in HB. set (Y := (40 * W4 + 30 * v - 220 - 64 * P)%Z) in *. rewrite <- Z.mul_assoc in HB. set (PY := (P * Y)%Z) in *. lia.
Qed.
Print Assumptions absorbed.

(** ** When is there room? *)
(* J is the walker's value counted from its minimum, so half the cells it has gone since its last overflow. *)
Lemma room_distance m n v J : (3 <= n -> v <= NearEnd.M n -> 3 * J = 3 * v + 4 * 4 ^ n - 1 ->
  (room m n v 1 <-> 8 * 4 ^ n <= 4 ^ Z.of_nat m * (30 * J - 210 - 64 * 4 ^ Z.of_nat m)))%Z.
Proof. intros Hn Hv HJ. unfold room. replace (30 * J - 210)%Z with (40 * 4 ^ n + 30 * v - 220)%Z by lia. intuition lia. Qed.
(* one digit more than the remains and a value that is not near the minimum are enough *)
Lemma room_easy m n v : 1 <= m -> (3 <= n -> v <= NearEnd.M n -> Z.of_nat m < n -> - 4 ^ n <= 2 * v -> room m n v 1)%Z.
Proof.
  intros Hm Hn Hv Hmn Hv2. split; [exact Hn|]. split; [exact Hv|]. right. split; [reflexivity|].
  assert (HP : (4 <= 4 ^ Z.of_nat m)%Z) by (change 4%Z with (4 ^ 1)%Z at 1; apply Z.pow_le_mono_r; lia).
  assert (HW : (64 <= 4 ^ n)%Z) by (change 64%Z with (4 ^ 3)%Z; apply Z.pow_le_mono_r; lia).
  assert (HPW : (4 * 4 ^ Z.of_nat m <= 4 ^ n)%Z) by (rewrite <- Z.pow_succ_r by lia; apply Z.pow_le_mono_r; lia).
  set (Y := (40 * 4 ^ n + 30 * v - 220 - 64 * 4 ^ Z.of_nat m)%Z). assert (HY : (2 * 4 ^ n <= Y)%Z) by lia.
  pose proof (Z.mul_le_mono_nonneg_r 4 (4 ^ Z.of_nat m) Y ltac:(lia) HP). lia.
Qed.
(* fewer digits than the remains are never enough *)
Lemma no_room m n v : 1 <= m -> (3 <= n -> n < Z.of_nat m -> ~ room m n v 1)%Z.
Proof.
  intros Hm Hn Hmn (_ & Hv & [[H _] | [_ H]]); [discriminate|]. pose proof (NearEnd.p4lin n ltac:(lia)) as Hn4.
  assert (HPW : (4 * 4 ^ n <= 4 ^ Z.of_nat m)%Z) by (rewrite <- Z.pow_succ_r by lia; apply Z.pow_le_mono_r; lia).
  assert (HW : (64 <= 4 ^ n)%Z) by (change 64%Z with (4 ^ 3)%Z; apply Z.pow_le_mono_r; lia).
  pose proof (M_nat (Z.to_nat n)) as HM. rewrite Z2Nat.id, Nat2Z.inj_succ, Z2Nat.id, Z.pow_succ_r in HM by lia.
  assert ((40 * 4 ^ n + 30 * v - 220 - 64 * 4 ^ Z.of_nat m < 0)%Z) by lia.
  assert ((4 ^ Z.of_nat m * (40 * 4 ^ n + 30 * v - 220 - 64 * 4 ^ Z.of_nat m) <= 0)%Z) by (apply Z.mul_nonneg_nonpos; lia). lia.
Qed.

(** ** Restarts of the real run *)
(* the walker of the restart tape a gets through: it dies on the way, or it arrives with room *)
Definition goes (m : nat) (a : list NearEnd.tok) : Prop := (exists y, NearEnd.cycle a y) \/
  exists g t k T v n z, a = NearEnd.G g :: t /\ (32 <= g)%Z /\ NearEnd.steps (NearEnd.Cfg [] 74 2116 5 (g - 32) t) (NearEnd.Cfg k T v n z []) /\
    room m n v z /\ (k = [] \/ (46 <= hd 0 k)%Z).
Definition tapeR (a : list NearEnd.tok) (q : list nat) (s : nat) : Q * tape := RS (enc a (Rm q s)).
Theorem one_restart a m q s : remains m q s -> Forall gap_ok a -> goes m a ->
  exists b m' q' s', Emerge.cycleA a b /\ Forall gap_ok b /\ remains m' q' s' /\ tapeR a q s -->* tapeR b q' s'.
Proof.
  intros Hr Ha [(y & Hy) | (g & t & k & T & v & n & z & -> & Hg & Hs & Hroom & Hk)].
  - destruct (cycle_sound _ _ Hy Ha) as [Hb H]. exists y, m, q, s. split; [apply Emerge.cy_die, Hy|]. split; [exact Hb|]. split; [exact Hr | apply H].
  - pose proof (Forall_inv_tail Ha) as Ht.
    edestruct (steps_sound _ _ Hs (Rm q s)) as (c & S1 & Hc).
    { exists 33, [D2;D0;D1;D0;D1], D0. nf. repeat split; try discriminate; auto; try lia. }
    destruct (absorbed _ _ _ _ _ _ _ _ _ Hc Hr Hroom Hk) as (g1 & m' & q' & s' & Hr' & Hm & Hh & Hg1 & S2).
    assert (Hks : Forall (Z.le 0) k) by (destruct Hc as (x & ws & d0 & _ & _ & _ & _ & _ & _ & _ & Hks & _); exact Hks).
    exists (NearEnd.cut (NearEnd.gaps (k ++ [g1]))), m', q', s'. split; [|split; [|split; [exact Hr'|]]].
    + destruct Hroom as (_ & HvM & Hz). eapply Emerge.cy_abs; [exact Hg | exact Hs | tauto | exact HvM | exact Hm | exact Hh].
    + assert (HF : Forall (Z.le 0) (k ++ [g1])) by (apply Forall_app; split; [exact Hks | repeat constructor; exact Hg1]).
      destruct (k ++ [g1]) as [|y l]; [constructor|]. cbn [NearEnd.gaps map NearEnd.cut hd] in *. inversion HF; subst.
      constructor; [cbn; lia|]. apply Forall_map. assumption.
    + unfold tapeR at 1. cbn [enc]. replace ([0]^^(Z.to_nat g)) with ([0]^^32 ++ [0]^^(Z.to_nat (g - 32))) by (rewrite <- lpow_add; f_equal; lia).
      rewrite Str_app_assoc. follow round_start. follow S1. exact S2.
Qed.

(* as long as every walker gets through, the machine makes restart after restart, and the round model with it *)
Lemma restarts a m q s N : remains m q s -> Forall gap_ok a ->
  (forall i b m' q' s', i < N -> Emerge.cyclesA i a b -> remains m' q' s' -> tapeR a q s -->* tapeR b q' s' -> goes m' b) ->
  exists p, Grow.run N p /\ p O = a /\ forall i, i <= N -> exists m' q' s', remains m' q' s' /\ tapeR a q s -->* tapeR (p i) q' s'.
Proof.
  revert a m q s. induction N as [|N IH]; intros a m q s Hr Ha H.
  - exists (fun _ : nat => a). split; [intros i Hi; lia|]. split; [reflexivity|]. intros i _. exists m, q, s. split; [exact Hr | finish].
  - destruct (one_restart a m q s Hr Ha) as (b & m1 & q1 & s1 & HC & Hb & Hr1 & S1).
    { apply (H O a m q s); [lia | constructor | exact Hr | finish]. }
    destruct (IH b m1 q1 s1 Hr1 Hb) as (p & Hp & H0 & HP).
    { intros i d m' q' s' Hi Hd Hr' S2. apply (H (S i) d m' q' s'); [lia | econstructor; eassumption | exact Hr' | follow S1; exact S2]. }
    exists (fun i : nat => match i with O => a | S i => p i end). split; [|split; [reflexivity|]].
    + intros [|i] Hi; [rewrite H0; exact HC | apply Hp; lia].
    + intros [|i] Hi; [exists m, q, s; split; [exact Hr | finish]|]. destruct (HP i ltac:(lia)) as (m' & q' & s' & Hr' & S2).
      exists m', q', s'. split; [exact Hr' | follow S1; exact S2].
Qed.

(** The levels fill up without end on the machine's own tape, absorptions included: K more full levels within N restarts,
    whatever stands between the first levels and the remains, as long as every walker dies or arrives with room. *)
Theorem real_levels_grow ls K : NearEnd.start ls -> exists ls' N, NearEnd.start ls' /\ length ls' = length ls + K /\
  forall g t m q s, (11 <= g)%Z -> Forall gap_ok t -> remains m q s ->
  (forall i b m' q' s', i < N -> Emerge.cyclesA i (NearEnd.tape_of ls (Fill.ones ls) g t) b -> remains m' q' s' ->
     tapeR (NearEnd.tape_of ls (Fill.ones ls) g t) q s -->* tapeR b q' s' -> goes m' b) ->
  exists g' t' m' q' s', (11 <= g')%Z /\ remains m' q' s' /\
    tapeR (NearEnd.tape_of ls (Fill.ones ls) g t) q s -->* tapeR (NearEnd.tape_of ls' (Fill.ones ls') g' t') q' s'.
Proof.
  intros Hl. destruct (Grow.levels_grow_run K ls Hl) as (ls' & N & Hl' & Hlen & H). exists ls', N. split; [exact Hl'|]. split; [exact Hlen|].
  intros g t m q s Hg Ht Hr HG. destruct (restarts _ m q s N Hr (start_ok ls _ g t Hl ltac:(lia) Ht) HG) as (p & Hp & H0 & HP).
  destruct (H p g t Hp Hg H0) as (i & g' & t' & Hi & Hg' & E). destruct (HP i Hi) as (m' & q' & s' & Hr' & S1).
  exists g', t', m', q', s'. rewrite <- E. auto.
Qed.
Print Assumptions one_restart.
Print Assumptions real_levels_grow.
Print Assumptions room_easy.
Print Assumptions no_room.
End Absorbed.
