(* The rounds of the higher translated counter 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA on its own tape.
   Every step of the round model (NearEnd.step) is a run of the machine, and so is every whole cycle (NearEnd.cycle). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr
  OddX OddX2 Climb MarkX Bridge GapStep Middle LeadDesc Overflow OverSmall TailH.
From BusyCoq Require NearEnd Fill Emerge Clean Grow.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module HoldRound.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(** ** The restart *)
(* 1^3 0 1^2 0 1^5 0 1^17 0^2 1^3 0 1^3 0 1^2 0 1^3 0 1^3 0 1, nearest cell first *)
Definition L0l : list Sym := [1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;0;1;1;0;1;1;1].
Definition RS (r : side) : Q * tape := 0inf <* L0l {{C}}> r.
Definition L (ks : list nat) (x : nat) : side := S2T ks PB <* [1;1] <* [1]^^x.

Lemma pad k (l : list Sym) : 0inf <* (l ++ [0]^^k) = 0inf <* l.
Proof. rewrite Str_app_assoc, lpow_all0 by solve_const0_eq. reflexivity. Qed.
Lemma ritual r : PB <{{A}} [0;0;0] *> [0]^^24 *> r -->* RS r.
Proof.
  pose proof (run_spec tm 1050 (BoundedConfig.Build_T ([1;1;1;1;1;0;1;1;0;1;1;1] ++ [0]^^12) ([0;0;0;0] ++ [0]^^24) A R) 0inf r) as E.
  replace (run tm 1050 (BoundedConfig.Build_T ([1;1;1;1;1;0;1;1;0;1;1;1] ++ [0]^^12) ([0;0;0;0] ++ [0]^^24) A R))
    with (BoundedConfig.Build_T L0l [] C R) in E by (vm_compute; reflexivity).
  cbn [BoundedConfig.to_config] in E. rewrite !pad in E. exact E.
Qed.
Definition LF0 : list Sym := Eval compute in
  ([1;0] ++ Rl D0 ++ Rl D1 ++ Rl D0 ++ Rl D1 ++ Rl D0 ++ Rl D2 ++ [1;1;1;0] ++ [0] ++ [1]^^33 ++ [1;1] ++ [0;1;1;1;1;1;0;1;1;0;1;1;1]).
Lemma round_start r : RS ([0]^^32 *> r) -->* RecT (L [] 33) TLone [D2;D0;D1;D0;D1] D0 r.
Proof.
  pose proof (run_spec tm 2738 (BoundedConfig.Build_T (L0l ++ [0]^^12) ([0]^^32) C R) 0inf r) as E.
  replace (run tm 2738 (BoundedConfig.Build_T (L0l ++ [0]^^12) ([0]^^32) C R))
    with (BoundedConfig.Build_T LF0 [] C R) in E by (vm_compute; reflexivity).
  cbn [BoundedConfig.to_config] in E. rewrite !pad in E. exact E.
Qed.

(* the lone counter runs out, the trail turns into marks, and the machine restarts *)
Lemma S3B_app l1 l2: S3B (l1 ++ l2) = S3B l2 ++ S3B l1.
Proof.
  induction l1 as [|k l1 IH]; cbn [app S3B]; [rewrite app_nil_r; reflexivity|].
  rewrite IH, <- app_assoc. reflexivity.
Qed.
Definition TX : list Sym := [1;1;1;1;1;1;1;1;1;1;1;1;0;0;1;1;1;1].
Lemma round_end kl ks r: 24 <= kl ->
  RecT (S2T (ks ++ [kl]) PB <* [1;1]) TLone [] D3 ([0]^^9 *> r) -->*
  RS ([0]^^(kl - 24) *> [1;1;1;1;1;1] *> S3B ks *> [0]^^6 *> TX *> r).
Proof.
  intros Hk.
  assert (E: exists k ks', ks ++ [kl] = k :: ks') by (destruct ks; eexists; eexists; reflexivity).
  destruct E as [k [ks' E]]. rewrite E. unfold RecT. cbn [S2T rev lstack base Rl].
  change (S2T ks' PB <* [1]^^(S (S k)) <* [0;1;1;0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0])
    with (S2T ks' PB <* [1]^^(S (S k)) <* [1;1;0] <* [0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0]).
  change ([0]^^9 *> r) with ([0;0;0;0;0;0;0;0;0] *> r).
  follow exhaust_ours.
  change (S2T ks' PB <* [1]^^(S (S k)) <* [1;1;0] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> TX *> r)
    with (S2T (k :: ks') PB <{{A}} [0;0;0] *> ([0]^^6 *> TX *> r)).
  follow (sweep tm A era1 mark (k :: ks') PB ([0]^^6 *> TX *> r)).
  rewrite <- E, S3B_app. cbn [S3B app]. rewrite !Str_app_assoc.
  replace ([0]^^kl) with ([0]^^24 ++ [0]^^(kl - 24)) by (rewrite <- lpow_add; f_equal; lia).
  rewrite Str_app_assoc. apply ritual.
Qed.

(** ** The tapes and states of the round model *)
Fixpoint enc (t : list NearEnd.tok) (r : side) : side :=
  match t with
  | [] => r
  | NearEnd.G g :: t => [0]^^(Z.to_nat g) *> [1;1;1;1;1;1] *> enc t r
  | NearEnd.E :: t => [0]^^6 *> TX *> enc t r
  end.
Definition gap_ok (a : NearEnd.tok) : Prop := match a with NearEnd.G g => (0 <= g)%Z | NearEnd.E => True end.

(* the machine configurations of a model state, with any tape r behind the listed gaps *)
Definition Conf (s : NearEnd.cfg) (r : side) (c : Q * tape) : Prop :=
  exists x ws d0, Inv ws d0 /\ d0 <> Dm /\ Z.of_nat (length ws) = NearEnd.n s /\ wv (ws ++ [d0]) = NearEnd.v s /\
    Z.of_nat (x + cls (ws ++ [d0])) = NearEnd.T s /\ (0 <= NearEnd.z s)%Z /\ Forall gap_ok (NearEnd.tl s) /\ Forall (Z.le 0) (NearEnd.ks s) /\
    c = RecT (L (rev (map Z.to_nat (NearEnd.ks s))) x) TLone ws d0
          ([0]^^(Z.to_nat (NearEnd.z s)) *> [1;1;1;1;1;1] *> enc (NearEnd.tl s) r).

Lemma zs a b (r : side) : (0 <= b)%Z -> [0]^^(Z.to_nat (2 * Z.of_nat a + b)) *> r = [0]^^(2 * a) *> [0]^^(Z.to_nat b) *> r.
Proof. intros H. rewrite <- Str_app_assoc, <- lpow_add. f_equal. f_equal. lia. Qed.
Lemma M_nat k : (3 * NearEnd.M (Z.of_nat k) = 2 * 4 ^ Z.of_nat (S k) - 5)%Z.
Proof. rewrite Nat2Z.inj_succ. apply NearEnd.M_eq. lia. Qed.
Lemma pow4_m3 k : exists q, (4 ^ Z.of_nat k = 3 * q + 1)%Z.
Proof. destruct (NearEnd.p4mod (Z.of_nat k) ltac:(lia)) as [q Hq]. exists q. exact Hq. Qed.
Lemma capx3 k: (3 * IncX2.capx k = 2 * (4 ^ Z.of_nat k - 1))%Z.
Proof. rewrite GapStep.capx_wv. apply GapStep.wv_rep2. Qed.
Lemma low0 ws d0: d0 <> Dm -> (wv (ws ++ [d0]) mod 4 = 0)%Z -> d0 = D0.
Proof.
  intros Hd H. rewrite wv_snoc, Z.add_comm, Z.mul_comm, Z_mod_plus_full in H.
  destruct d0; cbn in H; try discriminate; try reflexivity; exfalso; apply Hd; reflexivity.
Qed.

Ltac nf := cbn [NearEnd.n NearEnd.v NearEnd.T NearEnd.z NearEnd.tl NearEnd.ks] in *.
Theorem step_sound s s' : NearEnd.step s s' -> forall r c, Conf s r c -> exists c', c -->* c' /\ Conf s' r c'.
Proof.
  assert (Hdt: dtop TLone) by (right; reflexivity).
  induction 1 as [k T v n z t I HI Hz Hv _ | k T v n g t Hv _ | k T v n g t Hv Hv3 Hg _
    | k T v n g t K Hn Hv HK Hn0 Hn3 HK5 _ | k T v n z t c J Hn Hc Hc0 Hcz _ HJ HJ5 Hm _
    | k T v n z g t c J K V Hn Hc Hc0 Hcz _ Hz HJ5 HJn HJ4 HK HKg HV Hm HVM _];
    intros r c0 (x & ws & d0 & HInv & Hd0 & Hl & Hw & HT & Hz0 & Hwf & Hks & ->); nf;
    subst n; pose proof (M_nat (length ws)) as HM.
  - (* increments *)
    destruct (Z_of_nat_complete I HI) as [i ->].
    destruct (GapStep.incKQo TLone [] Hdt eq_refl i ws d0 (L (rev (map Z.to_nat k)) x) 
      ([0]^^(Z.to_nat (z - 2 * Z.of_nat i)) *> [1;1;1;1;1;1] *> enc t r) HInv Hd0 ltac:(lia))
      as (ws2 & d2 & N & S2 & HI2 & Hd2 & L2 & V2 & C2 & _).
    eexists. split.
    + replace z with (2 * Z.of_nat i + (z - 2 * Z.of_nat i))%Z at 1 by lia. rewrite zs by lia. exact S2.
    + exists (x + N), ws2, d2. unfold L in *. rewrite Overflow.oj. nf. repeat split; auto; lia.
  - (* even mark *)
    pose proof (Forall_inv Hwf) as Hg; pose proof (Forall_inv_tail Hwf) as Hwf'; cbn [gap_ok] in Hg.
    destruct (GapStep.even_gap TLone ws d0 0 (L (rev (map Z.to_nat k)) x) 
      ([0]^^(Z.to_nat g) *> [1;1;1;1;1;1] *> enc t r) Hdt HInv Hd0) as (ws2 & N & S2 & HI2 & L2 & V2 & C2); [lia|].
    eexists. split; [exact S2|].
    exists (x + N), ws2, D0. unfold L in *. rewrite Overflow.oj. nf.
    repeat split; auto; try discriminate; lia.
  - (* staircase end *)
    inversion Hwf as [|? ? _ Hwf1]; subst. inversion Hwf1 as [|? ? Hg' Hwf']; subst.
    destruct (GapStep.even_gap TLone ws d0 0 (L (rev (map Z.to_nat k)) x) 
      (enc (NearEnd.E :: NearEnd.G g :: t) r) Hdt HInv Hd0) as (ws2 & N & S2 & HI2 & L2 & V2 & C2); [lia|].
    destruct (TailH.tail_step ws2 (L (rev (map Z.to_nat k)) x <* [1]^^N) 
      ([0]^^(Z.to_nat (g - 11)) *> [1;1;1;1;1;1] *> enc t r) HI2) as (ws3 & N3 & S3 & HI3 & L3 & V3 & C3).
    { pose proof (NearEnd.M_s (Z.of_nat (length ws)) ltac:(lia)) as HMs. rewrite L2, V2.
      pose proof (M_nat (S (length ws))) as HM2. rewrite Nat2Z.inj_succ in HM2 at 1. unfold Z.succ in HM2. lia. }
    eexists. split.
    + follow S2. cbn [enc].
      replace ([0]^^(Z.to_nat g)) with ([0]^^11 ++ [0]^^(Z.to_nat (g - 11))) by (rewrite <- lpow_add; f_equal; lia).
      rewrite Str_app_assoc. exact S3.
    + exists (x + (N + N3)), ws3, D0. unfold L in *. rewrite !Overflow.oj. nf.
      repeat split; auto; try discriminate; lia.
  - (* odd mark *)
    pose proof (Forall_inv Hwf) as Hg; pose proof (Forall_inv_tail Hwf) as Hwf'; cbn [gap_ok] in Hg.
    destruct (Z_of_nat_complete K ltac:(lia)) as [i Hi]. rewrite Hi in *. clear Hi.
    assert (HKg: (2 * Z.of_nat i <= g - 4)%Z).
    { pose proof (Z.mul_div_le (g - 4) 2 ltac:(lia)). lia. }
    pose proof (NearEnd.M_s (Z.of_nat (length ws)) ltac:(lia)) as HMs.
    destruct (GapStep.odd_gap_full TLone ws d0 0 i (L (rev (map Z.to_nat k)) x) 
      ([0]^^(Z.to_nat (g - 4 - 2 * Z.of_nat i)) *> [1;1;1;1;1;1] *> enc t r) Hdt) as (ws2 & d2 & N & S2 & HI2 & Hd2 & L2 & V2 & C2);
      auto; [intros E; subst ws; cbn in Hn; lia | lia | rewrite Z.add_0_r, Hw; split; assumption | lia
        | pose proof (capx3 (S (S (length ws)))) as Hcx; pose proof (M_nat (S (length ws))) as HM2;
          rewrite Nat2Z.inj_succ in HM2 at 1; unfold Z.succ in HM2; lia |].
    eexists. split.
    + cbn [NearEnd.tl enc].
      replace g with (4 + (2 * Z.of_nat i + (g - 4 - 2 * Z.of_nat i)))%Z at 1 by lia.
      replace (Z.to_nat (4 + (2 * Z.of_nat i + (g - 4 - 2 * Z.of_nat i)))) with (4 + Z.to_nat (2 * Z.of_nat i + (g - 4 - 2 * Z.of_nat i))) by lia.
      rewrite lpow_add, Str_app_assoc, zs by lia. exact S2.
    + exists (x + N), ws2, d2. unfold L in *. rewrite Overflow.oj. nf. repeat split; auto; lia.
  - (* overflow *)
    assert (Hz2: (2 * (z / 2) <= z)%Z) by (apply Z.mul_div_le; lia).
    destruct (Z_of_nat_complete J ltac:(lia)) as [i Hi]. rewrite Hi in *. clear Hi.
    destruct (Z_of_nat_complete c Hc0) as [c' Hc']. rewrite Hc' in *. clear Hc'.
    assert (Ha: exists a, length ws = S (S a)) by (exists (length ws - 2); lia). destruct Ha as [a Ha].
    pose proof (NearEnd.p4s (Z.of_nat (length ws)) ltac:(lia)) as Hp.
    assert (H4: Z.of_nat (4 ^ S (S a)) = (4 ^ Z.of_nat (S (S a)))%Z) by (rewrite Nat2Z.inj_pow; reflexivity).
    set (V := ((3 * Z.of_nat i - 5 - 4 ^ Z.of_nat (length ws)) / 3)%Z) in *.
    assert (HV: (3 * V = 3 * Z.of_nat i - 5 - 4 ^ Z.of_nat (length ws))%Z).
    { pose proof (Z.div_mod (3 * Z.of_nat i - 5 - 4 ^ Z.of_nat (length ws)) 3 ltac:(lia)) as D. fold V in D. lia. }
    clearbody V. rewrite Ha in *.
    destruct (Overflow.overflow_gap (rev (map Z.to_nat k)) x ws d0 c' i a 
      ([0]^^(Z.to_nat (z - 2 * (Z.of_nat c' + Z.of_nat i))) *> [1;1;1;1;1;1] *> enc t r) Ha HInv Hd0 ltac:(lia) ltac:(lia) ltac:(lia))
      as (L1 & d2 & N & R & S2 & HI2' & Hd2 & L2 & V2 & C1 & C2).
    eexists. split.
    + replace z with (2 * Z.of_nat c' + (2 * Z.of_nat i + (z - 2 * (Z.of_nat c' + Z.of_nat i))))%Z at 1 by lia.
      rewrite !zs by lia. exact S2.
    + exists R, L1, d2. unfold L in *. nf. rewrite map_app, rev_app_distr. cbn [map rev app].
      repeat split; auto; try lia; [apply Forall_app; split; [exact Hks | repeat constructor; lia] | do 5 f_equal; lia].
  - (* overflow finished in the next gap *)
    pose proof (Forall_inv Hwf) as Hg; pose proof (Forall_inv_tail Hwf) as Hwf'; cbn [gap_ok] in Hg.
    destruct (Z_of_nat_complete J ltac:(lia)) as [i Hi]. rewrite Hi in *. clear Hi.
    destruct (Z_of_nat_complete c Hc0) as [c' Hc']. rewrite Hc' in *. clear Hc'.
    destruct (Z_of_nat_complete K ltac:(lia)) as [i2 Hi2]. rewrite Hi2 in *. clear Hi2.
    assert (Ha: exists a, length ws = S (S a)) by (exists (length ws - 2); lia). destruct Ha as [a Ha].
    pose proof (NearEnd.p4s (Z.of_nat (length ws)) ltac:(lia)) as Hp.
    assert (H4: Z.of_nat (4 ^ S (S a)) = (4 ^ Z.of_nat (S (S a)))%Z) by (rewrite Nat2Z.inj_pow; reflexivity).
    pose proof (Z.div_mod V 3 ltac:(lia)) as D. set (V' := (V / 3)%Z) in *. clearbody V'.
    replace (Z.of_nat (length ws) + 1)%Z with (Z.of_nat (S (length ws))) in * by lia. rewrite Ha in *.
    destruct (OverSmall.overflow_even_gap (rev (map Z.to_nat k)) x ws d0 c' i i2 a 
      ([0]^^(Z.to_nat (g - 2 * Z.of_nat i2)) *> [1;1;1;1;1;1] *> enc t r) Ha HInv Hd0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (L1 & d2 & N & R & S2 & HI2' & Hd2 & L2 & V2 & C1 & C2); [lia|].
    eexists. split.
    + cbn [enc]. replace z with (2 * Z.of_nat c' + (2 * Z.of_nat i + 0))%Z at 1 by lia.
      replace g with (2 * Z.of_nat i2 + (g - 2 * Z.of_nat i2))%Z at 1 by lia.
      rewrite !zs by lia. exact S2.
    + exists R, L1, d2. unfold L in *. nf. rewrite map_app, rev_app_distr. cbn [map rev app].
      repeat split; auto; try lia; [apply Forall_app; split; [exact Hks | repeat constructor; lia] | do 5 f_equal; lia].
Qed.

Theorem steps_sound s s' : NearEnd.steps s s' -> forall r c, Conf s r c -> exists c', c -->* c' /\ Conf s' r c'.
Proof.
  induction 1 as [s | s s1 s2 H _ IH]; intros r c Hc; [exists c; split; [finish | exact Hc]|].
  destruct (step_sound _ _ H r c Hc) as (c1 & S1 & H1). destruct (IH r c1 H1) as (c2 & S2 & H2).
  exists c2. split; [follow S1; exact S2 | exact H2].
Qed.

(** ** The end of a cycle *)
Definition Gn (k : nat) := NearEnd.G (Z.of_nat k).
Lemma enc_app a b r : enc (a ++ b) r = enc a (enc b r).
Proof. induction a as [|[g|] a IH]; cbn [app enc]; [reflexivity | rewrite IH; reflexivity | rewrite IH; reflexivity]. Qed.
Lemma S3B_enc (F : list nat) (r : side) : S3B F *> r = enc (map Gn (rev F)) r.
Proof.
  revert r. induction F as [|k F IH]; intros r; [reflexivity|].
  cbn [S3B rev]. rewrite map_app, enc_app, !Str_app_assoc, IH. cbn [map enc Gn]. unfold Gn. cbn [enc]. rewrite Nat2Z.id. reflexivity.
Qed.
Lemma KS_stairs n : forall x, map Gn (rev (KS (S n) x)) = Gn (x + 3 * S n + 9) :: NearEnd.stairs n.
Proof.
  induction n as [|n IH]; intros x; [cbn [KS rev map app NearEnd.stairs]; do 2 f_equal; lia|].
  change (KS (S (S n)) x) with (KS (S n) (2 * 4 ^ S (S n) - 3 * S (S n) - 8) ++ [x + 3 * S (S n) + 9]).
  rewrite rev_app_distr. cbn [rev app map]. f_equal. rewrite IH. cbn [NearEnd.stairs]. f_equal. unfold Gn. f_equal.
  assert (Hp: 3 * S (S n) + 8 <= 2 * 4 ^ S (S n)) by (clear; induction n as [|n IH]; [cbn; lia | rewrite Nat.pow_succ_r'; lia]).
  assert (H4: Z.of_nat (4 ^ S (S n)) = (4 ^ (Z.of_nat n + 2))%Z) by (rewrite Nat2Z.inj_pow; f_equal; lia). lia.
Qed.
Lemma Z2_nat n : 1 <= n -> Z.of_nat (Z2 n) = NearEnd.Z2 (Z.of_nat n).
Proof.
  intros Hn. pose proof (NearEnd.Z2_eq (Z.of_nat n) ltac:(lia)) as H.
  cut (3 * Z.of_nat (Z2 n) = 2 * 4 ^ (Z.of_nat n + 1) + 4)%Z; [lia|]. clear H.
  destruct n as [|n]; [lia|]. clear Hn. induction n as [|n IH]; [reflexivity|].
  change (Z2 (S (S n))) with (2 * 4 ^ S (S n) + Z2 (S n)).
  pose proof (NearEnd.p4s (Z.of_nat (S n) + 1) ltac:(lia)) as Hp.
  replace (Z.of_nat (S (S n)) + 1)%Z with (Z.of_nat (S n) + 1 + 1)%Z by lia.
  assert (H4: Z.of_nat (4 ^ S (S n)) = (4 ^ (Z.of_nat (S n) + 1))%Z) by (rewrite Nat2Z.inj_pow; f_equal; lia). lia.
Qed.
Lemma run_out (F : list nat) (t : list NearEnd.tok) (r : side) : F <> [] -> 24 <= last F O ->
  RecT (S2T F PB <* [1;1]) TLone [] D3 ([0]^^9 *> enc t r) -->* RS (enc (NearEnd.cut (map Gn (rev F) ++ NearEnd.E :: t)) r) /\
  (Forall gap_ok t -> Forall gap_ok (NearEnd.cut (map Gn (rev F) ++ NearEnd.E :: t))).
Proof.
  intros HF Hl. destruct (exists_last HF) as [ks [kl ->]]. rewrite last_last in Hl.
  split.
  2:{ intros Ht. rewrite rev_app_distr. cbn [rev app map NearEnd.cut]. unfold Gn at 1. cbn [NearEnd.cut].
      constructor; [cbn; lia|]. apply Forall_app. split; [|constructor; [exact Coq.Init.Logic.I | exact Ht]].
      apply Forall_map, Forall_forall. intros y _. cbn. lia. }
  follow (round_end kl ks (enc t r) Hl).
  rewrite rev_app_distr. cbn [rev app map NearEnd.cut enc]. unfold Gn at 1. cbn [NearEnd.cut enc].
  replace (Z.to_nat (Z.of_nat kl - 24)) with (kl - 24) by lia.
  rewrite enc_app, <- S3B_enc. cbn [enc]. finish.
Qed.

Lemma conj_run (a b c : Q * tape) (P : Prop) : a -->* b -> b -->* c /\ P -> a -->* c /\ P.
Proof. intros H [H1 H2]. split; [follow H; exact H1 | exact H2]. Qed.
Theorem cycle_sound a b : NearEnd.cycle a b -> Forall gap_ok a -> Forall gap_ok b /\ forall r, RS (enc a r) -->* RS (enc b r).
Proof.
  intros [g t k T v n z t' c i Hg Hs Hc Hc0 Hz Hn Hn1 Hk] Hok.
  cut (forall r, RS (enc (NearEnd.G g :: t) r) -->* RS (enc (NearEnd.cut (NearEnd.gaps (k ++ [T + 2 * c - (4 * n - 1)])%Z ++
    NearEnd.stairs i ++ NearEnd.E :: NearEnd.G (z - (2 * c + NearEnd.Z2 n + 9))%Z :: t')) r) /\
    Forall gap_ok (NearEnd.cut (NearEnd.gaps (k ++ [T + 2 * c - (4 * n - 1)])%Z ++
    NearEnd.stairs i ++ NearEnd.E :: NearEnd.G (z - (2 * c + NearEnd.Z2 n + 9))%Z :: t'))).
  { intros H. split; [exact (proj2 (H (const 0))) | intros r; exact (proj1 (H r))]. }
  intros r.
  pose proof (Forall_inv_tail Hok) as Hok'. cbn [enc].
  replace ([0]^^(Z.to_nat g)) with ([0]^^32 ++ [0]^^(Z.to_nat (g - 32))) by (rewrite <- lpow_add; f_equal; lia).
  rewrite Str_app_assoc. eapply conj_run; [apply round_start|].
  edestruct (steps_sound _ _ Hs r) as (c' & S1 & x & ws & d0 & HInv & Hd0 & Hl & Hw & HT & Hz0 & Hwf & Hks & ->).
  { exists 33, [D2;D0;D1;D0;D1], D0. nf. repeat split; try discriminate; auto; try lia. }
  nf. apply (conj_run _ _ _ _ S1). clear S1 Hs.
  destruct (Z_of_nat_complete c Hc0) as [c' ->].
  assert (En: length ws = S i) by lia. subst n. pose proof (M_nat (length ws)) as HM.
  assert (Hv: (3 * (wv (ws ++ [d0]) + Z.of_nat c') = 2 * 4 ^ Z.of_nat (S (length ws)) - 5)%Z).
  { rewrite <- HM, Hc, Hw. replace (Z.of_nat (length ws)) with (Z.of_nat i + 1)%Z by lia. lia. }
  destruct (Overflow.cmQ TLone [] (or_intror eq_refl) eq_refl c' ws d0 (L (rev (map Z.to_nat k)) x) HInv Hd0 Hv) as [N [S2 C2]].
  replace (Z.of_nat i + 1)%Z with (Z.of_nat (S i)) in * by lia.
  pose proof (Z2_nat (S i) ltac:(lia)) as HZ.
  set (rest := (z - (2 * Z.of_nat c' + NearEnd.Z2 (Z.of_nat (S i)) + 9))%Z) in *.
  replace z with (2 * Z.of_nat c' + (Z.of_nat (Z2 (S i)) + (9 + rest)))%Z by lia. rewrite zs by lia.
  apply (conj_run _ _ _ _ (S2 ([0]^^(Z.to_nat (Z.of_nat (Z2 (S i)) + (9 + rest))) *> [1;1;1;1;1;1] *> enc t' r))).
  replace (Z.to_nat (Z.of_nat (Z2 (S i)) + (9 + rest))) with (Z2 (S i) + (9 + Z.to_nat rest)) by lia.
  rewrite lpow_add, (lpow_add _ 9), !Str_app_assoc.
  rewrite cls_app, cls_rep2 in C2. cbn [cls cl] in C2. rewrite En in C2 |- *. cbn [app]. unfold L. rewrite Overflow.oj.
  eapply conj_run; [apply (s2_run tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1 exitT fire2
    fire3_m fire3_1 turnL detach (S i) ltac:(lia) (S2T (rev (map Z.to_nat k)) PB) (x + N) 
    ([0]^^9 *> [0]^^(Z.to_nat rest) *> [1;1;1;1;1;1] *> enc t' r))|].
  rewrite <- S2T_app.
  change ([0]^^(Z.to_nat rest) *> [1;1;1;1;1;1] *> enc t' r) with (enc (NearEnd.G rest :: t') r).
  assert (EF: map Gn (rev (KS (S i) (x + N) ++ rev (map Z.to_nat k))) =
    NearEnd.gaps (k ++ [T + 2 * Z.of_nat c' - (4 * Z.of_nat (S i) - 1)])%Z ++ NearEnd.stairs i).
  { rewrite rev_app_distr, rev_involutive, map_app, KS_stairs. unfold NearEnd.gaps. rewrite map_app, <- app_assoc. f_equal.
    - clear -Hks. induction Hks as [|y k Hy _ IH]; [reflexivity|]. cbn [map]. rewrite IH. unfold Gn. do 2 f_equal. lia.
    - cbn [map app]. unfold Gn. do 2 f_equal. lia. }
  rewrite (app_assoc (NearEnd.gaps _)), <- EF.
  assert (HR: forall F, F <> [] -> 24 <= last F O -> RecT (S2T F PB <* [1;1]) TLone [] D3 ([0]^^9 *> enc (NearEnd.G rest :: t') r) -->*
      RS (enc (NearEnd.cut (map Gn (rev F) ++ NearEnd.E :: NearEnd.G rest :: t')) r) /\
      Forall gap_ok (NearEnd.cut (map Gn (rev F) ++ NearEnd.E :: NearEnd.G rest :: t'))).
  { intros F HF HF2. destruct (run_out F (NearEnd.G rest :: t') r HF HF2) as [R1 R2]. split; [exact R1|].
    apply R2. constructor; [cbn; lia | exact Hwf]. }
  apply HR; clear HR.
  - destruct (KS (S i) (x + N)) eqn:EK; [|discriminate]. pose proof (KS_stairs i (x + N)) as H. rewrite EK in H. discriminate.
  - assert (Hh: forall F : list nat, F <> [] -> last F O = hd O (rev F)).
    { intros F HF. destruct (exists_last HF) as [F0 [y ->]]. rewrite last_last, rev_app_distr. reflexivity. }
    rewrite Hh.
    2:{ destruct (KS (S i) (x + N)) eqn:EK; [|discriminate]. pose proof (KS_stairs i (x + N)) as H. rewrite EK in H. discriminate. }
    destruct (rev (KS (S i) (x + N) ++ rev (map Z.to_nat k))) as [|y l]; cbn [map] in EF.
    + destruct k; discriminate.
    + cbn [hd]. destruct k as [|k0 k]; cbn [app NearEnd.gaps map] in EF; unfold Gn in EF; apply NearEnd.Ginj in EF as [EF _]; cbn [app hd] in Hk; lia.
Qed.

(** ** The near-end law for the machine *)
Lemma cycles_sound m a b : NearEnd.cycles m a b -> Forall gap_ok a -> Forall gap_ok b /\ forall r, RS (enc a r) -->* RS (enc b r).
Proof.
  induction 1 as [a | m a b c H _ IH]; intros Ha; [split; [exact Ha | intros; finish]|].
  destruct (cycle_sound _ _ H Ha) as [Hb S1]. destruct (IH Hb) as [Hc S2].
  split; [exact Hc | intros r; follow S1; apply S2].
Qed.
Lemma gz_ok s N : (s = 1 \/ s = -1)%Z -> (0 <= N)%Z -> forall c y, (0 <= y)%Z ->
  (6 * (16 ^ Z.of_nat c * y) <= 5 * 4 ^ (N + 1) - 11 * N - 25)%Z -> Forall (Z.le 0) (NearEnd.gz s N y (S c)).
Proof.
  intros Hs HN. induction c as [|c IH]; intros y Hy H.
  - change (16 ^ Z.of_nat 0)%Z with 1%Z in H. constructor; [|constructor].
    pose proof (Z.mul_div_le (6 * N - 10 + s * (9 * y)) 5 ltac:(lia)).
    pose proof (Z.mod_pos_bound (6 * N - 10 + s * (9 * y)) 5 ltac:(lia)).
    pose proof (Z.div_mod (6 * N - 10 + s * (9 * y)) 5 ltac:(lia)). destruct Hs; subst s; lia.
  - rewrite NearEnd.p16s in H. pose proof (NearEnd.p16pos c) as Hp.
    change (NearEnd.gz s N y (S (S c))) with ((2 * 4 ^ (N + 1) + (6 * N - 10 + s * (9 * y)) / 5)%Z :: NearEnd.gz s N (16 * y) (S c)).
    constructor; [|apply IH; lia].
    assert (6 * y <= 5 * 4 ^ (N + 1) - 11 * N - 25)%Z by nia. clear H.
    pose proof (Z.mod_pos_bound (6 * N - 10 + s * (9 * y)) 5 ltac:(lia)).
    pose proof (Z.div_mod (6 * N - 10 + s * (9 * y)) 5 ltac:(lia)). destruct Hs; subst s; lia.
Qed.
Lemma gaps_ok l : Forall (Z.le 0) l -> Forall gap_ok (NearEnd.gaps l).
Proof. intros H. apply Forall_map. exact H. Qed.
Lemma stairs_ok i : Forall gap_ok (NearEnd.stairs i).
Proof.
  induction i as [|i IH]; constructor; [|exact IH]. cbn [gap_ok].
  pose proof (NearEnd.p4pos (Z.of_nat i + 2) ltac:(lia)). lia.
Qed.
Lemma tape_ok N T0 w0 ls : NearEnd.levels N T0 w0 ls -> forall d bs g t, (0 <= d)%Z -> (0 <= g)%Z -> Forall gap_ok t ->
  Forall gap_ok (NearEnd.tape d ls bs g t).
Proof.
  induction 1 as [N T0 w0 | N T0 w0 h T1 w1 ls He Hf He1 _ HE _ IH]; intros d bs g t Hd Hg Ht;
    [constructor; [cbn; lia | exact Ht]|].
  destruct bs as [|b bs]; [constructor; [cbn; lia | exact Ht]|].
  destruct He as (HN & _ & HNw & _).
  destruct (HE [] 0%Z []) as (T' & w' & _ & Hw' & HZ' & _). pose proof (NearEnd.Z2_eq N ltac:(lia)) as HZ.
  pose proof (NearEnd.p4pos (N + 1) ltac:(lia)) as Hp4.
  destruct Hf as [Hf _].
  assert (Hf2: (6 * (16 ^ Z.of_nat h * (16 * (N + 10))) <= 5 * 4 ^ (N + 1) - 11 * N - 25)%Z).
  { rewrite NearEnd.p16s in Hf. pose proof (NearEnd.p16pos h).
    assert (0 <= 16 ^ Z.of_nat h * (N + 10))%Z by (apply Z.mul_nonneg_nonneg; lia). lia. }
  cbn [NearEnd.tape NearEnd.ld]. constructor.
  { destruct b; unfold NearEnd.lead; cbn [gap_ok NearEnd.lN NearEnd.lw]; lia. }
  apply Forall_app. split.
  - destruct b; unfold NearEnd.group; cbn [NearEnd.lN NearEnd.lh].
    + unfold NearEnd.odd_group. repeat (apply Forall_app; split).
      * apply gaps_ok, gz_ok; [right; reflexivity | lia | lia | exact Hf].
      * apply stairs_ok.
      * repeat constructor.
    + apply gaps_ok, gz_ok; [left; reflexivity | lia | lia | exact Hf2].
  - apply IH; [|exact Hg | exact Ht]. destruct b; lia.
Qed.
Lemma start_ok ls bits g t : NearEnd.start ls -> (0 <= g)%Z -> Forall gap_ok t -> Forall gap_ok (NearEnd.tape_of ls bits g t).
Proof.
  intros Hl Hg Ht. destruct bits as [|b bs]; [constructor|]. unfold NearEnd.tape_of, NearEnd.near. apply Forall_app. split.
  - destruct b; unfold NearEnd.front.
    + repeat (apply Forall_app; split); [apply gaps_ok; repeat constructor; lia | apply stairs_ok | repeat constructor].
    + apply gaps_ok; repeat constructor; lia.
  - eapply tape_ok; [exact Hl | destruct b; lia | exact Hg | exact Ht].
Qed.

(** One restart of the machine adds 1 to the bits; the tape r behind the gap g of the last mark is never read. *)
Theorem machine_adds_one ls bits g t r : NearEnd.start ls -> length bits = S (length ls) -> In false bits ->
  (11 <= g)%Z -> Forall gap_ok t ->
  RS (enc (NearEnd.tape_of ls bits g t) r) -->* RS (enc (NearEnd.tape_of ls (NearEnd.inc bits) g t) r).
Proof.
  intros Hl Hb Hin Hg Ht. apply cycle_sound; [apply NearEnd.restart_adds_one; assumption|]. apply start_ok; [exact Hl | lia | exact Ht].
Qed.

(** For any number m of full levels: 2^(m+1) - 1 restarts of the machine count from all even to all odd. *)
Theorem machine_near_end_law m : exists ls, length ls = m /\ NearEnd.start ls /\ forall g r, (11 <= g)%nat ->
  RS (enc (NearEnd.tape_of ls (repeat false (S m)) (Z.of_nat g) []) r) -->* RS (enc (NearEnd.tape_of ls (repeat true (S m)) (Z.of_nat g) []) r).
Proof.
  destruct (NearEnd.near_end_law m) as (ls & Hm & Hl & H). exists ls. split; [exact Hm|]. split; [exact Hl|].
  intros g r Hg. eapply cycles_sound; [apply H; lia|]. apply start_ok; [exact Hl | lia | constructor].
Qed.

(** The filling law for the machine: the tapes are those of [Fill.level_fills], c = 2^(length ls + 1) restarts lie between
    them, and r is any tape behind the listed gaps. *)
Lemma put_ok ls bits N w0 m t : NearEnd.start ls -> NearEnd.entry N w0 -> Fill.fits N m -> Forall gap_ok t ->
  Forall gap_ok (Fill.put ls bits (Fill.ev N w0 m t)) /\ Forall gap_ok (Fill.put ls bits (Fill.od N w0 m t)).
Proof.
  intros Hl (HN & _ & Hw & _) Hf Ht. unfold Fill.fits in Hf. pose proof (NearEnd.p4big N HN) as Hb. pose proof (NearEnd.p4s N).
  assert (Hc: m = O \/ exists c, m = S c) by (destruct m; eauto).
  assert (HP: (0 <= 16 ^ Z.of_nat m * (N + 10))%Z) by (apply Z.mul_nonneg_nonneg; [pose proof (NearEnd.p16pos m)|]; lia).
  split; (apply start_ok; [exact Hl | lia|]); apply Forall_app; split; try exact Ht.
  - unfold NearEnd.even_group. destruct Hc as [-> | [c ->]]; [constructor|]. rewrite NearEnd.p16s in *.
    apply gaps_ok, gz_ok; [left; reflexivity | lia | lia | lia].
  - unfold Fill.odd_marks. repeat (apply Forall_app; split); [|apply stairs_ok | repeat constructor].
    destruct Hc as [-> | [c ->]]; [constructor|]. rewrite NearEnd.p16s in *.
    apply gaps_ok, gz_ok; [right; reflexivity | lia | lia | lia].
Qed.
Theorem machine_level_fills ls : NearEnd.start ls -> exists N w0 l, NearEnd.start (ls ++ [l]) /\ NearEnd.lN l = N /\
  (N + 3 = 2 ^ (Z.of_nat (length ls) + 4))%Z /\
  (forall m g t r, m <= NearEnd.lh l -> (Fill.takes N m <= g)%Z -> (0 <= g)%Z -> Forall gap_ok t ->
     RS (enc (Fill.put ls (Fill.zeros ls) (Fill.ev N w0 m (NearEnd.G g :: t))) r) -->*
     RS (enc (Fill.put ls (Fill.zeros ls) (Fill.od N w0 (S m) (NearEnd.G (g - Fill.takes N m) :: t))) r)) /\
  (forall m g t, m <= NearEnd.lh l -> (11 <= g)%Z -> Forall gap_ok t -> exists T1 w1, forall out,
     Fill.leaves T1 w1 (2 * N + 2) (g - 11) t out -> (exists g' t', out = NearEnd.G g' :: t' /\ (Fill.takes N m + 11 <= g')%Z) /\
     forall r, RS (enc (Fill.put ls (Fill.zeros ls) (Fill.od N w0 m (NearEnd.G g :: t))) r) -->*
     RS (enc (Fill.put ls (Fill.zeros ls) (Fill.ev N w0 m out)) r)) /\
  (forall g t, Fill.put ls (Fill.zeros ls) (Fill.od N w0 (S (NearEnd.lh l)) (NearEnd.G g :: t)) =
     NearEnd.tape_of (ls ++ [l]) (Fill.zeros ls ++ [true]) g t).
Proof.
  intros Hl. destruct (Fill.level_fills ls Hl) as (N & w0 & l & Hs & Hn & HN & He & Hf & H1 & H2 & H3).
  exists N, w0, l. split; [exact Hs|]. split; [exact Hn|]. split; [exact HN|]. split; [|split; [|exact H3]].
  - intros m g t r Hm Hg Hg0 Ht. apply (cycles_sound _ _ _ (H1 m g t Hm Hg)). apply put_ok; auto.
  - intros m g t Hm Hg Ht. destruct (H2 m g t Hm Hg) as (T1 & w1 & H). exists T1, w1. intros out Hout.
    destruct (H out Hout) as [HC HR]. split; [exact HR|]. apply (cycles_sound _ _ _ HC). apply put_ok; auto.
    constructor; [cbn; lia | exact Ht].
Qed.

(** The law of [Emerge.level_emerges] for the machine: from any gaps behind k full levels, as long as the round model goes on,
    the machine reaches the restart tape on which the next level has m exact odd marks. *)
Theorem machine_level_emerges ls : NearEnd.start ls -> exists N w0 l, NearEnd.start (ls ++ [l]) /\ NearEnd.lN l = N /\
  (N + 3 = 2 ^ (Z.of_nat (length ls) + 4))%Z /\
  forall g t s m y, (11 <= g)%Z -> Forall gap_ok t ->
    (s = 1%nat /\ (2 * w0 + 4 * N + 21 <= g)%Z) \/ (s = 2%nat /\ (g <= 2 * w0 - 2 * N)%Z) -> m <= S (NearEnd.lh l) ->
    NearEnd.cycles ((2 * m + s) * 2 ^ S (length ls)) (NearEnd.tape_of ls (Fill.zeros ls) g t) y ->
    exists R, y = Fill.put ls (Fill.zeros ls) (Emerge.odR N w0 m R) /\
      forall r, RS (enc (NearEnd.tape_of ls (Fill.zeros ls) g t) r) -->* RS (enc y r).
Proof.
  intros Hl. destruct (@Emerge.level_emerges Emerge.pure ls Hl) as (N & w0 & l & Hs & Hn & HN & H).
  exists N, w0, l. split; [exact Hs|]. split; [exact Hn|]. split; [exact HN|]. intros g t s m y Hg Ht Hs1 Hm Hy.
  destruct (H g t s m y Hg Hs1 Hm (Emerge.cycles_A _ _ _ Hy)) as (R & E & _). exists R. split; [exact E|].
  apply (cycles_sound _ _ _ Hy). apply start_ok; [exact Hl | lia | exact Ht].
Qed.

(** [Grow.levels_grow] for the machine: whatever stands behind the full levels ls, within q restarts the machine reaches a
    tape with K more full levels, unless the round model stops before that. *)
Theorem machine_levels_grow ls K : NearEnd.start ls -> exists ls' q, NearEnd.start ls' /\ length ls' = (length ls + K)%nat /\
  forall g t y, (11 <= g)%Z -> Forall gap_ok t -> NearEnd.cycles q (NearEnd.tape_of ls (Fill.ones ls) g t) y ->
  exists g' t', (11 <= g')%Z /\
    forall r, RS (enc (NearEnd.tape_of ls (Fill.ones ls) g t) r) -->* RS (enc (NearEnd.tape_of ls' (Fill.ones ls') g' t') r).
Proof.
  intros Hl. destruct (@Grow.levels_grow Emerge.pure K ls Hl) as (ls' & q & Hl' & Hlen & H). exists ls', q. split; [exact Hl'|]. split; [exact Hlen|].
  intros g t y Hg Ht Hy. destruct (H g t y Hg (Emerge.cycles_A _ _ _ Hy)) as (i & g' & t' & _ & Hg' & HC). apply Emerge.cycles_pure in HC. exists g', t'. split; [exact Hg'|].
  apply (cycles_sound _ _ _ HC). apply start_ok; [exact Hl | lia | exact Ht].
Qed.
End HoldRound.
Print Assumptions HoldRound.cycle_sound.
Print Assumptions HoldRound.machine_adds_one.
Print Assumptions HoldRound.machine_near_end_law.
Print Assumptions HoldRound.machine_level_fills.
Print Assumptions HoldRound.machine_level_emerges.
Print Assumptions HoldRound.machine_levels_grow.
