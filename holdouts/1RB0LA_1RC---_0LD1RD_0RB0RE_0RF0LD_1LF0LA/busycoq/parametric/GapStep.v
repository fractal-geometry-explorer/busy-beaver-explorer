(* One gap of a lone-top round without overflow, in busycoq's RecT terms (standard digits at both ends):
   even gap 0^(2I) 1^6 (increments, absorb) and odd gap 0^(2I+1) 1^6 followed by 0^4 0^(2K) of the next gap
   (increments, borrow with extended digits, absorb, K >= 2n+5 increments that clear the extra digit). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr OddX OddX2 Climb MarkX Bridge.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module GapStep.
Import Ours RPX RPXE IncX IncX2 OddX OddX2 Climb MarkX Bridge.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition incKQo := incKQ tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0.
Definition rabs := recT_absorb tm absorb.

Lemma capx_wv n: capx n = wv (repeat D2 n).
Proof. unfold capx. rewrite <- wvx_map, map_repeat. reflexivity. Qed.
Lemma wv_rep2 n: (3 * wv (repeat D2 n) = 2 * (4 ^ Z.of_nat n - 1))%Z.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite rep_snoc, wv_snoc. cbn [dv].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Theorem even_gap tp ws d0 I l0 r: dtop tp -> Inv ws d0 -> d0 <> Dm ->
  (3 * (wv (ws ++ [d0]) + Z.of_nat I) < 2 * (4 ^ Z.of_nat (S (length ws)) - 1))%Z ->
  exists ws2 N, RecT l0 tp ws d0 ([0]^^(2 * I) *> [1;1;1;1;1;1] *> r) -->* RecT (l0 <* [1]^^N) tp ws2 D0 r /\
    Inv ws2 D0 /\ length ws2 = S (length ws) /\ wv (ws2 ++ [D0]) = (4 * (wv (ws ++ [d0]) + Z.of_nat I))%Z /\
    N + cls (ws2 ++ [D0]) = cls (ws ++ [d0]) + 2 * I + 6.
Proof.
  intros Hdt HI Hd0 Hcap.
  destruct (incKQo tp [] Hdt eq_refl I ws d0 l0 ([1;1;1;1;1;1] *> r) HI Hd0 Hcap)
    as (ws1 & d1 & N & Hrun & HI1 & Hd1 & L1 & V1 & C1 & _).
  exists (ws1 ++ [d1]), N. split.
  - cbn [app] in Hrun. follow Hrun. apply rabs.
  - split; [apply absorb_inv; exact HI1|]. split; [rewrite length_app, L1; cbn; lia|].
    split; [rewrite wv_snoc, V1; cbn [dv]; lia|]. rewrite cls_app. cbn [cls cl]. lia.
Qed.

Lemma divmod4 w d: (0 <= d < 4)%Z -> ((4 * w + d) mod 4 = d /\ (4 * w + d) / 4 = w)%Z.
Proof.
  intros H. split.
  - rewrite Z.add_comm, Z.mul_comm, Z_mod_plus_full. apply Z.mod_small. lia.
  - rewrite Z.add_comm, Z.mul_comm, Z_div_plus_full by lia. rewrite Z.div_small by lia. lia.
Qed.

(* non-degeneracy of the odd marker, on the counter value V (n = digits above the low digit) *)
Definition NDv (V : Z) (n : nat) : Prop :=
  (V mod 4 = 0 -> 3 * (V / 4) + 4 ^ Z.of_nat n <> 1 /\ 6 * (V / 4) <> 4 ^ Z.of_nat n + 2)%Z /\
  (V mod 4 = 3 -> 6 * (V / 4) <> 4 ^ Z.of_nat n - 4)%Z.

Theorem odd_gap_full tp ws d0 I K l0 r: dtop tp -> ws <> [] -> Inv ws d0 -> d0 <> Dm ->
  (3 * (wv (ws ++ [d0]) + Z.of_nat I) < 2 * (4 ^ Z.of_nat (S (length ws)) - 1))%Z ->
  NDv (wv (ws ++ [d0]) + Z.of_nat I) (length ws) ->
  2 * length ws + 5 <= K ->
  (4 * (wv (ws ++ [d0]) + Z.of_nat I - 2) + Z.of_nat K < capx (S (S (length ws))))%Z ->
  exists ws2 d2 N, RecT l0 tp ws d0 ([0]^^(2 * I) *> [0;1;1;1;1;1;1;0;0;0;0] *> [0]^^(2 * K) *> r) -->*
      RecT (l0 <* [1]^^N) tp ws2 d2 r /\
    Inv ws2 d2 /\ d2 <> Dm /\ length ws2 = S (length ws) /\
    wv (ws2 ++ [d2]) = (4 * (wv (ws ++ [d0]) + Z.of_nat I - 2) + Z.of_nat K)%Z /\
    N + cls (ws2 ++ [d2]) = cls (ws ++ [d0]) + 2 * I + 11 + 2 * K.
Proof.
  intros Hdt Hne HI Hd0 Hcap Hnd HK Hcap2.
  assert (Htp: topok tp) by (destruct Hdt as [-> | ->]; unfold topok; auto).
  destruct (incKQo tp [] Hdt eq_refl I ws d0 l0 ([0;1;1;1;1;1;1;0;0;0;0] *> [0]^^(2 * K) *> r) HI Hd0 Hcap)
    as (ws1 & d1 & N1 & Hrun & HI1 & Hd1 & L1 & V1 & C1 & _).
  assert (Hne1: ws1 <> []) by (intros E; subst ws1; destruct ws; [contradiction | discriminate]).
  assert (Hnd1: nondeg (map Sd ws1) d1).
  { apply nondeg_map; rewrite L1; intros ->; rewrite wv_snoc in V1; cbn [dv] in V1; rewrite <- V1 in Hnd;
    destruct Hnd as [Hn0 Hn3].
    - destruct (divmod4 (wv ws1) 0 ltac:(lia)) as [M D]. specialize (Hn0 M). rewrite D in Hn0. exact Hn0.
    - destruct (divmod4 (wv ws1) 3 ltac:(lia)) as [M D]. specialize (Hn3 M). rewrite D in Hn3. exact Hn3. }
  destruct (odd_gap tp ws1 d1 K (l0 <* [1]^^N1) r Htp Hne1 HI1 Hd1 Hnd1 ltac:(lia) ltac:(rewrite V1, L1; lia))
    as [ws2 [d2 [N2 [S2 [HI2 [Hd2 [L2 [V2 C2]]]]]]]].
  exists ws2, d2, (N2 + N1). split.
  - cbn [app] in Hrun. follow Hrun. follow S2. rewrite side_app, <- lpow_add. finish.
  - split; [exact HI2|]. split; [exact Hd2|]. split; [lia|]. split; [rewrite V2, V1; lia | lia].
Qed.
End GapStep.
Print Assumptions GapStep.even_gap.
Print Assumptions GapStep.odd_gap_full.
