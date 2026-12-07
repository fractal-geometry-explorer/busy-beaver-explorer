(* A partial descent level of the lone-top counter of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA:
   from the maximum 2^N|1 (N = a+2), I incs with 2a+9 <= I <= 4^N: the top digit detaches (trail EXT) and the
   counter, now N-1 digits, holds value M(N) + I - 3*4^N (3*value = 3I - 5 - 4^N), with the invariant.
   busycoq's s2_phase is the case I = 4^N; this is its prefix, so a marker can arrive mid-level. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD Middle.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Module LeadDesc.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition s2c := s2_climb tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0.
Definition csQ := climb_startQ tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach.
Definition incKQo := incKQ tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0.

Lemma lead_partial a I l0 r: (2 * a + 9 <= I)%nat -> (I <= 4 ^ S (S a))%nat ->
  exists L d0 R, RecT l0 TLone (repeat D2 (S (S a))) D1 ([0]^^(2 * I) *> r) -->*
      RecT (l0 <* [1]^^9 <* [1]^^(3 * S a) <* EXT <* [1]^^R) TLone L d0 r /\
    Inv L d0 /\ d0 <> Dm /\ length L = S a /\
    (3 * wv (L ++ [d0]) = 3 * Z.of_nat I - 5 - 4 ^ Z.of_nat (S (S a)))%Z.
Proof.
  intros HI1 HI2.
  assert (Hdt: dtop TLone) by (right; reflexivity).
  destruct (s2c (S (2 * a + 2)) a [Dm] D2 (l0 <* [1]^^9) ltac:(cbn [par]; lia) inv_m2 ltac:(discriminate)
    ltac:(exists Dm; split; [left; reflexivity | discriminate])) as [T [L' [d' [R [S1 [HI' [Hd' [Hl [HT [Hlv Hcl]]]]]]]]]].
  cbn [length] in Hl. change (lv ([Dm] ++ [D2])) with 10%Z in Hlv.
  set (j := (I - 5 - T)%nat).
  assert (Hw: (3 * wv (L' ++ [d']) = 10 + 3 * Z.of_nat T - 4 ^ Z.of_nat (S (S a)))%Z).
  { unfold lv in Hlv. rewrite length_app, Hl in Hlv. cbn [length] in Hlv.
    replace (a + 1 + 1)%nat with (S (S a)) in Hlv by lia. lia. }
  assert (HZ: Z.of_nat (4 ^ S (S a)) = (4 ^ Z.of_nat (S (S a)))%Z) by (rewrite Nat2Z.inj_pow; reflexivity).
  assert (Hcap: (3 * (wv (L' ++ [d']) + Z.of_nat j) < 2 * (4 ^ Z.of_nat (S (length L')) - 1))%Z).
  { rewrite Hl. replace (S (a + 1)) with (S (S a)) by lia. unfold j. rewrite !Nat2Z.inj_sub by lia. lia. }
  destruct (incKQo TLone [] Hdt eq_refl j L' d' (l0 <* [1]^^9 <* [1]^^(3 * S a) <* EXT <* [1]^^R) r HI' Hd' Hcap)
    as (L2 & d2 & N & Hrun & HI2' & Hd2 & Hl2 & Hv2 & _ & _).
  exists L2, d2, (N + R)%nat. split; [|split; [exact HI2'|split; [exact Hd2|split]]].
  - replace (2 * I)%nat with (10 + 2 * T + 2 * j)%nat by (unfold j; lia).
    rewrite !zeros_split.
    follow (csQ TLone [] a l0 ([0]^^(2 * T) *> [0]^^(2 * j) *> r) Hdt eq_refl).
    follow (S1 ([0]^^(2 * j) *> r)).
    cbn [app] in Hrun. follow Hrun. rewrite ones_sides. finish.
  - rewrite Hl2, Hl. lia.
  - rewrite Hv2. unfold j. rewrite !Nat2Z.inj_sub by lia. lia.
Qed.

(* marker step from any low digit d0 <> m (Middle.marker_step is the case d0 = 0) *)
Lemma marker_gen tp Q ws d0 K l0 r: dtop tp -> count3 Q = O -> Inv ws d0 -> d0 <> Dm ->
  (3 * (wv (ws ++ [d0]) + Z.of_nat K) < 2 * (4 ^ Z.of_nat (S (length ws)) - 1))%Z ->
  Z.modulo (wv (ws ++ [d0]) + Z.of_nat K) 4 = 2%Z ->
  exists ws' N, RecT l0 tp (Q ++ ws) d0 ([0]^^(2 * K) *> [0;0;1;1;1;1;1;1] *> r) -->*
      RecT (l0 <* [1]^^N) tp ((Q ++ ws') ++ [D3]) D0 r /\
    Inv (ws' ++ [D3]) D0 /\ length ws' = length ws /\ wv (ws' ++ [D2]) = (wv (ws ++ [d0]) + Z.of_nat K)%Z.
Proof.
  intros Hdt HQ HI Hdm0 Hcap Hmod.
  assert (Htp: topok tp) by (destruct Hdt as [-> | ->]; unfold topok; auto).
  destruct (incKQo tp Q Hdt HQ K ws d0 l0 ([0;0;1;1;1;1;1;1] *> r) HI Hdm0 Hcap)
    as (ws' & d0' & N & Hrun & HI' & Hdm & Hlen & Hwv & _ & _).
  assert (Hd: d0' = D2).
  { rewrite wv_snoc in Hwv. rewrite <- Hwv in Hmod.
    destruct d0'; cbn [dv] in Hmod; try reflexivity; exfalso; [apply Hdm; reflexivity| | | ];
    rewrite Z.add_comm, Z.mul_comm, Z_mod_plus_full in Hmod; cbn in Hmod; discriminate. }
  subst d0'.
  exists ws', N. split; [|split; [apply absorb_inv; exact HI'|split; [exact Hlen|exact Hwv]]].
  follow Hrun. follow (Middle.inc_absorb (l0 <* [1]^^N) tp (Q ++ ws') r Htp). finish.
Qed.
End LeadDesc.
Print Assumptions LeadDesc.lead_partial.
Print Assumptions LeadDesc.marker_gen.
