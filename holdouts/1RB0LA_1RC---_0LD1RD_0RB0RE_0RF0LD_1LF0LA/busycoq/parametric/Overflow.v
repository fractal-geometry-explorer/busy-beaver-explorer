(* Overflow inside a gap of a lone-top round, with the trail written exactly:
   from the full counter 2^(a+2)|1 on S2T ks <* 11 <* 1^x, I increments (2a+9 <= I <= 4^(a+2)) give a new trail
   block x + 3a + 15 and a counter of a+1 digits, with cell bookkeeping (LeadDesc.lead_partial plus cells). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD Middle LeadDesc.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Module Overflow.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition s2c := LeadDesc.s2c.
Definition csQ := LeadDesc.csQ.
Definition incKQo := LeadDesc.incKQo.

Lemma lead_cells a I l0 r: (2 * a + 9 <= I)%nat -> (I <= 4 ^ S (S a))%nat ->
  exists L d0 R, RecT l0 TLone (repeat D2 (S (S a))) D1 ([0]^^(2 * I) *> r) -->*
      RecT (l0 <* [1]^^9 <* [1]^^(3 * S a) <* EXT <* [1]^^R) TLone L d0 r /\
    Inv L d0 /\ d0 <> Dm /\ length L = S a /\
    (3 * wv (L ++ [d0]) = 3 * Z.of_nat I - 5 - 4 ^ Z.of_nat (S (S a)))%Z /\
    (9 + 3 * S a + 9 + R + cls (L ++ [d0]) = 7 * a + 22 + 2 * I)%nat.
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
    as (L2 & d2 & N & Hrun & HI2' & Hd2 & Hl2 & Hv2 & Hc2 & _).
  exists L2, d2, (N + R)%nat. split; [|split; [exact HI2'|split; [exact Hd2|split; [|split]]]].
  - replace (2 * I)%nat with (10 + 2 * T + 2 * j)%nat by (unfold j; lia).
    rewrite !zeros_split.
    follow (csQ TLone [] a l0 ([0]^^(2 * T) *> [0]^^(2 * j) *> r) Hdt eq_refl).
    follow (S1 ([0]^^(2 * j) *> r)).
    cbn [app] in Hrun. follow Hrun. rewrite ones_sides. finish.
  - rewrite Hl2, Hl. lia.
  - rewrite Hv2. unfold j. rewrite !Nat2Z.inj_sub by lia. lia.
  - cbn [cls cl app] in Hcl. unfold j in Hc2. lia.
Qed.

(* the trail view: S2T ks 0inf <* [1;1] <* [1]^^x *)
Lemma ones_app a b: [1]^^a ++ [1]^^b = [1]^^(a + b).
Proof. rewrite lpow_add. reflexivity. Qed.
Lemma trail_ext ks x y R: S2T ks 0inf <* [1;1] <* [1]^^x <* [1]^^y <* EXT <* [1]^^R =
  S2T ((x + y + 3) :: ks) 0inf <* [1;1] <* [1]^^R.
Proof.
  cbn [S2T]. set (l := S2T ks 0inf).
  assert (E: ([1;1;0;1;1;0;1;1;1] : list Sym) ++ [1]^^y ++ [1]^^x ++ [1;1] = [1;1] ++ [0;1;1;0] ++ [1]^^(S (S (x + y + 3)))).
  { change ([1;1;0;1;1;0;1;1;1] : list Sym) with (([1;1;0;1;1;0] : list Sym) ++ [1]^^3). change ([1;1] : list Sym) with (([1] : list Sym)^^2).
    rewrite <- !app_assoc, !ones_app. change ([1]^^2 ++ 0 :: 1 :: 1 :: 0 :: [1]^^S (S (x + y + 3))) with (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: [1]^^S (S (x + y + 3))). cbn [app]. replace (3 + (y + (x + 2)))%nat with (S (S (x + y + 3))) by lia. reflexivity. }
  rewrite !side_app. unfold EXT. rewrite <- !app_assoc. f_equal. f_equal. exact E.
Qed.

Lemma oj (l : side) a b: l <* [1]^^a <* [1]^^b = l <* [1]^^(a + b).
Proof. rewrite side_app, ones_app, Nat.add_comm. reflexivity. Qed.
Definition cmQ := count_maxQ tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0.

(* a gap in which the counter overflows once: c increments to the maximum 2^(a+2)|1, then I more *)
Theorem overflow_gap ks x ws d0 c I a r: length ws = S (S a) -> Inv ws d0 -> d0 <> Dm ->
  (3 * (wv (ws ++ [d0]) + Z.of_nat c) = 2 * 4 ^ Z.of_nat (S (S (S a))) - 5)%Z ->
  (2 * a + 9 <= I)%nat -> (I <= 4 ^ S (S a))%nat ->
  exists L d1 N R, RecT (S2T ks 0inf <* [1;1] <* [1]^^x) TLone ws d0 ([0]^^(2 * c) *> [0]^^(2 * I) *> r) -->*
      RecT (S2T ((x + N + 3 * a + 15) :: ks) 0inf <* [1;1] <* [1]^^R) TLone L d1 r /\
    Inv L d1 /\ d1 <> Dm /\ length L = S a /\
    (3 * wv (L ++ [d1]) = 3 * Z.of_nat I - 5 - 4 ^ Z.of_nat (S (S a)))%Z /\
    (N + 7 * a + 22 = cls (ws ++ [d0]) + 2 * c)%nat /\
    (9 + 3 * S a + 9 + R + cls (L ++ [d1]) = 7 * a + 22 + 2 * I)%nat.
Proof.
  intros Hl HI Hd0 Hv HI1 HI2.
  assert (Hdt: dtop TLone) by (right; reflexivity).
  destruct (cmQ TLone [] Hdt eq_refl c ws d0 (S2T ks 0inf <* [1;1] <* [1]^^x) HI Hd0 ltac:(rewrite Hl; exact Hv)) as [N [S1 C1]].
  destruct (lead_cells a I (S2T ks 0inf <* [1;1] <* [1]^^x <* [1]^^N) r HI1 HI2) as [L [d1 [R [S2 [HL [Hd1 [L2 [V2 C2]]]]]]]].
  exists L, d1, N, R. split.
  - follow (S1 ([0]^^(2 * I) *> r)). rewrite Hl. cbn [app] in S2. follow S2.
    rewrite (oj _ 9 (3 * S a)). rewrite (oj _ x N). rewrite trail_ext.
    replace (x + N + (9 + 3 * S a) + 3)%nat with (x + N + 3 * a + 15)%nat by lia. finish.
  - split; [exact HL|]. split; [exact Hd1|]. split; [exact L2|]. split; [exact V2|]. split; [|exact C2].
    rewrite Hl in C1. rewrite cls_app, cls_rep2 in C1. cbn [cls cl] in C1. lia.
Qed.
End Overflow.
Print Assumptions Overflow.overflow_gap.
