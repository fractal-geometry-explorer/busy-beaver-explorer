(* Overflow with few increments before the next even marker (lone-top counter 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA).
   Overflow.v needs I >= 2a+9 because the climb after the overflow (s2_climb) may take up to 2a+3 increments.
   s2_part stops the climb after any number m of increments; over_even_small lets an even marker arrive
   mid-climb (I >= 5) and the climb finish in the next gap. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD Middle LeadDesc Overflow GapStep.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Module OverSmall.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Definition iis := iinc_sound tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach.
Definition s2d := s2_det tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0.

Lemma s2_part m: forall b L d0 l0, Inv L d0 -> d0 <> Dm -> (exists d, In d L /\ d <> D2) ->
  (exists T L' d' R, T <= m /\ (forall r, RecT l0 TLone (U b 0 ++ L) d0 ([0]^^(2 * T) *> r) -->*
      RecT (l0 <* [1]^^(3 * S b) <* EXT <* [1]^^R) TLone L' d' r) /\
    Inv L' d' /\ d' <> Dm /\ length L' = b + length L /\
    lv (L' ++ [d']) = (lv (L ++ [d0]) + 3 * Z.of_nat T)%Z /\
    3 * S b + R + cls (L' ++ [d']) = 7 * b + cls (L ++ [d0]) + 2 * T) \/
  (exists b' L' d', b' <= b /\ (forall r, RecT l0 TLone (U b 0 ++ L) d0 ([0]^^(2 * m) *> r) -->*
      RecT (l0 <* [1]^^(3 * (b - b'))) TLone (U b' 0 ++ L') d' r) /\
    Inv L' d' /\ d' <> Dm /\ (exists d, In d L' /\ d <> D2) /\ b' + length L' = b + length L /\
    lv (L' ++ [d']) = (lv (L ++ [d0]) + 3 * Z.of_nat m)%Z /\
    cls (L' ++ [d']) = 4 * (b - b') + cls (L ++ [d0]) + 2 * m).
Proof.
  induction m as [|m IH]; intros b L d0 l0 HI Hd0 Hx.
  - right. exists b, L, d0. split; [lia|]. split.
    + intros r. rewrite Nat.sub_diag. cbn [lpow Nat.mul]. finish.
    + repeat split; auto; lia.
  - assert (Hdt: dtop TLone) by (right; reflexivity). assert (Htp: topok TLone) by (unfold topok; auto).
    destruct (iinc_exists TLone L d0 Hdt HI Hd0 (fun _ => Hx)) as [L1 [d1 [N [HII [HI1 [Hd1 [Hl [Hv Hc]]]]]]]].
    destruct (iinc_liftg (ctxW b) (fun _ => []) b _ _ _ _ _ _ HII (ctxW_ok TLone b) Hdt HI) as [k [Hk [Hfast [Hslow Hlift]]]].
    rewrite lpow1_length in Hk. subst N.
    assert (Elv: lv (L1 ++ [d1]) = (lv (L ++ [d0]) + 3)%Z) by (unfold lv; rewrite Hv, !length_app, Hl; cbn [length]; lia).
    destruct (Nat.le_gt_cases k b) as [Hkb | Hkb].
    + pose proof (Hlift O ltac:(lia)) as HL. unfold ctxW in HL. rewrite Nat.sub_0_r, Nat.add_0_l, TR_nil in HL.
      assert (Hx1: exists d, In d (repeat Dm k ++ L1) /\ d <> D2).
      { destruct k as [|k]; [rewrite (iinc_nil _ _ _ _ _ _ HII eq_refl); exact Hx | exists Dm; split; [left; reflexivity | discriminate]]. }
      assert (S0: forall r, RecT l0 TLone (U b 0 ++ L) d0 ([0;0] *> r) -->*
          RecT (l0 <* [1]^^(3 * k)) TLone (U (b - k) 0 ++ (repeat Dm k ++ L1)) d1 r).
      { intros r. follow (iis _ _ _ _ _ _ l0 r HL Htp).
        replace (U (b - k) k ++ L1) with (U (b - k) 0 ++ (repeat Dm k ++ L1))
          by (unfold U; cbn [repeat]; rewrite <- !app_assoc; reflexivity). finish. }
      destruct (IH (b - k) (repeat Dm k ++ L1) d1 (l0 <* [1]^^(3 * k)) (inv_dm k L1 d1 HI1) Hd1 Hx1)
        as [[T [L' [d' [R [HT [S1 [HI' [Hd' [HlL [Hlv Hcl]]]]]]]]]] | [b' [L' [d' [Hb' [S1 [HI' [Hd' [Hx' [HlL [Hlv Hcl]]]]]]]]]]].
      * left. exists (S T), L', d', R. split; [lia|]. split.
        -- intros r. replace (2 * S T) with (S (S (2 * T))) by lia. change ([0]^^(S (S (2 * T))) *> r) with ([0;0] *> [0]^^(2 * T) *> r). follow (S0 ([0]^^(2 * T) *> r)).
           replace (l0 <* [1]^^(3 * S b)) with (l0 <* [1]^^(3 * k) <* [1]^^(3 * S (b - k)))
             by (rewrite ones_sides; f_equal; f_equal; lia).
           apply S1.
        -- rewrite <- app_assoc, lv_dm in Hlv. rewrite <- app_assoc, (cls_app (repeat Dm k)), cls_dm in Hcl.
           rewrite length_app, repeat_length, Hl in HlL.
           repeat split; auto; [lia | rewrite Hlv, Elv; lia | lia].
      * right. exists b', L', d'. split; [lia|]. split.
        -- intros r. replace (2 * S m) with (S (S (2 * m))) by lia. change ([0]^^(S (S (2 * m))) *> r) with ([0;0] *> [0]^^(2 * m) *> r). follow (S0 ([0]^^(2 * m) *> r)).
           follow (S1 r). rewrite ones_sides. replace (3 * (b - k - b') + 3 * k) with (3 * (b - b')) by lia. finish.
        -- rewrite <- app_assoc, lv_dm in Hlv. rewrite <- app_assoc, (cls_app (repeat Dm k)), cls_dm in Hcl.
           rewrite length_app, repeat_length, Hl in HlL.
           repeat split; auto; [lia | rewrite Hlv, Elv; lia | lia].
    + left. exists 1%nat, (repeat Dm b ++ L1), d1, (3 * (k - S b)). split; [lia|]. split.
      * intros r. change ([0]^^(2 * 1) *> r) with ([0;0] *> r). apply (s2d b L d0 L1 d1 k l0 r HII HI Hkb).
      * split; [apply inv_dm; exact HI1|]. split; [exact Hd1|].
        split; [rewrite length_app, repeat_length, Hl; reflexivity|].
        rewrite <- app_assoc, lv_dm, (cls_app (repeat Dm b)), cls_dm. split; [rewrite Elv; lia | lia].
Qed.

Definition csQ := LeadDesc.csQ.
Definition s2c := LeadDesc.s2c.
Definition incKQo := LeadDesc.incKQo.

(* overflow with only I >= 5 increments before an even marker: the climb is finished (case A) or cut by the
   marker (case B, the marker is absorbed as a new low digit and the climb resumes in the next gap of K >= 2a+2) *)
Lemma lead_even a I K l0 r: (5 <= I)%nat -> (I <= 4 ^ S (S a))%nat -> (2 * a + 2 <= K)%nat ->
  (12 * Z.of_nat I - 20 + 3 * Z.of_nat K - 4 ^ Z.of_nat (S (S (S a))) < 2 * (4 ^ Z.of_nat (S (S (S a))) - 1))%Z ->
  exists L d0 R, RecT l0 TLone (repeat D2 (S (S a))) D1 ([0]^^(2 * I) *> [1;1;1;1;1;1] *> [0]^^(2 * K) *> r) -->*
      RecT (l0 <* [1]^^9 <* [1]^^(3 * S a) <* EXT <* [1]^^R) TLone L d0 r /\
    Inv L d0 /\ d0 <> Dm /\ length L = S (S a) /\
    (3 * wv (L ++ [d0]) = 12 * Z.of_nat I - 20 + 3 * Z.of_nat K - 4 ^ Z.of_nat (S (S (S a))))%Z /\
    (9 + 3 * S a + 9 + R + cls (L ++ [d0]) = 7 * a + 28 + 2 * I + 2 * K)%nat.
Proof.
  intros HI1 HI2 HK Hcap.
  assert (Hdt: dtop TLone) by (right; reflexivity).
  assert (HZ: Z.of_nat (4 ^ S (S a)) = (4 ^ Z.of_nat (S (S a)))%Z) by (rewrite Nat2Z.inj_pow; reflexivity).
  assert (H4: (4 ^ Z.of_nat (S (S (S a))) = 4 * 4 ^ Z.of_nat (S (S a)))%Z) by (rewrite (Nat2Z.inj_succ (S (S a))), Z.pow_succ_r by lia; lia).
  replace (2 * I)%nat with (10 + 2 * (I - 5))%nat by lia. rewrite zeros_split.
  pose proof (csQ TLone [] a l0 ([0]^^(2 * (I - 5)) *> [1;1;1;1;1;1] *> [0]^^(2 * K) *> r) Hdt eq_refl) as S0. cbn [app] in S0.
  destruct (s2_part (I - 5) a [Dm] D2 (l0 <* [1]^^9) inv_m2 ltac:(discriminate) ltac:(exists Dm; split; [left; reflexivity | discriminate]))
    as [[T [L' [d' [R [HT [S1 [HI' [Hd' [Hl [Hlv Hcl]]]]]]]]]] | [b' [L' [d' [Hb' [S1 [HI' [Hd' [Hx' [Hl [Hlv Hcl]]]]]]]]]]];
    cbn [length] in Hl; change (lv ([Dm] ++ [D2])) with 10%Z in Hlv; change (cls ([Dm] ++ [D2])) with 14 in Hcl.
  - set (j := (I - 5 - T)%nat).
    assert (Hw: (3 * wv (L' ++ [d']) = 10 + 3 * Z.of_nat T - 4 ^ Z.of_nat (S (S a)))%Z).
    { unfold lv in Hlv. rewrite length_app, Hl in Hlv. cbn [length] in Hlv.
      replace (a + 1 + 1)%nat with (S (S a)) in Hlv by lia. lia. }
    destruct (GapStep.even_gap TLone L' d' j (l0 <* [1]^^9 <* [1]^^(3 * S a) <* EXT <* [1]^^R) ([0]^^(2 * K) *> r) Hdt HI' Hd')
      as (ws2 & N1 & S2 & HI2' & L2 & V2 & C2).
    { rewrite Hl. replace (S (a + 1)) with (S (S a)) by lia. unfold j. rewrite !Nat2Z.inj_sub by lia. lia. }
    destruct (incKQo TLone [] Hdt eq_refl K ws2 D0 (l0 <* [1]^^9 <* [1]^^(3 * S a) <* EXT <* [1]^^R <* [1]^^N1) r HI2' ltac:(discriminate))
      as (L3 & d3 & N2 & S3 & HI3 & Hd3 & L3l & V3 & C3 & _).
    { rewrite L2, Hl, V2. replace (S (S (a + 1))) with (S (S (S a))) by lia. unfold j. rewrite !Nat2Z.inj_sub by lia. lia. }
    exists L3, d3, (R + N1 + N2). split; [|split; [exact HI3|split; [exact Hd3|split; [|split]]]].
    + follow S0. replace (2 * (I - 5))%nat with (2 * T + 2 * j)%nat by (unfold j; lia). rewrite zeros_split.
      follow (S1 ([0]^^(2 * j) *> [1;1;1;1;1;1] *> [0]^^(2 * K) *> r)). follow S2. cbn [app] in S3. follow S3.
      rewrite (Overflow.oj _ R N1), (Overflow.oj _ (R + N1) N2). finish.
    + rewrite L3l, L2, Hl. lia.
    + rewrite V3, V2. unfold j. rewrite !Nat2Z.inj_sub by lia. lia.
    + unfold j in C2. lia.
  - assert (Hx2: exists d, In d (L' ++ [d']) /\ d <> D2)
      by (destruct Hx' as [d [Hd Hd2]]; exists d; split; [apply in_or_app; left; exact Hd | exact Hd2]).
    destruct (s2c (2 * b' + 2) b' (L' ++ [d']) D0 (l0 <* [1]^^9 <* [1]^^(3 * (a - b'))) ltac:(cbn [par]; lia)
      (absorb_inv L' d' HI') ltac:(discriminate) Hx2) as [T2 [L2 [d2 [R [S2 [HI2' [Hd2 [Hl2 [HT2 [Hlv2 Hcl2]]]]]]]]]].
    set (j := (K - T2)%nat).
    rewrite (lv_snoc (L' ++ [d'])), Hlv in Hlv2. cbn [dv] in Hlv2.
    rewrite length_app in Hl2. cbn [length] in Hl2.
    assert (Hw: (3 * wv (L2 ++ [d2]) = 4 * (10 + 3 * Z.of_nat (I - 5)) + 3 * Z.of_nat T2 - 4 ^ Z.of_nat (S (S (S a))))%Z).
    { unfold lv in Hlv2. rewrite length_app, Hl2 in Hlv2. cbn [length] in Hlv2.
      replace (b' + (length L' + 1) + 1)%nat with (S (S (S a))) in Hlv2 by lia. lia. }
    destruct (incKQo TLone [] Hdt eq_refl j L2 d2 (l0 <* [1]^^9 <* [1]^^(3 * (a - b')) <* [1]^^(3 * S b') <* EXT <* [1]^^R) r HI2' Hd2)
      as (L3 & d3 & N2 & S3 & HI3 & Hd3 & L3l & V3 & C3 & _).
    { replace (S (length L2)) with (S (S (S a))) by lia. unfold j. rewrite !Nat2Z.inj_sub by lia. lia. }
    exists L3, d3, (R + N2). split; [|split; [exact HI3|split; [exact Hd3|split; [|split]]]].
    + follow S0. follow (S1 ([1;1;1;1;1;1] *> [0]^^(2 * K) *> r)). follow (GapStep.rabs (l0 <* [1]^^9 <* [1]^^(3 * (a - b'))) TLone (U b' 0 ++ L') d' ([0]^^(2 * K) *> r)).
      rewrite <- app_assoc. replace (2 * K)%nat with (2 * T2 + 2 * j)%nat by (unfold j; lia). rewrite zeros_split.
      follow (S2 ([0]^^(2 * j) *> r)). cbn [app] in S3. follow S3.
      rewrite (Overflow.oj _ (3 * (a - b')) (3 * S b')), (Overflow.oj _ R N2).
      replace (3 * (a - b') + 3 * S b')%nat with (3 * S a)%nat by lia. finish.
    + lia.
    + rewrite V3. unfold j. rewrite (Nat2Z.inj_sub K T2) by lia. rewrite (Nat2Z.inj_sub I 5) in Hw by lia.
      change (Z.of_nat 5) with 5%Z in Hw. lia.
    + rewrite (cls_app (L' ++ [d'])) in Hcl2. cbn [cls cl] in Hcl2. unfold j in C3. lia.
Qed.

(* overflow_gap for 5 <= I followed by the even marker and K >= 2a+2 zeros of the next gap *)
Theorem overflow_even_gap ks x ws d0 c I K a r: length ws = S (S a) -> Inv ws d0 -> d0 <> Dm ->
  (3 * (wv (ws ++ [d0]) + Z.of_nat c) = 2 * 4 ^ Z.of_nat (S (S (S a))) - 5)%Z ->
  (5 <= I)%nat -> (I <= 4 ^ S (S a))%nat -> (2 * a + 2 <= K)%nat ->
  (12 * Z.of_nat I - 20 + 3 * Z.of_nat K - 4 ^ Z.of_nat (S (S (S a))) < 2 * (4 ^ Z.of_nat (S (S (S a))) - 1))%Z ->
  exists L d1 N R, RecT (S2T ks 0inf <* [1;1] <* [1]^^x) TLone ws d0
      ([0]^^(2 * c) *> [0]^^(2 * I) *> [1;1;1;1;1;1] *> [0]^^(2 * K) *> r) -->*
      RecT (S2T ((x + N + 3 * a + 15) :: ks) 0inf <* [1;1] <* [1]^^R) TLone L d1 r /\
    Inv L d1 /\ d1 <> Dm /\ length L = S (S a) /\
    (3 * wv (L ++ [d1]) = 12 * Z.of_nat I - 20 + 3 * Z.of_nat K - 4 ^ Z.of_nat (S (S (S a))))%Z /\
    (N + 7 * a + 22 = cls (ws ++ [d0]) + 2 * c)%nat /\
    (9 + 3 * S a + 9 + R + cls (L ++ [d1]) = 7 * a + 28 + 2 * I + 2 * K)%nat.
Proof.
  intros Hl HI Hd0 Hv HI1 HI2 HK Hc.
  assert (Hdt: dtop TLone) by (right; reflexivity).
  destruct (Overflow.cmQ TLone [] Hdt eq_refl c ws d0 (S2T ks 0inf <* [1;1] <* [1]^^x) HI Hd0 ltac:(rewrite Hl; exact Hv)) as [N [S1 C1]].
  destruct (lead_even a I K (S2T ks 0inf <* [1;1] <* [1]^^x <* [1]^^N) r HI1 HI2 HK Hc) as [L [d1 [R [S2 [HL [Hd1 [L2 [V2 C2]]]]]]]].
  exists L, d1, N, R. split.
  - follow (S1 ([0]^^(2 * I) *> [1;1;1;1;1;1] *> [0]^^(2 * K) *> r)). rewrite Hl. cbn [app] in S2. follow S2.
    rewrite (Overflow.oj _ 9 (3 * S a)). rewrite (Overflow.oj _ x N). rewrite Overflow.trail_ext.
    replace (x + N + (9 + 3 * S a) + 3)%nat with (x + N + 3 * a + 15)%nat by lia. finish.
  - split; [exact HL|]. split; [exact Hd1|]. split; [exact L2|]. split; [exact V2|]. split; [|exact C2].
    rewrite Hl in C1. rewrite cls_app, cls_rep2 in C1. cbn [cls cl] in C1. lia.
Qed.
End OverSmall.
Print Assumptions OverSmall.s2_part.
Print Assumptions OverSmall.overflow_even_gap.
