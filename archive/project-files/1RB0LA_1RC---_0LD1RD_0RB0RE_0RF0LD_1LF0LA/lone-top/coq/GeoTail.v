(* Geometric tail of a packet plus the tail event, for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA.
   Chains Middle.marker_step (gaps 2*4^k-2, k decreasing) and TailT.tail_step, with Q = [] (the whole word
   counts). Only value arithmetic is needed: the slack invariant 3v + 4*4^k <= 2(4^(|ws|+1)-1). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD Middle TailT.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Module GeoTail.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Fixpoint GEO (n k : nat) (r : side) : side :=
  match n with
  | O => r
  | S n => [0]^^(2 * (4 ^ k - 2)) *> [0;0;1;1;1;1;1;1] *> GEO n (pred k) r
  end.
Fixpoint geoV (n k : nat) (v : Z) : Z :=
  match n with
  | O => v
  | S n => geoV n (pred k) (4 * v + 4 * 4 ^ Z.of_nat k - 4)%Z
  end.

Lemma K_Z k: (1 <= k)%nat -> Z.of_nat (4 ^ k - 2) = (4 ^ Z.of_nat k - 2)%Z.
Proof.
  intros Hk. assert (H4: (4 <= 4 ^ k)%nat).
  { destruct k as [|k]; [lia|]. rewrite Nat.pow_succ_r'. pose proof (Nat.pow_le_mono_r 4 0 k ltac:(lia) ltac:(lia)). cbn in H. lia. }
  rewrite Nat2Z.inj_sub by lia. rewrite Nat2Z.inj_pow. reflexivity.
Qed.

Lemma geo_chain n: forall k tp ws l0 r, dtop tp -> Inv ws D0 -> (n <= k)%nat ->
  (3 * wv (ws ++ [D0]) + 4 * 4 ^ Z.of_nat k <= 2 * (4 ^ Z.of_nat (S (length ws)) - 1))%Z ->
  exists ws' N, RecT l0 tp ws D0 (GEO n k r) -->* RecT (l0 <* [1]^^N) tp ws' D0 r /\
    Inv ws' D0 /\ length ws' = (length ws + n)%nat /\ wv (ws' ++ [D0]) = geoV n k (wv (ws ++ [D0])) /\
    (3 * wv (ws' ++ [D0]) + 4 * 4 ^ Z.of_nat (k - n) <= 2 * (4 ^ Z.of_nat (S (length ws')) - 1))%Z.
Proof.
  induction n as [|n IH]; intros k tp ws l0 r Hdt HI Hnk Hs.
  - exists ws, 0%nat. cbn [GEO geoV]. rewrite Nat.sub_0_r, Nat.add_0_r.
    split; [|auto]. cbn [lpow]. finish.
  - destruct k as [|k]; [lia|]. cbn [GEO geoV pred].
    set (v := wv (ws ++ [D0])) in *.
    assert (Hv4: v = (4 * wv ws)%Z) by (unfold v; rewrite wv_snoc; cbn [dv]; ring).
    set (p := (4 ^ Z.of_nat k)%Z).
    assert (Hp: (4 ^ Z.of_nat (S k) = 4 * p)%Z) by (unfold p; rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; ring).
    assert (Hp1: (1 <= p)%Z) by (unfold p; pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)); lia).
    set (a := (4 ^ Z.of_nat (S (length ws)))%Z) in *.
    assert (HK := K_Z (S k) ltac:(lia)).
    destruct (Middle.marker_step tp [] ws (4 ^ S k - 2) l0 (GEO n k r) Hdt eq_refl HI) as (ws' & N & Hrun & HI' & Hlen & Hwv).
    { rewrite HK, Hp. fold v. lia. }
    { rewrite HK, Hp. fold v. rewrite Hv4.
      replace (4 * wv ws + (4 * p - 2))%Z with (2 + (wv ws + p - 1) * 4)%Z by ring.
      rewrite Z_mod_plus_full. reflexivity. }
    cbn [app] in Hrun.
    rewrite HK, Hp in Hwv. fold v in Hwv.
    assert (Hv1: wv ((ws' ++ [D3]) ++ [D0]) = (4 * v + 4 * (4 * p) - 4)%Z).
    { rewrite !wv_snoc. rewrite wv_snoc in Hwv. cbn [dv] in *. lia. }
    assert (Hl1: length (ws' ++ [D3]) = S (length ws)) by (rewrite length_app; cbn; lia).
    assert (Ha1: (4 ^ Z.of_nat (S (length (ws' ++ [D3]))) = 4 * a)%Z).
    { rewrite Hl1. unfold a. rewrite (Nat2Z.inj_succ (S (length ws))), Z.pow_succ_r by lia. ring. }
    destruct (IH k tp (ws' ++ [D3]) (l0 <* [1]^^N) r Hdt HI' ltac:(lia)) as (ws'' & N' & Hrun' & HI'' & Hlen'' & Hwv'' & Hs'').
    { rewrite Hv1, Ha1. lia. }
    exists ws'', (N' + N)%nat. split; [|split; [exact HI''|split; [|split]]].
    + follow Hrun. rewrite <- ones_sides. exact Hrun'.
    + rewrite Hlen'', Hl1. lia.
    + rewrite Hwv'', Hv1, Hp. f_equal.
    + rewrite Nat.sub_succ. exact Hs''.
Qed.

(* the geometric tail followed by the tail event 0^6 T 0^6 (T = 1^6 TREST minus its 0^6) *)
Lemma geo_tail n k tp ws l0 r: dtop tp -> Inv ws D0 -> (n < k)%nat ->
  (3 * wv (ws ++ [D0]) + 4 * 4 ^ Z.of_nat k <= 2 * (4 ^ Z.of_nat (S (length ws)) - 1))%Z ->
  exists l0' ws', RecT l0 tp ws D0 (GEO n k ([0;0;0;0;0;0] *> [1;1;1;1;1;1] *> TailT.TREST *> r)) -->*
      RecT l0' tp ws' D0 r /\
    Inv ws' D0 /\ length ws' = (length ws + n + 3)%nat /\
    wv (ws' ++ [D0]) = (64 * geoV n k (wv (ws ++ [D0])) + 208)%Z.
Proof.
  intros Hdt HI Hnk Hs.
  destruct (geo_chain n k tp ws l0 ([0;0;0;0;0;0] *> [1;1;1;1;1;1] *> TailT.TREST *> r) Hdt HI ltac:(lia) Hs)
    as (ws1 & N & Hrun & HI1 & Hl1 & Hv1 & Hs1).
  assert (Hq: (4 <= 4 * 4 ^ Z.of_nat (k - n))%Z).
  { pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (k - n)) ltac:(lia) ltac:(lia)). lia. }
  assert (Hq2: (16 <= 4 * 4 ^ Z.of_nat (k - n))%Z).
  { replace (k - n)%nat with (S (k - S n)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (k - S n)) ltac:(lia) ltac:(lia)). lia. }
  destruct (TailT.tail_step tp [] ws1 (l0 <* [1]^^N) r Hdt eq_refl eq_refl HI1 ltac:(lia))
    as (ws' & N' & tx & e & rout & Hrun2 & _ & Hlen' & Hwv' & HInv & Hl2 & Hv2).
  exists (l0 <* [1]^^N <* [1]^^N' <* [1;1;1] <* tx), (rev rout ++ [e; D1; D0]).
  cbn [app] in Hrun2, Hl2, Hv2.
  split; [|split; [exact HInv|split]].
  - follow Hrun. exact Hrun2.
  - rewrite length_app, rev_length. cbn [length]. lia.
  - rewrite Hv2, Hwv', Hv1. ring.
Qed.
End GeoTail.
Print Assumptions GeoTail.geo_chain.
Print Assumptions GeoTail.geo_tail.
