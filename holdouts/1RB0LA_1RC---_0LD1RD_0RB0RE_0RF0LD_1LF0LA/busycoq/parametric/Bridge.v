(* Bridge between busycoq's standard RecT/Inv and the extended RecTX/InvX, and the odd-gap theorem in RecT terms:
   a standard counter meeting an odd marker, followed by K >= 2n+5 increments, is a standard counter again. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr OddX OddX2 Climb MarkX.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module Bridge.
Import Ours RPX RPXE IncX IncX2 OddX OddX2 Climb MarkX.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Lemma lstackx_map ds l: lstackx (map Sd ds) l = lstack ds l.
Proof. induction ds as [|d ds IH]; cbn [map lstackx lstack Rlx]; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma recTX_map l0 tp ws d0 r: RecTX l0 tp (map Sd ws) d0 r = RecT l0 tp ws d0 r.
Proof. unfold RecTX, RecT. rewrite <- map_rev. change (Sd d0 :: map Sd (rev ws)) with (map Sd (d0 :: rev ws)). rewrite lstackx_map. reflexivity. Qed.
Lemma wvx_map w: wvx (map Sd w) = wv w.
Proof. induction w as [|d w IH]; cbn [map wvx wv]; [reflexivity|]. rewrite map_length, IH. reflexivity. Qed.
Lemma clsx_map w: clsx (map Sd w) = cls w.
Proof. induction w as [|d w IH]; cbn [map clsx cls]; [reflexivity|]. rewrite IH. destruct d; reflexivity. Qed.
Lemma allstd_map w: allstd w -> exists w0, w = map Sd w0.
Proof.
  induction 1 as [|x w [d ->] _ [w0 ->]]; [exists (@nil dg); reflexivity | exists (d :: w0); reflexivity].
Qed.
Lemma allstd_of_map w: allstd (map Sd w).
Proof. induction w as [|d w IH]; constructor; [eexists; reflexivity | exact IH]. Qed.

(* the automaton on standard words is busycoq's scan *)
Definition R (q : st) (s : bool) : Prop :=
  match q with S0 | Q1 | Q3 | Z3 => s = false | Q0 | Q2 | Z0 => s = true | _ => False end.
Lemma runq_scan w: forall q s, R q s -> (runq q (map Sd w) <> None <-> scan s w <> None).
Proof.
  induction w as [|d w IH]; intros q s Hr; [cbn; split; discriminate|].
  cbn [map runq scan].
  destruct q; cbn in Hr; try contradiction; subst s; destruct d; cbn;
    first [apply IH; reflexivity | split; intros H; exfalso; apply H; reflexivity].
Qed.
Lemma okd_ok w: okd (map Sd w) <-> ok false w.
Proof. unfold okd, ok. apply runq_scan. reflexivity. Qed.
Lemma invx_inv ws d0: InvX (map Sd ws) d0 <-> Inv ws d0.
Proof. unfold InvX, Inv. change ([Sd (lowc d0)]) with (map Sd [lowc d0]). rewrite <- map_app. apply okd_ok. Qed.


Lemma nondeg_map ws d0:
  (d0 = D0 -> (3 * wv ws + 4 ^ Z.of_nat (length ws) <> 1 /\ 6 * wv ws <> 4 ^ Z.of_nat (length ws) + 2)%Z) ->
  (d0 = D3 -> (6 * wv ws <> 4 ^ Z.of_nat (length ws) - 4)%Z) -> nondeg (map Sd ws) d0.
Proof. intros H0 H3. unfold nondeg. rewrite wvx_map, map_length. auto. Qed.

Theorem odd_gap tp ws d0 K l0 r: topok tp -> ws <> [] -> Inv ws d0 -> d0 <> Dm -> nondeg (map Sd ws) d0 ->
  2 * length ws + 5 <= K ->
  (4 * (wv (ws ++ [d0]) - 2) + Z.of_nat K < capx (S (S (length ws))))%Z ->
  exists ws2 d2 N, RecT l0 tp ws d0 ([0;1;1;1;1;1;1;0;0;0;0] *> [0]^^(2 * K) *> r) -->* RecT (l0 <* [1]^^N) tp ws2 d2 r /\
    Inv ws2 d2 /\ d2 <> Dm /\ length ws2 = S (length ws) /\
    wv (ws2 ++ [d2]) = (4 * (wv (ws ++ [d0]) - 2) + Z.of_nat K)%Z /\
    N + cls (ws2 ++ [d2]) = cls (ws ++ [d0]) + 11 + 2 * K.
Proof.
  intros Htp Hne HI Hd0 Hnd HK Hcap.
  assert (Hne': map Sd ws <> []) by (destruct ws; [contradiction | discriminate]).
  destruct (odd_mark tp (map Sd ws) d0 l0 ([0]^^(2 * K) *> r) Htp Hne' (allstd_of_map ws) (proj2 (invx_inv ws d0) HI) Hd0 Hnd)
    as [w1 [N1 [S1 [HI1 [L1 [V1 C1]]]]]].
  rewrite map_length in L1.
  change ([Sd d0]) with (map Sd [d0]) in V1, C1.
  rewrite <- map_app, wvx_map in V1. rewrite <- map_app, clsx_map in C1.
  destruct (incKX2 tp Htp K w1 D0 (l0 <* [1]^^N1) r HI1 ltac:(discriminate)) as
    [w2 [d2 [N2 [S2 [HI2 [Hd2 [L2 [V2 [C2 [_ P2]]]]]]]]]]; [rewrite V1, L1; lia|].
  assert (Hph: phi w2 = O).
  { apply P2. unfold pot. pose proof (phi_le w1). rewrite L1 in H. lia. }
  destruct (allstd_map w2 (phi0_std w2 Hph)) as [ws2 ->].
  exists ws2, d2, (N2 + N1). split.
  - rewrite <- recTX_map. follow S1. follow S2. rewrite recTX_map, side_app, <- lpow_add. finish.
  - split; [apply invx_inv; exact HI2|]. split; [exact Hd2|]. split; [rewrite map_length in L2; lia|].
    change ([Sd d2]) with (map Sd [d2]) in V2, C2. rewrite <- map_app, wvx_map in V2. rewrite <- map_app, clsx_map in C2.
    split; [rewrite V2, V1; lia | lia].
Qed.
End Bridge.
Print Assumptions Bridge.odd_gap.
