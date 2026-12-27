From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Module TailH.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
(* the staircase end 0^6 1^12 0^2 1^4, with the first 11 cells of the gap behind it: 3 increments and two absorbs,
   then TREST from low digit 0; three passes over the whole counter follow, each with its own rest Z at the bottom *)
Definition TREST : list Sym := [0;0;1;1;1;1;0;0;0;0;0;0;0;0;0;0;0].
Definition Z1 : list Sym := [0;1;1;1;0;1;1;1;1;1;1;0;0;1;1;1;1;0;0;0;0].
Definition Z2 : list Sym := [0;1;1;1;0;0;1;1;1;0;0;1;1;1;1;1;1;1].
Definition Z3 : list Sym := [1;1;1;1;1;1;0;0;1;1;1;1;1;1;1].
Ltac trule := unfold TREST, Z1, Z2, Z3; rule.
Lemma ttrig : forall l r, l <* Rl D0 <* [1;0] {{C}}> TREST *> r -->* l {{A}}> [0;0;0;0] *> Z1 *> r.
Proof. trule. Qed.
Lemma bot1 : forall l r, l <* dec D0 {{C}}> [1;1] *> Z1 *> r -->* l <* [1] <* Rl D0 {{A}}> [0;0;0;0] *> Z2 *> r.
Proof. trule. Qed.
Lemma bot2 : forall l r, l <* dec D0 {{C}}> [1;1] *> Z2 *> r -->* l <* [1] <* Rl D0 {{A}}> [0;0;0;0] *> Z3 *> r.
Proof. trule. Qed.
Lemma bot3 : forall l r, l <* dec D0 {{C}}> [1;1] *> Z3 *> r -->* l <* [1] <* Rl D0 <* Rl D1 <* Rl D0 <* [1;0] {{C}}> r.
Proof. trule. Qed.

Lemma passZ l0 tp t ts tx tp' rout Z r: topok tp -> RP tp [] (t :: ts) tx tp' rout ->
  lstack (rev (t :: ts)) (base tp l0) {{A}}> [0;0;0;0] *> Z *> r -->*
  decstack (rev rout) (l0 <* [1;1;1] <* tx <* TB tp') {{C}}> [1;1] *> Z *> r.
Proof.
  intros Htp HRP.
  follow (erases tm A erase1). rewrite Ers_cat. repeat rewrite Str_app_assoc. change ([0] *> [0;0;0] *> ?X) with ([0;0;0;0] *> X).
  follow (fun R => turnB tm A erase1 turn1 turn2 turnL tp l0 R Htp). rewrite dec_input, Bt_Bs.
  follow (rpass tm A decode1 erase1 turn1 turn2 fire2 fire3_m fire3_1 turnL detach tp [] (t :: ts) tx tp' rout (l0 <* [1;1;1]) ([1;1] *> Z *> r) HRP). finish.
Qed.


Lemma rp_low tp rout ds tx tp' rout': RP tp rout ds tx tp' rout' -> forall ds0 d, d <> D3 -> ds = ds0 ++ [d] ->
  exists rest, rout' = d :: rest.
Proof.
  induction 1 as [tp rout | tp rout d1 ds tx tp' rout' Hd HR IH | tp rout dh ds tx tp' rout' Hdh HR IH
    | ds tx tp' rout' HR IH | ds tx tp' rout' HR IH
    | tp rout dh e ds tx1 tp1 rout2 tx2 tp' rout' Htp Hde H1 IH1 H2 IH2]; intros ds0 d Hd3 E.
  - destruct ds0; discriminate.
  - destruct ds0 as [|y ds0]; cbn in E; injection E as -> E; [|exact (IH ds0 d Hd3 E)].
    subst ds. inversion HR; subst. eauto.
  - destruct ds0 as [|y ds0]; cbn in E; injection E as E1 E; [congruence | exact (IH ds0 d Hd3 E)].
  - destruct ds0 as [|y ds0]; cbn in E; injection E as E1 E; [congruence | exact (IH ds0 d Hd3 E)].
  - destruct ds0 as [|y ds0]; cbn in E; injection E as E1 E; [congruence | exact (IH ds0 d Hd3 E)].
  - destruct ds0 as [|y ds0]; cbn in E; injection E as E1 E; [congruence|].
    apply (IH2 (Dm :: ds0) d Hd3). rewrite E. reflexivity.
Qed.

(* one pass over a word that ends in digit 0 *)
Lemma pass0 tp W l0 Z r: dtop tp -> ok false (W ++ [D0]) ->
  exists W' k, length W' = length W /\ wv W' = wv W /\ k + cls W' = cls W + 3 /\ ok false (W' ++ [D0]) /\
    lstack (rev (W ++ [D0])) (base tp l0) {{A}}> [0;0;0;0] *> Z *> r -->*
    decstack W' (l0 <* [1]^^k <* TB tp) <* dec D0 {{C}}> [1;1] *> Z *> r.
Proof.
  intros Hdt Hok.
  assert (Htp: topok tp) by (destruct Hdt as [-> | ->]; unfold topok; auto).
  destruct (rp_exists tp Hdt (length (W ++ [D0])) (count3 (W ++ [D0])) (length (W ++ [D0])) [] (W ++ [D0])
    ltac:(cbn; lia) ltac:(lia) ltac:(lia) Hok) as (tx & rout' & HRP).
  destruct (rp_low _ _ _ _ _ _ HRP W D0 ltac:(discriminate) eq_refl) as [rest ->].
  destruct (rp_meas tp [] _ tx tp _ HRP Hdt Hok) as (Hl & Hc & Hv & k & Hk).
  destruct (rp_mono tp [] _ tx tp _ HRP Hdt [] ltac:(cbn; rewrite app_nil_r; exact Hok)) as (_ & Hok').
  rewrite app_nil_r in Hok'. cbn [rev] in Hok', Hv. cbn [length app cls] in Hl, Hc.
  rewrite app_length in Hl. cbn [length] in Hl. rewrite cls_app in Hc. cbn [cls cl] in Hc.
  cbn [app] in Hv. rewrite !wv_snoc in Hv.
  exists (rev rest), (k + 3). split; [rewrite length_rev; lia|]. split; [lia|].
  split; [rewrite Hk, lpow1_length in Hc; rewrite cls_rev; cbn [cl] in Hc; lia|]. split; [exact Hok'|].
  destruct (W ++ [D0]) as [|t0 ts] eqn:EW; [destruct W; discriminate|].
  follow (passZ l0 tp t0 ts tx tp (D0 :: rest) Z r Htp HRP).
  cbn [rev]. rewrite decstack_app. subst tx.
  replace (l0 <* [1]^^(k + 3)) with (l0 <* [1;1;1] <* [1]^^k) by (rewrite lpow_add, <- side_app; reflexivity).
  finish.
Qed.

(* back to a counter at the bottom *)
Lemma fold0 tp W l0 X: tbok tp -> decstack W (l0 <* TB tp) <* [1] <* Rl D0 = X ->
  lstack (rev (W ++ [D0])) (base tp l0) = X.
Proof. intros Ht <-. rewrite dec_l, (TB_base tp _ Ht), rev_app_distr. reflexivity. Qed.

Lemma tail0 tp W l0 r: dtop tp -> ok false (W ++ [D0]) ->
  exists W' k, length W' = length W /\ wv W' = wv W /\ k + cls W' = cls W + 9 /\ ok false (W' ++ [D0]) /\
    RecT l0 tp (W ++ [D0]) D0 (TREST *> r) -->* RecT (l0 <* [1]^^k) tp (W' ++ [D0; D1]) D0 r.
Proof.
  intros Hdt Hok.
  assert (Htb: tbok tp) by (destruct Hdt as [-> | ->]; unfold tbok; auto).
  destruct (pass0 tp W l0 Z1 r Hdt Hok) as (W1 & k1 & L1 & V1 & C1 & O1 & S1).
  destruct (pass0 tp W1 (l0 <* [1]^^k1) Z2 r Hdt O1) as (W2 & k2 & L2 & V2 & C2 & O2 & S2).
  destruct (pass0 tp W2 (l0 <* [1]^^k1 <* [1]^^k2) Z3 r Hdt O2) as (W3 & k3 & L3 & V3 & C3 & O3 & S3).
  exists W3, (k3 + (k2 + k1)). split; [lia|]. split; [congruence|]. split; [lia|]. split; [exact O3|].
  unfold RecT at 1. cbn [lstack]. follow ttrig. follow S1. follow bot1.
  rewrite <- (fold0 tp W1 (l0 <* [1]^^k1) _ Htb eq_refl). follow S2. follow bot2.
  rewrite <- (fold0 tp W2 (l0 <* [1]^^k1 <* [1]^^k2) _ Htb eq_refl). follow S3. follow bot3.
  rewrite dec_l, (TB_base tp _ Htb), !ones_sides. unfold RecT. rewrite rev_app_distr. cbn [rev app lstack]. finish.
Qed.

Definition incKQo := incKQ tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach.
(* the whole staircase end, for a counter with low digit 0: value v -> 64 (v + 3) + 4, three more digits, 35 cells *)
Lemma tail_step ws l0 r: Inv ws D0 ->
  (3 * (wv (ws ++ [D0]) + 3) < 2 * (4 ^ Z.of_nat (S (length ws)) - 1))%Z ->
  exists ws' N, RecT l0 TLone ws D0 ([0]^^6 *> [1]^^12 *> TREST *> r) -->* RecT (l0 <* [1]^^N) TLone ws' D0 r /\
    Inv ws' D0 /\ length ws' = length ws + 3 /\ wv (ws' ++ [D0]) = (64 * (wv (ws ++ [D0]) + 3) + 4)%Z /\
    N + cls (ws' ++ [D0]) = cls (ws ++ [D0]) + 35.
Proof.
  intros HI Hcap. assert (Hdt: dtop TLone) by (right; reflexivity).
  destruct (incKQo TLone [] Hdt eq_refl 3 ws D0 l0 ([1]^^12 *> TREST *> r) HI ltac:(discriminate) Hcap)
    as (ws1 & d1 & N & Hrun & HI1 & Hdm & Hlen & Hwv & Hcl & _).
  cbn [app] in Hrun.
  assert (HOK: ok false ((ws1 ++ [d1]) ++ [D0])) by (apply (absorb_inv ws1 d1 HI1)).
  destruct (tail0 TLone (ws1 ++ [d1]) (l0 <* [1]^^N) r Hdt HOK) as (W & k & Lw & Vw & Cw & Ow & S1).
  exists (W ++ [D0; D1]), (k + N). split; [|split; [|split; [|split]]].
  - change ([0]^^6) with ([0]^^(2 * 3)). follow Hrun.
    change ([1]^^12 *> TREST *> r) with ([1;1;1;1;1;1] *> [1;1;1;1;1;1] *> TREST *> r).
    follow (recT_absorb tm absorb (l0 <* [1]^^N) TLone ws1 d1 ([1;1;1;1;1;1] *> TREST *> r)).
    follow (recT_absorb tm absorb (l0 <* [1]^^N) TLone (ws1 ++ [d1]) D0 (TREST *> r)).
    follow S1. rewrite ones_sides. finish.
  - unfold Inv; cbn [lowc]. change [D0; D1] with ([D0] ++ [D1]). rewrite !app_assoc.
    apply ok_stop; [auto|]. apply ok_stop; [auto|]. exact Ow.
  - rewrite !app_length in *. cbn [length] in *. lia.
  - change [D0; D1] with ([D0] ++ [D1]). rewrite !app_assoc, (wv_snoc _ D0), (wv_snoc _ D1), (wv_snoc W D0), Vw, Hwv. cbn [dv]. lia.
  - rewrite !cls_app in *. cbn [cls cl] in *. lia.
Qed.
End TailH.
Print Assumptions TailH.tail_step.
