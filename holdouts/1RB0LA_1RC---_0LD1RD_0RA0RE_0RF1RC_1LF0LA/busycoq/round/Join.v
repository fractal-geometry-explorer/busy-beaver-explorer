(* The walker's arrival at the remains with no blank left: walker and remains become one counter with top digit 1 or 2,
   which fills up and returns to the restart (Remains.v). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD TailH.
From BusyCoq Require HoldRound.
From BusyCoq Require Import Return Count Remains.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Module Join.
Import Ours. Import Return.Ret Count.Count Remains.Rem.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(** ** A pass over the first part of the tokens: through ([true]) or back ([false]) *)
Fixpoint mid (st p : list nat) : option (list nat * bool) :=
  match p with
  | [] => Some (rev st, true)
  | 4 :: p => match st with 2 :: x :: st => mid (2 :: 3 :: S x :: st) p | 3 :: st => Some (rev st ++ [2;2] ++ p, false) | _ => None end
  | t :: p => mid (t :: st) p
  end.
Definition after (b : bool) (p : list nat) (l r : side) : Q * tape :=
  if b then tokside p l <* [0] {{E}}> r else l {{A}}> [0;0;0;0] *> Es p *> r.
Lemma mid_run p : forall st p' b, wf p -> gd st -> mid st p = Some (p', b) -> wf p' /\ (b = true -> gd (rev p')) /\
  forall l r, tokside (rev st) l <* [0] {{E}}> Es p *> r -->* after b p' l r.
Proof.
  induction p as [|t p IH]; intros st p' b Hu [Hw Hg] H.
  - cbn [mid Es] in *. injection H as <- <-. split; [apply wf_rev, Hw|]. split; [intros _; rewrite rev_involutive; split; assumption|]. intros l r. finish.
  - inversion Hu as [|? ? Ht Hu']; subst. cbn [Es]. destruct Ht as [-> | [-> | ->]]; cbn [mid] in H.
    + destruct (IH (2 :: st) p' b Hu') as (Hv & Hg' & HR); [|exact H|].
      { split; [constructor; auto|]. destruct st as [|x st]; [exact I|]. inversion Hw as [|? ? Hx _]; subst. destruct Hx as [-> | [-> | ->]]; auto. }
      split; [exact Hv|]. split; [exact Hg'|]. intros l r. rewrite Str_app_assoc. follow rd2. specialize (HR l r). rewrite tk_cons in HR. follow HR. finish.
    + destruct (IH (3 :: st) p' b Hu') as (Hv & Hg' & HR); [split; [constructor; auto | exact I] | exact H|].
      split; [exact Hv|]. split; [exact Hg'|]. intros l r. rewrite Str_app_assoc. follow rd3. specialize (HR l r). rewrite tk_cons in HR. follow HR. finish.
    + destruct st as [|t st]; [discriminate|]. inversion Hw as [|? ? Ht Hw']; subst. destruct Ht as [-> | [-> | ->]]; [| |contradiction].
      * destruct st as [|x st]; [discriminate|]. inversion Hw' as [|? ? Hx Hw2]; subst.
        assert (Hx' : x = 2 \/ x = 3) by (destruct Hx as [-> | [-> | ->]]; tauto).
        destruct (IH (2 :: 3 :: S x :: st) p' b Hu') as (Hv & Hg' & HR); [split; [exact (proj2 (wf3 x st Hx' Hw2)) | exact I] | exact H|].
        split; [exact Hv|]. split; [exact Hg'|]. intros l r. rewrite tk_cons, Str_app_assoc. follow site.
        specialize (HR l r). rewrite !tk_cons in HR. rewrite tk_cons, tok1. follow HR. finish.
      * injection H as <- <-.
        split; [apply Forall_app; split; [apply wf_rev, Hw' | apply Forall_cons; [lia|]; apply Forall_cons; [lia | exact Hu']]|]. split; [discriminate|]. intros l r. rewrite tk_cons, Str_app_assoc. follow die.
        follow (ers _ (wf_rev _ Hw')). cbn [after]. rewrite Es_app, Str_app_assoc. finish.
Qed.
Lemma mid_good p : forall st, wf p -> gd st -> rn sR (rev st ++ p) <> sX ->
  exists p' b, mid st p = Some (p', b) /\ rn sR p' <> sX /\ length p' = length st + length p /\ (b = false -> n4 p' < n4 (rev st ++ p)).
Proof.
  induction p as [|t p IH]; intros st Hu [Hw Hg] HJ.
  - rewrite app_nil_r in *. exists (rev st), true. split; [reflexivity|]. split; [exact HJ|]. split; [rewrite rev_length; cbn; lia | discriminate].
  - inversion Hu as [|? ? Ht Hu']; subst. destruct Ht as [-> | [-> | ->]]; cbn [mid].
    + destruct (IH (2 :: st) Hu') as (v & b & H); [|rewrite rvc; exact HJ|].
      { split; [constructor; auto|]. destruct st as [|x st]; [exact I|]. inversion Hw as [|? ? Hx _]; subst. destruct Hx as [-> | [-> | ->]]; auto. }
      exists v, b. rewrite rvc in H. cbn [length] in *. rewrite (Nat.add_succ_r (length st)). exact H.
    + destruct (IH (3 :: st) Hu') as (v & b & H); [split; [constructor; auto | exact I] | rewrite rvc; exact HJ|].
      exists v, b. rewrite rvc in H. cbn [length] in *. rewrite (Nat.add_succ_r (length st)). exact H.
    + destruct st as [|t st]; [exfalso; apply HJ; cbn; apply rn_X|]. inversion Hw as [|? ? Ht Hw']; subst. destruct Ht as [-> | [-> | ->]]; [| |contradiction].
      * destruct st as [|x st]; [exfalso; apply HJ; cbn; apply rn_X|]. inversion Hw' as [|? ? Hx Hw2]; subst.
        assert (Hx' : x = 2 \/ x = 3) by (destruct Hx as [-> | [-> | ->]]; tauto).
        cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *.
        assert (HF : rn sR (rev st ++ [S x; 3; 2]) = sF).
        { rewrite !rn_app in *. destruct Hx' as [-> | ->]; destruct (rn sR (rev st)); cbn in *; try congruence; exfalso; apply HJ, rn_X. }
        destruct (IH (2 :: 3 :: S x :: st) Hu') as (v & b & H1 & H2 & H3 & H4).
        { split; [exact (proj2 (wf3 x st Hx' Hw2)) | exact I]. }
        { cbn [rev]. rewrite <- !app_assoc. cbn [app]. change (S x :: 3 :: 2 :: p) with ([S x; 3; 2] ++ p). rewrite app_assoc, rn_app, HF, rn_F. discriminate. }
        exists v, b. split; [exact H1|]. split; [exact H2|]. split; [rewrite H3; cbn [length]; lia|]. intros Hb. specialize (H4 Hb).
        cbn [rev] in H4. rewrite <- !app_assoc in H4. cbn [app] in H4.
        assert (E1 : n4 (rev st ++ S x :: 3 :: 2 :: p) = n4 (rev st ++ [S x]) + n4 p).
        { change (S x :: 3 :: 2 :: p) with ([S x] ++ [3;2] ++ p). rewrite (n4_app (rev st)), (n4_app [S x]), (n4_app [3;2]), (n4_app (rev st)). change (n4 [3;2]) with O. lia. }
        assert (E2 : n4 (rev st ++ x :: 2 :: 4 :: p) = S (n4 (rev st) + n4 p)).
        { change (x :: 2 :: 4 :: p) with ([x;2;4] ++ p). rewrite (n4_app (rev st)), (n4_app [x;2;4]). replace (n4 [x;2;4]) with 1%nat by (destruct Hx' as [-> | ->]; reflexivity). lia. }
        assert (n4 (rev st ++ [S x]) <= S (n4 (rev st))) by (rewrite n4_app; destruct Hx' as [-> | ->]; cbn; lia). lia.
      * eexists _, _. split; [reflexivity|]. cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *.
        split; [|split; [rewrite !app_length, rev_length; cbn; lia | intros _; rewrite !n4_app; cbn; lia]].
        change (3 :: 4 :: p) with ([3;4] ++ p) in HJ. change (2 :: 2 :: p) with ([2;2] ++ p). rewrite !rn_app in *.
        destruct (rn sR (rev st)); cbn in *; rewrite ?rn_F, ?rn_X in *; congruence.
Qed.

Lemma V_two p a b : V (p ++ [a; b]) = (4 * V p - 2 * (Z.of_nat a - 2) + (Z.of_nat b - 2))%Z.
Proof. rewrite V_app. cbn [fold_left]. lia. Qed.
Lemma V_one p a : V (p ++ [a]) = (- 2 * V p + (Z.of_nat a - 2))%Z.
Proof. rewrite V_app. cbn [fold_left]. lia. Qed.
Lemma mid_V p : forall st p' b, mid st p = Some (p', b) -> V p' = V (rev st ++ p) /\ n4 p' <= n4 (rev st ++ p).
Proof.
  induction p as [|t p IH]; intros st p' b H; cbn [mid] in H.
  - injection H as <- _. rewrite app_nil_r. auto.
  - assert (D : mid (t :: st) p = Some (p', b) \/ (t = 4 /\ exists x st', st = 2 :: x :: st' /\ mid (2 :: 3 :: S x :: st') p = Some (p', b)) \/
      t = 4 /\ exists st', st = 3 :: st' /\ p' = rev st' ++ [2;2] ++ p).
    { destruct t as [|[|[|[|[|t]]]]]; auto. destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; right; [left | right]; (split; [reflexivity|]).
      - exists x, st. auto.
      - exists st. injection H as <- _. auto. }
    destruct D as [H' | [(-> & x & st' & -> & H') | (-> & st' & -> & ->)]].
    + apply IH in H'. rewrite rvc in H'. exact H'.
    + apply IH in H'. rewrite !rvc in H'. rewrite !rvc. destruct H' as [H1 H2]. split.
      * rewrite H1. acc.
      * etransitivity; [exact H2|]. change (S x :: 3 :: 2 :: p) with ([S x] ++ [3;2] ++ p). change (x :: 2 :: 4 :: p) with ([x] ++ [2;4] ++ p).
        rewrite !n4_app. change (n4 [3;2]) with O. change (n4 [2;4]) with 1%nat. pose proof (n4_len [S x]) as HX. cbn [length] in HX. lia.
    + rewrite rvc. split; [change ([2;2] ++ p) with (2 :: 2 :: p); acc|]. change (3 :: 4 :: p) with ([3;4] ++ p). rewrite !n4_app. change (n4 [2;2]) with O. lia.
Qed.

(** ** The seam between walker and remains: a token 5 *)
Lemma seam l r : l <* [1;0] {{C}}> [1;0;1;1;1] *> r -->* tok l 5 <* [0] {{E}}> r. Proof. ru l r. Qed.
Lemma er5 l r : tok l 5 {{A}}> [0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> [0;0;0;1;1;1] *> r. Proof. ru l r. Qed.
Lemma site5 l r : tok (tok l 2) 2 <* [0] {{E}}> [0;0;0;1;1;1] *> r -->* tok (tok (tok l 3) 3) 3 <* [0] {{E}}> r. Proof. ru l r. Qed.
Definition C5 l p q s : Q * tape := tok (l <* [0]) 3 {{A}}> [0;0;0;0] *> Es (p ++ [2;2]) *> [0;0;0;1;1;1] *> Es q *> T s *> 0inf.
Lemma join m : forall p q s, n4 p <= m -> wf p -> rn sR p <> sX -> wf q -> s <= 2 -> exists u s' r, wf u /\ s' <= 2 /\ rn sR (full u s') <> sX /\
  length u = length p + 3 + length q /\ (V (full u s') <= V (full (p ++ [3%nat;3%nat;3%nat] ++ q) s) + 1)%Z /\ forall l, C5 l p q s -->* C (l <* [1]^^(3 * r)) u s'.
Proof.
  induction m as [m IH] using lt_wf_ind. intros p q s Hm Hp HJ Hq Hs.
  destruct (mid_good p [] Hp (conj (Forall_nil _) I) HJ) as (p' & b & H & HJ' & Hl & Hn). cbn [rev app length Nat.add] in *.
  destruct (mid_run p [] p' b Hp (conj (Forall_nil _) I) H) as (Hp' & Hg & HR). cbn [rev tokside fold_left] in HR.
  destruct (mid_V p [] p' b H) as [HVp _]. cbn [rev app] in HVp.
  destruct b; cbn [after] in HR.
  - assert (HF : rn sR (p' ++ [3;3;3]) = sF) by (rewrite rn_app; destruct (rn sR p'); cbn; congruence).
    assert (E3 : rev (3 :: 3 :: 3 :: rev p') = p' ++ [3;3;3]) by (cbn [rev]; rewrite rev_involutive, <- !app_assoc; reflexivity).
    assert (Hgd : gd (3 :: 3 :: 3 :: rev p')) by (split; [repeat (apply Forall_cons; [lia|]); apply wf_rev, Hp' | exact I]).
    destruct (sw_good q (3 :: 3 :: 3 :: rev p') s Hq Hs Hgd) as (v & s' & H1 & H2 & H3 & HVv).
    { rewrite E3. unfold full. rewrite rn_app, rn_app, HF, !rn_F. discriminate. }
    { unfold mx. rewrite E3, rn_app, HF, rn_F. intros [_ [E | E]]; discriminate. }
    destruct (sw_run q _ s v s' Hq Hs Hgd H1) as (Hv & Hs' & HR2). rewrite E3 in HR2.
    exists v, s', (S O). split; [exact Hv|]. split; [exact Hs'|]. split; [exact H2|]. split; [rewrite H3; cbn [length]; rewrite rev_length; lia|].
    split.
    { rewrite E3 in HVv. unfold full in *. rewrite <- !app_assoc in *. rewrite (V_split p), <- HVp, <- V_split. cbn [app] in *. lia. }
    intros l. unfold C5. follow turn3. rewrite Es_app, Str_app_assoc. follow HR. cbn [Es]. rewrite !Str_app_assoc. follow rd2. follow rd2. cbn [Str_app]. follow site5.
    pose proof (HR2 (tok (l <* [1;1;1] <* [0]) 3)) as HR3. rewrite tokside_app in HR3. follow HR3. unfold C. finish.
  - destruct (IH (n4 p') ltac:(specialize (Hn eq_refl); lia) p' q s (le_n _) Hp' HJ' Hq Hs) as (u & s' & r & H1 & H2 & H3 & H4 & HVu & H5).
    exists u, s', (S r). split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [lia|].
    split; [unfold full in *; rewrite <- !app_assoc in *; rewrite (V_split p), <- HVp, <- V_split; exact HVu|]. intros l. unfold C5. follow turn3.
    rewrite Es_app, Str_app_assoc. follow HR. specialize (H5 (l <* [1;1;1])). unfold C5 in H5. rewrite Es_app, Str_app_assoc in H5. follow H5.
    rewrite ones_l. finish.
Qed.
Lemma scan_rn W : forall s q, scan s W <> None -> q <> sX -> (s = true -> q = sB \/ q = sF) -> rn q (toks W) <> sX.
Proof.
  induction W as [|d W IH]; intros s q HS Hq Hs; [exact Hq|]. cbn [toks].
  destruct d; cbn [scan ta tb] in *; cbn [rn fold_left]; [apply (IH true) | apply (IH true) | apply (IH true) | apply (IH s) | destruct s; [apply (IH false) | congruence]]; auto;
    destruct q; cbn; first [congruence | intros _; auto; fail | intros Hs1; destruct (Hs Hs1); auto; congruence | intros _; destruct (Hs eq_refl); congruence].
Qed.
Lemma toks_wf W : wf (toks W).
Proof. induction W as [|d W IH]; cbn [toks]; [constructor|]. apply Forall_cons; [destruct d; cbn; lia|]. apply Forall_cons; [destruct d; cbn; lia | exact IH]. Qed.

Lemma V_toks W : (V (toks W) = - wv W)%Z.
Proof.
  induction W as [|d W IH] using rev_ind; [reflexivity|]. rewrite toks_app, wv_snoc. cbn [toks]. rewrite V_two, IH. destruct d; cbn [ta tb dv]; lia.
Qed.
Lemma phi_mx2 n : (3 * phi (2%nat :: D32 n) (S O) = 16 * 4 ^ Z.of_nat n - 13 - 15 * Z.of_nat n)%Z.
Proof.
  enough (3 * V (full (2%nat :: D32 n) (S O)) = 4 * 4 ^ Z.of_nat n - 1 /\ tsum (2%nat :: D32 n) = (5 * n + 2)%nat)%Z by (unfold phi; lia).
  induction n as [|n IH]; [split; reflexivity|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite D32_snoc. change (2 :: D32 n ++ [3;2]) with ((2 :: D32 n) ++ [3;2]).
  unfold full in *. rewrite <- app_assoc. rewrite (V_app (2 :: D32 n)) in *. rewrite tsum_app. change (tsum [3;2]) with 5. cbn [fold_left app Nat.add] in *. lia.
Qed.
(* the remains a counter leaves behind *)
Definition remains n v s := 1 <= n /\ length v = 2 * n - 1 /\ s <= 2 /\ okr (3 :: 2 :: v) /\
  (3 * phi (3%nat :: 2%nat :: v) s = 8 - 6 * Z.of_nat n - 32 * 4 ^ Z.of_nat n)%Z.
Theorem joins ws d0 n v s : Inv ws d0 -> remains n v s -> exists n' v' s' r, n' = length ws + n + 2 /\ remains n' v' s' /\
  (256 * 4 ^ Z.of_nat (length ws) * 4 ^ Z.of_nat n + (192 * wv (ws ++ [d0]) - 384) * 4 ^ Z.of_nat n - 37 - 15 * Z.of_nat n' <= 9 * Z.of_nat r)%Z /\ forall F x, long F (x + 3 * r + 3 * n' + 8) ->
  RecT (HoldRound.HoldRound.L F x) TLone ws d0 ([1;1;1;1;1;1] *> Rm v s) -->*
  Restart F (x + 3 * r + 3 * n' + 8) v' s'.
Proof.
  intros HI (Hn & Hl & Hs & (Hw & _ & HA) & _). set (W := ws ++ [d0]).
  assert (Hq : wf (2 :: v)) by (inversion Hw; assumption).
  assert (HJq : rn sR (full (2 :: v) s) <> sX).
  { apply al_app in HA as [HA H4]. cbn [al] in H4. destruct H4 as [H4 _]. specialize (H4 eq_refl).
    assert (HS : al false ((3 :: 2 :: v) ++ [s + 2])) by (apply al_app; split; [exact HA | rewrite H4; cbn; auto]).
    cbn [app al negb] in HS. change (rn sR (full (2 :: v) s)) with (rn sA (v ++ [s + 2])). inversion Hq; subst.
    apply (al_rn _ sA false); [apply Forall_app; split; [assumption | wft] | tauto | auto]. }
  destruct (sw_some (2 :: v) s Hq Hs HJq) as (q & s1 & H1).
  destruct (sw_run (2 :: v) [] s q s1 Hq Hs (conj (Forall_nil _) I) H1) as (Hq1 & Hs1 & HR1).
  pose proof (sw_len _ _ _ _ _ H1) as Hlq. cbn [length] in Hlq.
  assert (HJp : rn sR (toks W) <> sX) by (apply (scan_rn W false); [apply Inv_word, HI | discriminate | discriminate]).
  destruct (join _ (toks W) q s1 (le_n _) (toks_wf W) HJp Hq1 Hs1) as (u & s2 & r1 & Hu & Hs2 & HJu & Hlu & HVu & HR2).
  destruct (fill u s2 Hu Hs2 HJu) as (m & r2 & [_ Hm] & Hmw & Hlm & HPm & HR3).
  assert (HlW : length (toks W) = 2 * (length ws + 1)) by (rewrite len_toks; unfold W; rewrite app_length; reflexivity).
  destruct (mx_word m Hmw) as (M1 & M2 & _).
  assert (Hlen32 : forall k, length (D32 k) = 2 * k) by (induction k as [|k IHk]; cbn [D32 length]; lia).
  assert (Em : m = 2 :: D32 (length ws + n + 2)).
  { destruct Hm as [Hm | Hm].
    - rewrite (M1 Hm) in Hlm. cbn in Hlm. lia.
    - destruct (M2 Hm) as (k & [[-> _] | ->]); cbn [length] in Hlm; rewrite Hlen32 in Hlm; [lia|]. f_equal. f_equal. lia. }
  subst m. destruct (back (length ws + n + 2) ltac:(lia)) as (v' & s' & (Hv' & Hlv' & HP') & Hs' & HR4).
  exists (length ws + n + 2), v', s', (r1 + r2).
  split; [reflexivity|]. split; [split; [lia|]; split; [exact Hlv' | split; [exact Hs' | split; [exact Hv' | exact HP']]]|]. split.
  { pose proof (phi_mx2 (length ws + n + 2)) as HF. unfold phi at 2 in HPm.
    assert (HVq : V (full (toks W ++ [3;3;3] ++ q) s1) = (16 * 4 ^ Z.of_nat n * V (toks W) + V (full (3%nat :: 3%nat :: 3%nat :: q) s1))%Z).
    { unfold full. rewrite <- !app_assoc, V_split. replace (length ([3;3;3] ++ q ++ [s1 + 2])) with (2 * (n + 2)) by (rewrite !app_length; cbn [length]; lia).
      rewrite pow2, Nat2Z.inj_add, Z.pow_add_r by lia. change (4 ^ Z.of_nat 2)%Z with 16%Z. cbn [app]. lia. }
    assert (HB : (V (full (3%nat :: 3%nat :: 3%nat :: q) s1) <= 32 * 4 ^ Z.of_nat n)%Z).
    { assert (Hwq : wf (full (3 :: 3 :: 3 :: q) s1)) by (unfold full; change (3 :: 3 :: 3 :: q) with ([3;3;3] ++ q); apply Forall_app; split; [apply Forall_app; split; [wft | exact Hq1] | wft]).
      pose proof (V_bound _ Hwq) as HB. replace (length (full (3 :: 3 :: 3 :: q) s1)) with (2 * (n + 2)) in HB by (unfold full; rewrite app_length; cbn [length]; lia).
      replace (2 ^ Z.of_nat (2 * (n + 2)))%Z with (16 * 4 ^ Z.of_nat n)%Z in HB; [lia|].
      rewrite Nat2Z.inj_mul, Z.pow_mul_r, Nat2Z.inj_add, Z.pow_add_r by lia. change (2 ^ Z.of_nat 2)%Z with 4%Z. change (4 ^ Z.of_nat 2)%Z with 16%Z. lia. }
    rewrite V_toks in HVq. unfold W in *. rewrite (Nat2Z.inj_add (length ws + n) 2), Nat2Z.inj_add, !Z.pow_add_r in HF by lia. change (4 ^ Z.of_nat 2)%Z with 16%Z in HF.
    set (N4 := (4 ^ Z.of_nat n)%Z) in *. set (W4 := (4 ^ Z.of_nat (length ws))%Z) in *. lia. }
  intros F x Hk. set (l0 := HoldRound.HoldRound.L F x).
    unfold Rm at 1. follow (recT_absorb tm absorb l0 TLone ws d0 ([1] *> Es (3 :: 2 :: v) *> T s *> 0inf)). fold W.
    unfold RecT. cbn [lstack]. change (Es (3 :: 2 :: v)) with ([0;1;1;1] ++ Es (2 :: v)). rewrite Str_app_assoc.
    change ([1] *> [0;1;1;1] *> ?Y) with ([1;0;1;1;1] *> Y). follow seam. follow (HR1 (tok (lstack (rev W) (base TLone l0) <* Rl D0) 5)).
    follow er5. rewrite Rl_tok. change (tok (tok ?X (ta D0)) (tb D0)) with (tokside [2;2] X). rewrite lstack_tok, rev_involutive.
    change (base TLone l0) with (tok (l0 <* [0]) 3). rewrite <- tokside_app.
    follow (ers (toks W ++ [2;2]) ltac:(apply Forall_app; split; [apply toks_wf | wft])). follow (HR2 l0). follow HR3.
    replace (l0 <* [1]^^(3 * r1) <* [1]^^(3 * r2)) with (HoldRound.HoldRound.L F (x + 3 * (r1 + r2))).
    2:{ unfold l0, HoldRound.HoldRound.L. rewrite !side_app, <- !lpow_add. do 2 f_equal. f_equal. lia. }
    follow HR4. finish.
Qed.
Print Assumptions joins.
End Join.
