(* A counter with tape behind it.  Between passes: l 0 0 1^3 A> 0^4 Es u T s r  (now s up to 8 and any r), and at the
   right end: l 0 0 1^3 p 0 1 C> r with the token list p.  Such a counter runs through even gaps between marks 1^6 as long
   as its value stays below the maximum for its length. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD TailH.
From BusyCoq Require Import Return Count Remains Join.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Module Marks.
Import Ours. Import Return.Ret Count.Count Remains.Rem Join.Join.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(** ** Local rules *)
Ltac rw l r := unfold T; ru l r.
Lemma x0 l r : l <* [0] {{E}}> T 0 *> r -->* tokside [2;2] l <* [1;0] {{C}}> r. Proof. rw l r. Qed.
Lemma x1 l r : l <* [0] {{E}}> T 1 *> r -->* tokside [3;2] l <* [1;0] {{C}}> r. Proof. rw l r. Qed.
Lemma x2 l r : tok l 2 <* [0] {{E}}> T 2 *> r -->* tokside [3;2;2] (l <* [1]) <* [1;0] {{C}}> r. Proof. rw l r. Qed.
Lemma x3 l r : tok l 2 <* [0] {{E}}> T 3 *> r -->* tokside [3;3;2] (l <* [1]) <* [1;0] {{C}}> r. Proof. rw l r. Qed.
Lemma x4 k l r : k <= 4 -> tok l 2 <* [0] {{E}}> T (4 + k) *> r -->* l <* [1] {{A}}> [0;0;0;0] *> Es [2] *> T k *> r.
Proof. intros H. unfold Es, ee. do 5 (destruct k as [|k]; [cbn [Nat.add Nat.sub app]; rw l r|]). lia. Qed.
Lemma x5 k l r : k <= 6 -> tok l 3 <* [0] {{E}}> T (2 + k) *> r -->* l {{A}}> [0;0;0;0] *> Es [2] *> T k *> r.
Proof. intros H. unfold Es, ee. do 7 (destruct k as [|k]; [cbn [Nat.add Nat.sub app]; rw l r|]). lia. Qed.
Lemma lowa l r : tokside [3;3] l <* [1;0] {{C}}> [0;0] *> r -->* l {{A}}> [0;0;0;0] *> T 1 *> r. Proof. rw l r. Qed.
Lemma lowb l r : tokside [4;3] l <* [1;0] {{C}}> [0;0] *> r -->* l {{A}}> [0;0;0;0] *> T 2 *> r. Proof. rw l r. Qed.
Lemma up l r : tok l 2 <* [1;0] {{C}}> [0;0] *> r -->* tok (l <* [1]) 3 <* [1;0] {{C}}> r. Proof. ru l r. Qed.
Lemma ab l r : l <* [1;0] {{C}}> [1;1;1;1;1;1] *> r -->* tokside [2;2] l <* [1;0] {{C}}> r. Proof. ru l r. Qed.
Lemma open2 l r : tok l 2 <* [0;0] <* [1;1;1] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> T 7 *> r. Proof. rw l r. Qed.
Lemma open3 l r : tok l 3 <* [0;0] <* [1;1;1] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> T 8 *> r. Proof. rw l r. Qed.
Lemma tail0 l : tokside [2;2] l <* [1;0] {{C}}> [0;0;1;1;1;1] *> 0inf -->* l {{A}}> [0;0;0;0] *> Es [3;3;2;4] *> [1] *> 0inf.
Proof.
  assert (E : [0;0;0;0;0;0;0] *> 0inf = 0inf) by (change [0;0;0;0;0;0;0] with ([0]^^7); rewrite lpow_all0 by solve_const0_eq; reflexivity).
  assert (H : forall r, tokside [2;2] l <* [1;0] {{C}}> [0;0;1;1;1;1] *> [0;0;0;0;0;0;0] *> r -->* l {{A}}> [0;0;0;0] *> Es [3;3;2;4] *> [1] *> r).
  { intros r. unfold Es, ee. cbn [Nat.sub app]. ru l r. }
  specialize (H 0inf). rewrite E in H. exact H.
Qed.

(** ** Values *)
Definition CC l u s r : Q * tape := tok (l <* [0]) 3 {{A}}> [0;0;0;0] *> Es u *> T s *> r.
Definition RR l p r : Q * tape := tokside p (tok (l <* [0]) 3) <* [1;0] {{C}}> r.
Fixpoint mk (w : nat) : Z := match w with S (S w) => (4 * mk w + 2)%Z | _ => 0%Z end.
Lemma mk_SS w : mk (S (S w)) = (4 * mk w + 2)%Z. Proof. reflexivity. Qed.
Lemma mk_nn w : (0 <= mk w)%Z.
Proof. enough ((0 <= mk w)%Z /\ (0 <= mk (S w))%Z) by tauto. induction w as [|w [H1 H2]]; [cbn; lia|]. split; [exact H2|]. rewrite mk_SS. lia. Qed.
Lemma V_D32 k : (- V (D32 k))%Z = mk (2 * k) /\ (- V (2%nat :: D32 k))%Z = mk (S (2 * k)).
Proof.
  induction k as [|k [IH1 IH2]]; [split; reflexivity|]. rewrite D32_snoc. change (2 :: D32 k ++ [3;2]) with ((2 :: D32 k) ++ [3;2]).
  rewrite !V_two. replace (2 * S k) with (S (S (2 * k))) by lia. rewrite !mk_SS, <- IH1, <- IH2. split; lia.
Qed.
Lemma len_D32 k : length (D32 k) = 2 * k. Proof. induction k as [|k IHk]; cbn [D32 length]; lia. Qed.
Lemma top_val u : wf u -> rn sR u = sR \/ rn sR u = sA -> (- V u = mk (length u))%Z.
Proof.
  intros Hw H. destruct (mx_word u Hw) as (M1 & M2 & _). destruct H as [H | H].
  - rewrite (M1 H). reflexivity.
  - destruct (M2 H) as (k & [[-> _] | ->]); [rewrite len_D32; apply V_D32 | cbn [length]; rewrite len_D32; apply V_D32].
Qed.

(** ** Up to the right end without using blank cells *)
Lemma tk1 p t l : tokside (p ++ [t]) l = tok (tokside p l) t. Proof. rewrite tokside_app. reflexivity. Qed.
Lemma snoc_ex (p : list nat) : p <> [] -> exists q t, p = q ++ [t].
Proof. intros H. destruct (exists_last H) as (q & t & E). eauto. Qed.
Lemma settle m : forall u s, n4 u + s <= m -> wf u -> 1 <= length u -> rn sR u <> sX -> s <= 8 -> (- 4 * V u + 2 * Z.of_nat s <= mk (length u + 2))%Z ->
  exists p a k, wf p /\ length p = length u /\ (a = 2 \/ a = 3) /\ rn sR p <> sX /\ (- 4 * V p + 2 * (Z.of_nat a - 2) = - 4 * V u + 2 * Z.of_nat s)%Z /\
    forall l r, CC l u s r -->* RR (l <* [1]^^(3 * k)) (p ++ [a;2]) r.
Proof.
  induction m as [m IH] using lt_wf_ind. intros u s Hm Hu Hl HJ Hs HV.
  destruct (mid_good u [] Hu (conj (Forall_nil _) I) HJ) as (p & b & H & HJ' & Hlp & Hn). cbn [rev app length Nat.add] in *.
  destruct (mid_run u [] p b Hu (conj (Forall_nil _) I) H) as (Hp & Hg & HR). cbn [rev tokside fold_left] in HR.
  destruct (mid_V u [] p b H) as [HVp Hn4]. cbn [rev app] in HVp, Hn4.
  destruct b; cbn [after] in HR.
  2:{ destruct (IH (n4 p + s) ltac:(specialize (Hn eq_refl); lia) p s (le_n _) Hp ltac:(lia) HJ' Hs ltac:(rewrite HVp, Hlp; exact HV)) as (q & a & k & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
      exists q, a, (S k). split; [exact Q1|]. split; [lia|]. split; [exact Q3|]. split; [exact Q4|]. split; [lia|]. intros l r.
      unfold CC. follow turn3. follow HR. specialize (Q6 (l <* [1;1;1]) r). unfold CC in Q6. follow Q6. rewrite ones_l. finish. }
  assert (HR0 : forall l r, CC l u s r -->* tokside p (tok (l <* [1;1;1] <* [0]) 3) <* [0] {{E}}> T s *> r).
  { intros l r. unfold CC. follow turn3. follow HR. finish. }
  clear HR. specialize (Hg eq_refl).
  destruct (Nat.eq_dec s O) as [-> | Hs0].
  { exists p, 2, (S O). split; [exact Hp|]. split; [exact Hlp|]. split; [auto|]. split; [exact HJ'|]. split; [lia|]. intros l r. follow HR0. follow x0.
    unfold RR. rewrite tokside_app. finish. }
  destruct (Nat.eq_dec s (S O)) as [-> | Hs1].
  { exists p, 3, (S O). split; [exact Hp|]. split; [exact Hlp|]. split; [auto|]. split; [exact HJ'|]. split; [lia|]. intros l r. follow HR0. follow x1.
    unfold RR. rewrite tokside_app. finish. }
  assert (HA : rn sR p <> sR /\ rn sR p <> sA).
  { split; intros E; pose proof (top_val p Hp (ltac:(tauto))) as TV; rewrite Hlp in TV; rewrite Nat.add_comm in HV; cbn [Nat.add] in HV; rewrite mk_SS in HV; lia. }
  destruct (snoc_ex p) as (p0 & t & ->); [intros ->; cbn in Hlp; lia|].
  rewrite app_length in Hlp. cbn [length] in Hlp. rewrite rev_app_distr in Hg. cbn [rev app] in Hg. destruct Hg as [_ Hg].
  apply Forall_app in Hp as [Hp0 Ht]. inversion Ht as [|? ? Ht' _]; subst. clear Ht. rewrite rn_app in HJ', HA. cbn [rn fold_left] in HJ', HA.
  rewrite V_one in HVp. rewrite n4_app in Hn4.
  destruct Ht' as [-> | [-> | ->]]; [| |destruct p0; contradiction].
  - (* last token 2 *)
    destruct (snoc_ex p0) as (p1 & x & ->); [intros ->; cbn in HA; tauto|].
    rewrite app_length in Hlp. cbn [length] in Hlp. rewrite rev_app_distr in Hg. cbn [rev app] in Hg.
    apply Forall_app in Hp0 as [Hp1 Hx]. inversion Hx as [|? ? Hx' _]; subst. clear Hx.
    assert (Hx2 : x = 2 \/ x = 3) by (destruct Hx' as [-> | [-> | ->]]; tauto). clear Hx'.
    rewrite rn_app in HJ', HA. cbn [rn fold_left] in HJ', HA. rewrite V_one in HVp. rewrite n4_app in Hn4.
    destruct (le_lt_dec s 3) as [Hs3 | Hs3].
    + exists (p1 ++ [S x; 3]), s, (S O). split; [apply Forall_app; split; [exact Hp1 | wft]|]. split; [rewrite app_length; cbn [length]; lia|]. split; [lia|].
      split; [rewrite rn_app; destruct Hx2 as [-> | ->]; destruct (rn sR p1); cbn in *; try tauto; discriminate|].
      split; [rewrite V_two; lia|]. intros l r. follow HR0. rewrite !tk1. unfold RR. rewrite <- app_assoc, tokside_app.
      assert (Ds : s = 2 \/ s = 3) by lia. destruct Ds as [-> | ->]; [follow x2 | follow x3]; finish.
    + destruct (IH (n4 (p1 ++ [S x; 2]) + (s - 4))) with (u := p1 ++ [S x; 2]) (s := s - 4) as (q & a & k & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
      * rewrite n4_app. change [S x; 2] with ([S x] ++ [2]). rewrite n4_app. change (n4 [2]) with O. pose proof (n4_len [S x]) as HX. cbn [length] in HX. lia.
      * lia.
      * apply Forall_app; split; [exact Hp1 | wft].
      * rewrite app_length. cbn [length]. lia.
      * rewrite rn_app; destruct Hx2 as [-> | ->]; destruct (rn sR p1); cbn in *; try tauto; discriminate.
      * lia.
      * rewrite app_length, V_two. cbn [length]. replace (length p1 + 2) with (length u) by lia. lia.
      * exists q, a, (S k). split; [exact Q1|]. split; [rewrite app_length in Q2; cbn [length] in Q2; lia|]. split; [exact Q3|]. split; [exact Q4|]. rewrite V_two in Q5. split; [lia|]. intros l r.
        follow HR0. rewrite !tk1. replace (T s) with (T (4 + (s - 4))) by (f_equal; lia). follow (x4 (s - 4) (tok (tokside p1 (tok (l <* [1;1;1] <* [0]) 3)) x) r ltac:(lia)).
        rewrite tok1, <- tk1. follow (ers (p1 ++ [S x]) ltac:(apply Forall_app; split; [exact Hp1 | wft])).
        specialize (Q6 (l <* [1;1;1]) r). unfold CC in Q6. change [S x; 2] with ([S x] ++ [2]) in Q6. rewrite app_assoc, Es_app, Str_app_assoc in Q6. follow Q6. rewrite ones_l. finish.
  - (* last token 3 *)
    destruct (IH (n4 (p0 ++ [2]) + (s - 2))) with (u := p0 ++ [2]) (s := s - 2) as (q & a & k & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    * rewrite n4_app. change (n4 [2]) with O. lia.
    * lia.
    * apply Forall_app; split; [exact Hp0 | wft].
    * rewrite app_length. cbn [length]. lia.
    * rewrite rn_app. destruct (rn sR p0); cbn in *; try tauto; discriminate.
    * lia.
    * rewrite app_length, V_one. cbn [length]. rewrite Hlp. lia.
    * exists q, a, (S k). split; [exact Q1|]. split; [rewrite app_length in Q2; cbn [length] in Q2; lia|]. split; [exact Q3|]. split; [exact Q4|]. rewrite V_one in Q5. split; [lia|]. intros l r.
      follow HR0. rewrite !tk1. replace (T s) with (T (2 + (s - 2))) by (f_equal; lia). follow (x5 (s - 2) (tokside p0 (tok (l <* [1;1;1] <* [0]) 3)) r ltac:(lia)).
      follow (ers p0 Hp0). specialize (Q6 (l <* [1;1;1]) r). unfold CC in Q6. rewrite Es_app, Str_app_assoc in Q6. follow Q6. rewrite ones_l. finish.
Qed.

(** ** Gaps and marks *)
Definition good p a w (v : Z) := wf p /\ (a = 2 \/ a = 3) /\ 1 <= length p /\ rn sR p <> sX /\ w = length p + 2 /\
  (- 4 * V p + 2 * (Z.of_nat a - 2) = v)%Z /\ (v <= mk w)%Z.
Lemma z4 r : [0]^^4 *> r = [0;0] *> [0;0] *> r. Proof. reflexivity. Qed.
Lemma inc4 p a w v : good p a w v -> (v + 2 <= mk w)%Z -> exists p' a' k, good p' a' w (v + 2) /\
  forall l r, RR l (p ++ [a;2]) ([0]^^4 *> r) -->* RR (l <* [1]^^(3 * k)) (p' ++ [a';2]) r.
Proof.
  intros (Hp & Ha & Hl & HJ & -> & Hv & Hm) H2.
  destruct (settle _ p (a - 1) (le_n _) Hp Hl HJ ltac:(lia) ltac:(lia)) as (q & a' & k & Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  exists q, a', k. split; [unfold good; repeat split; try assumption; try lia|]. intros l r.
  rewrite z4. unfold RR. rewrite tokside_app. cbn [tokside fold_left]. follow up. rewrite tok1. specialize (Q6 l r). unfold CC in Q6.
  destruct Ha as [-> | ->].
  - change (tok (tok ?Y 3) 3) with (tokside [3;3] Y). follow lowa. follow (ers p Hp). follow Q6. finish.
  - change (tok (tok ?Y 4) 3) with (tokside [4;3] Y). follow lowb. follow (ers p Hp). follow Q6. finish.
Qed.
Lemma incs i : forall p a w v, good p a w v -> (v + 2 * Z.of_nat i <= mk w)%Z -> exists p' a' k, good p' a' w (v + 2 * Z.of_nat i) /\
  forall l r, RR l (p ++ [a;2]) ([0]^^(4 * i) *> r) -->* RR (l <* [1]^^(3 * k)) (p' ++ [a';2]) r.
Proof.
  induction i as [|i IH]; intros p a w v H Hm.
  - exists p, a, O. rewrite Z.add_0_r. split; [exact H|]. intros l r. finish.
  - destruct (inc4 p a w v H ltac:(lia)) as (p1 & a1 & k1 & H1 & R1). destruct (IH p1 a1 w _ H1 ltac:(lia)) as (p2 & a2 & k2 & H2 & R2).
    exists p2, a2, (k1 + k2). split; [replace (v + 2 * Z.of_nat (S i))%Z with (v + 2 + 2 * Z.of_nat i)%Z by lia; exact H2|]. intros l r.
    replace (4 * S i) with (4 + 4 * i) by lia. rewrite lpow_add, Str_app_assoc. follow R1. follow R2.
    replace (l <* [1]^^(3 * k1) <* [1]^^(3 * k2)) with (l <* [1]^^(3 * (k1 + k2))); [finish|]. rewrite side_app, <- lpow_add. do 2 f_equal. lia.
Qed.
Lemma good_ext p a w v : good p a w v -> good (p ++ [a;2]) 2 (S (S w)) (4 * v).
Proof.
  intros (Hp & Ha & Hl & HJ & -> & Hv & Hm). unfold good. rewrite app_length, V_two, mk_SS. cbn [length].
  split; [apply Forall_app; split; [exact Hp | wft]|]. split; [auto|]. split; [lia|]. split; [|split; [lia|]; split; lia].
  rewrite rn_app. destruct Ha as [-> | ->]; destruct (rn sR p); cbn in *; congruence.
Qed.
Lemma good_ext1 p a w v : good p a w v -> (v + 1 <= mk w)%Z -> good (p ++ [S a;3]) 2 (S (S w)) (4 * (v + 1)).
Proof.
  intros (Hp & Ha & Hl & HJ & -> & Hv & Hm) H1. unfold good. rewrite app_length, V_two, mk_SS. cbn [length].
  split; [apply Forall_app; split; [exact Hp | wft]|]. split; [auto|]. split; [lia|]. split; [|split; [lia|]; split; lia].
  rewrite rn_app. destruct Ha as [-> | ->]; [destruct (rn sR p); cbn in *; congruence|].
  destruct (rn sR p) eqn:E; cbn; try congruence; exfalso; pose proof (top_val p Hp (ltac:(tauto))) as TV;
    rewrite Nat.add_comm in H1; cbn [Nat.add] in H1; rewrite mk_SS in H1; lia.
Qed.
(* a gap of 2 i blanks and the mark behind it *)
Lemma gap i p a w v : good p a w v -> (v + Z.of_nat i <= mk w)%Z -> exists p' k, good p' 2 (S (S w)) (4 * (v + Z.of_nat i)) /\
  forall l r, RR l (p ++ [a;2]) ([0]^^(2 * i) *> [1;1;1;1;1;1] *> r) -->* RR (l <* [1]^^(3 * k)) (p' ++ [2;2]) r.
Proof.
  intros H Hm. pose proof (Nat.div_mod i 2 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound i 2 ltac:(lia)) as D2.
  destruct (incs (i / 2) p a w v H ltac:(lia)) as (q & b & k & H1 & R1).
  destruct (Nat.eq_dec (i mod 2) 0) as [E | E].
  - exists (q ++ [b;2]), k. split.
    + replace (4 * (v + Z.of_nat i))%Z with (4 * (v + 2 * Z.of_nat (i / 2)))%Z by lia. apply good_ext, H1.
    + intros l r. replace (2 * i) with (4 * (i / 2)) by lia. follow R1. unfold RR. follow ab. rewrite <- tokside_app. finish.
  - exists (q ++ [S b;3]), k. split.
    + replace (4 * (v + Z.of_nat i))%Z with (4 * (v + 2 * Z.of_nat (i / 2) + 1))%Z by lia. apply good_ext1; [exact H1 | lia].
    + intros l r. replace (2 * i) with (4 * (i / 2) + 2) by lia. rewrite lpow_add, Str_app_assoc. follow R1. change ([0]^^2) with [0;0]. unfold RR.
      rewrite (tokside_app q). cbn [tokside fold_left]. follow up. rewrite tok1. follow ab.
      change (tokside [2;2] (tok (tok ?Y (S b)) 3)) with (tokside ([S b;3] ++ [2;2]) Y). rewrite <- tokside_app, <- app_assoc. finish.
Qed.

(** ** The staircase and the blank tape behind it *)
Definition STAIR : side := [0]^^6 *> [1;1;1;1;1;1;1;1;1;1;1;1] *> [0;0;1;1;1;1] *> 0inf.
Fixpoint SS (j : nat) : side := match j with O => STAIR | S j' => [0]^^(2 * 4 ^ S j - 2) *> [1;1;1;1;1;1] *> SS j' end.
Lemma p4 j : 1 <= 4 ^ j. Proof. induction j; cbn [Nat.pow]; lia. Qed.
Lemma stair j : forall p a w v, good p a w v -> (16 * 4 ^ Z.of_nat (S j) <= 15 * (mk w - v))%Z -> exists p' v' k, good p' 2 (w + 2 * j + 2) v' /\
  (4 ^ Z.of_nat (S j) * (15 * (mk w - v) - 16 * 4 ^ Z.of_nat (S j)) <= 15 * (mk (w + 2 * j + 2) - v'))%Z /\
  forall l, RR l (p ++ [a;2]) (SS j) -->* RR (l <* [1]^^(3 * k)) (p' ++ [2;2]) ([1;1;1;1;1;1] *> [0;0;1;1;1;1] *> 0inf).
Proof.
  induction j as [|j IH]; intros p a w v H Hm.
  - change (4 ^ Z.of_nat 1)%Z with 4%Z in *. destruct (gap 3 p a w v H ltac:(lia)) as (p' & k & H1 & R1). exists p', (4 * (v + Z.of_nat 3))%Z, k.
    split; [replace (w + 2 * 0 + 2) with (S (S w)) by lia; exact H1|].
    split; [replace (w + 2 * 0 + 2) with (S (S w)) by lia; rewrite mk_SS; lia|]. intros l. cbn [SS]. unfold STAIR. follow R1. finish.
  - rewrite (Nat2Z.inj_succ (S j)), Z.pow_succ_r in * by lia. pose proof (p4 (S j)) as Hp4.
    assert (HN : Z.of_nat (4 ^ S j) = (4 ^ Z.of_nat (S j))%Z) by (rewrite Nat2Z.inj_pow; reflexivity).
    destruct (gap (4 ^ S (S j) - 1) p a w v H ltac:(rewrite Nat.pow_succ_r'; lia)) as (p1 & k1 & H1 & R1).
    destruct (IH p1 2 _ _ H1) as (p2 & v2 & k2 & H2 & HX & R2). { rewrite mk_SS, (Nat.pow_succ_r' 4 (S j)). lia. }
    exists p2, v2, (k1 + k2). split; [replace (w + 2 * S j + 2) with (S (S w) + 2 * j + 2) by lia; exact H2|].
    split.
    { replace (w + 2 * S j + 2) with (S (S w) + 2 * j + 2) by lia. etransitivity; [|exact HX]. rewrite mk_SS, (Nat.pow_succ_r' 4 (S j)), <- Z.mul_assoc.
      set (J := (4 ^ Z.of_nat (S j))%Z) in *. assert (0 < J)%Z by lia. nia. }
    intros l. cbn [SS].
    replace (2 * 4 ^ S (S j) - 2) with (2 * (4 ^ S (S j) - 1)) by lia. follow R1. follow R2.
    replace (l <* [1]^^(3 * k1) <* [1]^^(3 * k2)) with (l <* [1]^^(3 * (k1 + k2))); [finish|]. rewrite side_app, <- lpow_add. do 2 f_equal. lia.
Qed.
(* passes over the first part of the tokens until one gets through *)
Lemma through m : forall p, n4 p <= m -> wf p -> rn sR p <> sX -> exists q k, wf q /\ rn sR q <> sX /\ length q = length p /\ V q = V p /\
  forall l r, tok (l <* [0]) 3 {{A}}> [0;0;0;0] *> Es p *> r -->* tokside q (tok (l <* [1]^^(3 * k) <* [0]) 3) <* [0] {{E}}> r.
Proof.
  induction m as [m IH] using lt_wf_ind. intros p Hm Hp HJ.
  destruct (mid_good p [] Hp (conj (Forall_nil _) I) HJ) as (q & b & H & HJ' & Hlp & Hn). cbn [rev app length Nat.add] in *.
  destruct (mid_run p [] q b Hp (conj (Forall_nil _) I) H) as (Hq & _ & HR). cbn [rev tokside fold_left] in HR.
  destruct (mid_V p [] q b H) as [HVp _]. cbn [rev app] in HVp.
  destruct b; cbn [after] in HR.
  - exists q, (S O). split; [exact Hq|]. split; [exact HJ'|]. split; [exact Hlp|]. split; [exact HVp|]. intros l r. follow turn3. follow HR. finish.
  - destruct (IH (n4 q) ltac:(specialize (Hn eq_refl); lia) q (le_n _) Hq HJ') as (q' & k & Q1 & Q2 & Q3 & Q5 & Q4).
    exists q', (S k). split; [exact Q1|]. split; [exact Q2|]. split; [lia|]. split; [congruence|]. intros l r. follow turn3. follow HR. follow (Q4 (l <* [1;1;1]) r). rewrite ones_l. finish.
Qed.
Lemma last1 l r : tokside [3;3;2] l <* [0] {{E}}> Es [4] *> [1] *> [0;0;0;0] *> r -->* tokside [3;4] l {{A}}> [0;0;0;0] *> T 2 *> r.
Proof. unfold Es, ee. cbn [Nat.sub app]. rw l r. Qed.
(* the last marks, then blank tape: up to the maximum with top digit 2 *)
Theorem stair_end p w v : good p 2 w v -> Nat.even w = false -> exists n k, 2 * n = w + 1 /\ (16 * 4 ^ Z.of_nat n - 96 * v - 37 - 15 * Z.of_nat n <= 9 * Z.of_nat k)%Z /\
  forall l, RR l (p ++ [2;2]) ([1;1;1;1;1;1] *> [0;0;1;1;1;1] *> 0inf) -->* C (l <* [1]^^(3 * k)) (2 :: D32 n) (S O).
Proof.
  intros H Ho. destruct (good_ext p 2 w v H) as (Hp & _ & _ & HJ & Hw & HVP & _). set (P := p ++ [2;2]) in *.
  destruct (through _ P (le_n _) Hp HJ) as (q & k & Q1 & Q2 & Q3 & HVq & Q4).
  assert (HF : rn sR (q ++ [3;4]) = sF) by (rewrite rn_app; destruct (rn sR q); cbn; congruence).
  assert (Hu : wf (q ++ [3;4])) by (apply Forall_app; split; [exact Q1 | wft]).
  destruct (fill (q ++ [3;4]) 2 Hu ltac:(lia)) as (m & k2 & [_ Hm] & Hmw & Hlm & HPm & R2).
  { unfold full. rewrite rn_app, HF, rn_F. discriminate. }
  destruct (mx_word m Hmw) as (M1 & M2 & _). rewrite app_length in Hlm. cbn [length] in Hlm.
  assert (Hln : exists n, m = 2 :: D32 n /\ 2 * n = w + 1).
  { destruct Hm as [Hm | Hm]; [rewrite (M1 Hm) in Hlm; cbn in Hlm; lia|]. destruct (M2 Hm) as (n & [[-> _] | ->]); cbn [length] in Hlm; rewrite len_D32 in Hlm.
    - exfalso. assert (E : w = 2 * (n - 1)) by lia. rewrite E, Nat.even_mul in Ho. discriminate.
    - exists n. split; [reflexivity | lia]. }
  destruct Hln as (n & -> & Hn). exists n, (k + k2). split; [exact Hn|]. split.
  { pose proof (phi_mx2 n) as HF2. unfold phi at 2 in HPm. change (full (q ++ [3;4]) 2) with ((q ++ [3;4]) ++ [4]) in HPm. rewrite <- app_assoc, V_app, HVq in HPm. cbn [app fold_left Nat.add] in HPm.
    fold P in HVP. lia. }
  intros l. unfold RR. follow ab.
  follow (tail0 (tokside P (tok (l <* [0]) 3))). follow (ers P Hp). change (Es [3;3;2;4]) with (Es [3;3;2] ++ Es [4]). rewrite Str_app_assoc.
  follow Q4. follow (rds [3;3;2] ltac:(unfold t23; repeat (apply Forall_cons; [lia|]); apply Forall_nil)).
  assert (E : [0;0;0;0] *> 0inf = 0inf) by (change [0;0;0;0] with ([0]^^4); rewrite lpow_all0 by solve_const0_eq; reflexivity).
  pose proof (last1 (tokside q (tok (l <* [1]^^(3 * k) <* [0]) 3)) 0inf) as L1. rewrite E in L1. follow L1. rewrite <- tokside_app.
  follow (ers (q ++ [3;4]) Hu). specialize (R2 (l <* [1]^^(3 * k))). unfold C in R2 at 1. follow R2.
  replace (l <* [1]^^(3 * k) <* [1]^^(3 * k2)) with (l <* [1]^^(3 * (k + k2))); [finish|]. rewrite side_app, <- lpow_add. do 2 f_equal. lia.
Qed.
End Marks.
Print Assumptions Marks.stair_end.
