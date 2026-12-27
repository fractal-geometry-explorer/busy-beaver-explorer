(* Counting on blank tape, on token lists. Between two passes the tape is  l 0 0 1^3 A> 0^4 Es u T s 0^inf : a leading
   token 3, then the erased tokens u (2, 3 or 4) and the end T s = 0^s 1^7. Read t - 2 as a digit: u followed by s is a
   number in base -2, in which a digit 2 is a carry on its way to the left. One pass sends every carry two places to
   the left (or cancels it against a 1) and, if it gets through to the end, adds one. The number counts up to its
   maximum  1 0 1 0 ... 1  (or  0 1 0 1 0 ... 1)  and no carry reaches the leading token before that, as long as the
   list does not start with a carry that has only  1 0 1 0 ...  (or  0 1 0 1 0 ...)  before it. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD TailH.
From BusyCoq Require Return.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Module Count.
Import Ours. Import Return.Ret.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(** ** One pass *)
Fixpoint sw (st u : list nat) (s : nat) : option (list nat * nat) :=
  match u with
  | [] => match s with
    | O => Some (rev st, S O) | S O => Some (rev st, 2)
    | _ => match st with 2 :: x :: st => Some (rev (3 :: S x :: st), S O) | 3 :: st => Some (rev st ++ [2], O) | _ => None end end
  | 4 :: u => match st with 2 :: x :: st => sw (2 :: 3 :: S x :: st) u s | 3 :: st => Some (rev st ++ [2;2] ++ u, s) | _ => None end
  | t :: u => sw (t :: st) u s
  end.
Definition gd (st : list nat) := wf st /\ match st with 4 :: _ => False | 2 :: 4 :: _ => False | _ => True end.

Lemma sw_run u : forall st s v s', wf u -> s <= 2 -> gd st -> sw st u s = Some (v, s') -> wf v /\ s' <= 2 /\ forall l,
  tokside (rev st) l <* [0] {{E}}> Es u *> T s *> 0inf -->* l {{A}}> [0;0;0;0] *> Es v *> T s' *> 0inf.
Proof.
  induction u as [|t u IH]; intros st s v s' Hu Hs [Hw Hg] H.
  - cbn [sw Es] in *. destruct s as [|[|[|s]]]; [| | |lia].
    + injection H as <- <-. split; [apply wf_rev, Hw|]. split; [lia|]. intros l. rewrite T_blank. follow end0. follow (ers _ (wf_rev _ Hw)). finish.
    + injection H as <- <-. split; [apply wf_rev, Hw|]. split; [lia|]. intros l. rewrite T_blank. follow end1. follow (ers _ (wf_rev _ Hw)). finish.
    + destruct st as [|t st]; [discriminate|]. inversion Hw as [|? ? Ht Hw']; subst. destruct Ht as [-> | [-> | ->]]; [| |contradiction].
      * destruct st as [|x st]; [discriminate|]. injection H as <- <-. inversion Hw' as [|? ? Hx Hw2]; subst.
        assert (Hx' : x = 2 \/ x = 3) by (destruct Hx as [-> | [-> | ->]]; tauto).
        assert (HW : wf (rev (3 :: S x :: st))) by (apply wf_rev, (wf3 x st Hx' Hw2)).
        split; [exact HW|]. split; [lia|]. intros l. rewrite T_blank, tk_cons. follow end2.
        rewrite tk_cons, tok1, <- !tk_cons. follow (ers _ HW). finish.
      * injection H as <- <-. split; [apply Forall_app; split; [apply wf_rev, Hw' | wft]|]. split; [lia|]. intros l. rewrite tk_cons. follow end3.
        follow (ers _ (wf_rev _ Hw')). rewrite Es_app, Str_app_assoc. finish.
  - inversion Hu as [|? ? Ht Hu']; subst. cbn [Es]. destruct Ht as [-> | [-> | ->]]; cbn [sw] in H.
    + destruct (IH (2 :: st) s v s' Hu' Hs) as (Hv & Hs' & HR); [|exact H|].
      { split; [constructor; auto|]. destruct st as [|x st]; [exact I|]. inversion Hw as [|? ? Hx _]; subst. destruct Hx as [-> | [-> | ->]]; auto. }
      split; [exact Hv|]. split; [exact Hs'|]. intros l. rewrite Str_app_assoc. follow rd2. specialize (HR l). rewrite tk_cons in HR. follow HR. finish.
    + destruct (IH (3 :: st) s v s' Hu' Hs) as (Hv & Hs' & HR); [split; [constructor; auto | exact I] | exact H|].
      split; [exact Hv|]. split; [exact Hs'|]. intros l. rewrite Str_app_assoc. follow rd3. specialize (HR l). rewrite tk_cons in HR. follow HR. finish.
    + destruct st as [|t st]; [discriminate|]. inversion Hw as [|? ? Ht Hw']; subst. destruct Ht as [-> | [-> | ->]]; [| |contradiction].
      * destruct st as [|x st]; [discriminate|]. inversion Hw' as [|? ? Hx Hw2]; subst.
        assert (Hx' : x = 2 \/ x = 3) by (destruct Hx as [-> | [-> | ->]]; tauto).
        destruct (IH (2 :: 3 :: S x :: st) s v s' Hu' Hs) as (Hv & Hs' & HR); [split; [exact (proj2 (wf3 x st Hx' Hw2)) | exact I] | exact H|].
        split; [exact Hv|]. split; [exact Hs'|]. intros l. rewrite tk_cons, Str_app_assoc. follow site.
        specialize (HR l). rewrite !tk_cons in HR. rewrite tk_cons, tok1. follow HR. finish.
      * injection H as <- <-.
        split; [apply Forall_app; split; [apply wf_rev, Hw' | apply Forall_cons; [lia|]; apply Forall_cons; [lia | exact Hu']]|]. split; [exact Hs|]. intros l. rewrite tk_cons, Str_app_assoc. follow die.
        follow (ers _ (wf_rev _ Hw')). rewrite Es_app, Str_app_assoc. finish.
Qed.

(** ** The state of the counter, and one round *)
Definition C l u s : Q * tape := tok (l <* [0]) 3 {{A}}> [0;0;0;0] *> Es u *> T s *> 0inf.
Lemma turn3 l r : tok (l <* [0]) 3 {{A}}> [0;0;0;0] *> r -->* tok (l <* [1;1;1] <* [0]) 3 <* [0] {{E}}> r. Proof. ru l r. Qed.
Lemma round u s v s' l : wf u -> s <= 2 -> sw [] u s = Some (v, s') -> wf v /\ s' <= 2 /\ C l u s -->* C (l <* [1;1;1]) v s'.
Proof.
  intros Hu Hs H. destruct (sw_run u [] s v s' Hu Hs (conj (Forall_nil _) I) H) as (Hv & Hs' & HR).
  split; [exact Hv|]. split; [exact Hs'|]. unfold C. follow turn3. apply (HR (tok (l <* [1;1;1] <* [0]) 3)).
Qed.

(** ** No carry reaches the leading token *)
Inductive qs := sR | sA | sB | sF | sX.
Definition nx q t := match q, t with
  | sR, 2 => sA | sR, 3 => sB | sA, 2 => sF | sA, 3 => sB | sB, 2 => sA | sB, 3 => sF | sB, 4 => sF | sF, _ => sF | _, _ => sX end.
Definition rn q l := fold_left nx l q.
Lemma rn_app q a b : rn q (a ++ b) = rn (rn q a) b. Proof. apply fold_left_app. Qed.
Lemma rn_F l : rn sF l = sF. Proof. induction l; auto. Qed.
Lemma rn_X l : rn sX l = sX. Proof. induction l as [|a l IH]; [reflexivity|]. cbn. destruct a as [|[|[|[|]]]]; exact IH. Qed.

Definition V l : Z := fold_left (fun a t => -2 * a + (Z.of_nat t - 2))%Z l 0%Z.
Fixpoint n4 l : nat := match l with [] => O | 4 :: l => S (n4 l) | _ :: l => n4 l end.
Lemma V_app a b : V (a ++ b) = fold_left (fun a t => -2 * a + (Z.of_nat t - 2))%Z b (V a). Proof. apply fold_left_app. Qed.
Lemma n4_app a b : n4 (a ++ b) = n4 a + n4 b.
Proof. induction a as [|t a IH]; [reflexivity|]. cbn [app]. destruct t as [|[|[|[|[|t]]]]]; cbn [n4]; rewrite IH; lia. Qed.
Lemma n4_len a : n4 a <= length a.
Proof. induction a as [|t a IH]; [auto|]. destruct t as [|[|[|[|[|t]]]]]; cbn [n4 length]; lia. Qed.
Lemma V_bound l : wf l -> (Z.abs (V l) <= 2 * 2 ^ Z.of_nat (length l))%Z.
Proof.
  intros H. enough (Z.abs (V l) <= 2 * 2 ^ Z.of_nat (length l) - 2)%Z by lia. induction l as [|t l IH] using rev_ind; [cbn; lia|].
  apply Forall_app in H as [H Ht]. inversion Ht as [|? ? Ht' _]; subst. specialize (IH H). rewrite V_app, app_length. cbn [fold_left length].
  replace (length l + 1) with (S (length l)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

(* the full list: u, then the end *)
Definition full u s := u ++ [s + 2].
Definition mx u s := s = S O /\ (rn sR u = sR \/ rn sR u = sA).
Ltac acc := rewrite !V_app; cbn [fold_left]; match goal with |- fold_left ?f ?l ?a = fold_left ?f ?l ?b => replace a with b by lia; reflexivity end.
Lemma rvc (t : nat) st u : rev (t :: st) ++ u = rev st ++ t :: u. Proof. cbn [rev]. rewrite <- app_assoc. reflexivity. Qed.
Lemma sw_good u : forall st s, wf u -> s <= 2 -> gd st -> rn sR (full (rev st ++ u) s) <> sX -> ~ mx (rev st ++ u) s ->
  exists v s', sw st u s = Some (v, s') /\ rn sR (full v s') <> sX /\ length v = length st + length u /\
    ((V (full v s') = V (full (rev st ++ u) s) + 1)%Z \/ V (full v s') = V (full (rev st ++ u) s) /\ n4 (full v s') < n4 (full (rev st ++ u) s)).
Proof.
  unfold full. induction u as [|t u IH]; intros st s Hu Hs [Hw Hg] HJ HM.
  - rewrite app_nil_r in *. cbn [sw]. destruct s as [|[|[|s]]]; [| | |lia].
    + exists (rev st), (S O). split; [reflexivity|]. split; [|split; [rewrite rev_length; cbn; lia | left; rewrite !V_app; cbn; lia]].
      rewrite rn_app in *. destruct (rn sR (rev st)); cbn in *; congruence.
    + exists (rev st), 2. split; [reflexivity|]. split; [|split; [rewrite rev_length; cbn; lia | left; rewrite !V_app; cbn; lia]].
      unfold mx in HM. rewrite rn_app in *. destruct (rn sR (rev st)); cbn in *; try congruence; exfalso; apply HM; auto.
    + destruct st as [|t st]; [exfalso; apply HJ; reflexivity|]. inversion Hw as [|? ? Ht Hw']; subst. destruct Ht as [-> | [-> | ->]]; [| |contradiction].
      * destruct st as [|x st]; [exfalso; apply HJ; reflexivity|]. inversion Hw' as [|? ? Hx Hw2]; subst.
        eexists _, _. split; [reflexivity|]. cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *.
        split; [|split; [rewrite !app_length, rev_length; cbn; lia | left; rewrite !V_app; cbn [fold_left]; lia]].
        rewrite rn_app in *. destruct Hx as [-> | [-> | ->]]; [| |contradiction]; destruct (rn sR (rev st)); cbn in *; congruence.
      * eexists _, _. split; [reflexivity|]. cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *.
        split; [|split; [rewrite !app_length, rev_length; cbn; lia | right; split; [rewrite !V_app; cbn [fold_left]; lia | rewrite !n4_app; cbn; lia]]].
        rewrite rn_app in *. destruct (rn sR (rev st)); cbn in *; congruence.
  - inversion Hu as [|? ? Ht Hu']; subst. destruct Ht as [-> | [-> | ->]]; cbn [sw].
    + destruct (IH (2 :: st) s Hu' Hs) as (v & s' & H); [|rewrite rvc; exact HJ | rewrite rvc; exact HM|].
      { split; [constructor; auto|]. destruct st as [|x st]; [exact I|]. inversion Hw as [|? ? Hx _]; subst. destruct Hx as [-> | [-> | ->]]; auto. }
      exists v, s'. rewrite rvc in H. cbn [length] in *. rewrite (Nat.add_succ_r (length st)). exact H.
    + destruct (IH (3 :: st) s Hu' Hs) as (v & s' & H); [split; [constructor; auto | exact I] | rewrite rvc; exact HJ | rewrite rvc; exact HM|].
      exists v, s'. rewrite rvc in H. cbn [length] in *. rewrite (Nat.add_succ_r (length st)). exact H.
    + destruct st as [|t st]; [exfalso; apply HJ; cbn; apply rn_X|]. inversion Hw as [|? ? Ht Hw']; subst. destruct Ht as [-> | [-> | ->]]; [| |contradiction].
      * destruct st as [|x st]; [exfalso; apply HJ; cbn; apply rn_X|]. inversion Hw' as [|? ? Hx Hw2]; subst.
        assert (Hx' : x = 2 \/ x = 3) by (destruct Hx as [-> | [-> | ->]]; tauto).
        cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *.
        assert (HF : rn sR (rev st ++ [S x; 3; 2]) = sF).
        { rewrite !rn_app in *. destruct Hx' as [-> | ->]; destruct (rn sR (rev st)); cbn in *; try congruence; exfalso; apply HJ, rn_X. }
        destruct (IH (2 :: 3 :: S x :: st) s Hu' Hs) as (v & s' & H1 & H2 & H3 & H4).
        { split; [exact (proj2 (wf3 x st Hx' Hw2)) | exact I]. }
        { cbn [rev]. rewrite <- !app_assoc. cbn [app]. change (S x :: 3 :: 2 :: u ++ [s + 2]) with ([S x; 3; 2] ++ u ++ [s + 2]). rewrite app_assoc, rn_app, HF, rn_F. discriminate. }
        { unfold mx. cbn [rev]. rewrite <- !app_assoc. cbn [app]. change (S x :: 3 :: 2 :: u) with ([S x; 3; 2] ++ u). rewrite app_assoc, rn_app, HF, rn_F. intros [_ [H | H]]; discriminate. }
        exists v, s'. split; [exact H1|]. split; [exact H2|]. split; [rewrite H3; cbn [length]; lia|].
        cbn [rev] in H4. rewrite <- !app_assoc in H4. cbn [app] in H4.
        replace (V (rev st ++ S x :: 3 :: 2 :: u ++ [s + 2])) with (V (rev st ++ x :: 2 :: 4 :: u ++ [s + 2])) in H4.
        2:{ acc. }
        assert (E1 : n4 (rev st ++ S x :: 3 :: 2 :: u ++ [s + 2]) = n4 (rev st ++ [S x]) + n4 (u ++ [s + 2])).
        { change (S x :: 3 :: 2 :: u ++ [s + 2]) with ([S x] ++ [3;2] ++ u ++ [s + 2]). rewrite (n4_app (rev st)), (n4_app [S x]), (n4_app [3;2]), (n4_app (rev st)). change (n4 [3;2]) with O. lia. }
        assert (E2 : n4 (rev st ++ x :: 2 :: 4 :: u ++ [s + 2]) = S (n4 (rev st) + n4 (u ++ [s + 2]))).
        { change (x :: 2 :: 4 :: u ++ [s + 2]) with ([x;2;4] ++ u ++ [s + 2]). rewrite (n4_app (rev st)), (n4_app [x;2;4]). replace (n4 [x;2;4]) with 1%nat by (destruct Hx' as [-> | ->]; reflexivity). lia. }
        rewrite E1 in H4. rewrite E2.
        assert (n4 (rev st ++ [S x]) <= S (n4 (rev st))) by (rewrite n4_app; destruct Hx' as [-> | ->]; cbn; lia). lia.
      * eexists _, _. split; [reflexivity|]. cbn [rev] in *. rewrite <- !app_assoc in *. cbn [app] in *.
        split; [|split; [rewrite !app_length, rev_length; cbn; lia | right; split; [acc | rewrite !n4_app; cbn; lia]]].
        change (3 :: 4 :: u ++ [s + 2]) with ([3;4] ++ u ++ [s + 2]) in HJ. change (2 :: 2 :: u ++ [s + 2]) with ([2;2] ++ u ++ [s + 2]). rewrite !rn_app in *.
        destruct (rn sR (rev st)); cbn in *; rewrite ?rn_F, ?rn_X in *; congruence.
Qed.

(** ** Up to the maximum *)
Lemma mx_word u : wf u -> (rn sR u = sR -> u = []) /\ (rn sR u = sA -> exists k, u = D32 k /\ 1 <= k \/ u = 2 :: D32 k) /\
  (rn sR u = sB -> exists k, u = D32 k ++ [3] \/ u = 2 :: D32 k ++ [3]).
Proof.
  induction u as [|t u IH] using rev_ind; intros Hu.
  - split; [auto|]. split; intros H; discriminate.
  - apply Forall_app in Hu as [Hu Ht]. inversion Ht as [|? ? Ht' _]; subst. clear Ht. destruct (IH Hu) as (I1 & I2 & I3). rewrite !rn_app. cbn [rn fold_left].
    split; [|split]; intros H.
    + exfalso. destruct (rn sR u); destruct Ht' as [-> | [-> | ->]]; discriminate.
    + destruct (rn sR u) eqn:E; destruct Ht' as [-> | [-> | ->]]; try discriminate.
      * rewrite (I1 eq_refl). exists O. right. reflexivity.
      * destruct (I3 eq_refl) as (k & [-> | ->]).
        -- exists (S k). left. split; [rewrite <- app_assoc, D32_snoc; reflexivity | lia].
        -- exists (S k). right. cbn [app]. rewrite <- app_assoc. f_equal. symmetry. apply D32_snoc.
    + destruct (rn sR u) eqn:E; destruct Ht' as [-> | [-> | ->]]; try discriminate.
      * rewrite (I1 eq_refl). exists O. left. reflexivity.
      * destruct (I2 eq_refl) as (k & [[-> _] | ->]); exists k; [left | right]; reflexivity.
Qed.
Lemma ones_l (l : side) a : l <* [1;1;1] <* [1]^^(3 * a) = l <* [1]^^(3 * S a).
Proof. change [1;1;1] with ([1]^^3). rewrite side_app, <- lpow_add. do 2 f_equal. lia. Qed.
Lemma sw_len u : forall st s v s', sw st u s = Some (v, s') -> length v = length st + length u.
Proof.
  induction u as [|t u IH]; intros st s v s' H; cbn [sw] in H.
  - destruct s as [|[|s]]; [injection H as <- _; rewrite rev_length; cbn; lia .. |].
    destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; injection H as <- _; cbn [rev];
      repeat (rewrite ?app_length, ?rev_length; cbn [length]); lia.
  - assert (D : sw (t :: st) u s = Some (v, s') \/ (exists x st', st = 2 :: x :: st' /\ sw (2 :: 3 :: S x :: st') u s = Some (v, s')) \/
      exists st', st = 3 :: st' /\ v = rev st' ++ [2;2] ++ u).
    { destruct t as [|[|[|[|[|t]]]]]; auto. destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; right; [left | right].
      - exists x, st. auto.
      - exists st. injection H as <- _. auto. }
    destruct D as [H' | [(x & st' & -> & H') | (st' & -> & ->)]].
    + rewrite (IH _ _ _ _ H'). cbn [length]. lia.
    + rewrite (IH _ _ _ _ H'). cbn [length]. lia.
    + rewrite !app_length, rev_length. cbn [length]. lia.
Qed.
(** ** What a round adds: 4 V - (sum of the tokens) grows by exactly 3 *)
Definition phi u s : Z := (4 * V (full u s) - Z.of_nat (tsum u + s))%Z.
Lemma V_shift b : forall x, fold_left (fun a t => -2 * a + (Z.of_nat t - 2))%Z b x = (x * (-2) ^ Z.of_nat (length b) + V b)%Z.
Proof.
  induction b as [|t b IH] using rev_ind; intros x; [cbn; lia|]. rewrite fold_left_app, V_app, IH, app_length. cbn [fold_left length].
  rewrite Nat.add_1_r, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma V_split a b : V (a ++ b) = (V a * (-2) ^ Z.of_nat (length b) + V b)%Z.
Proof. rewrite V_app. apply V_shift. Qed.
Lemma phi_pre p u s v s' : length u = length v -> (phi (p ++ u) s - phi (p ++ v) s' = phi u s - phi v s')%Z.
Proof.
  intros H. unfold phi, full. rewrite <- !app_assoc, !(V_split p), !tsum_app, !app_length, H. cbn [length]. lia.
Qed.
Lemma tsum_rev l : tsum (rev l) = tsum l.
Proof. induction l as [|t l IH]; [reflexivity|]. cbn [rev]. rewrite tsum_app, IH. unfold tsum. cbn [fold_right]. lia. Qed.
Lemma sw_phi u : forall st s v s', s <= 2 -> sw st u s = Some (v, s') -> (phi v s' = phi (rev st ++ u) s + 3)%Z.
Proof.
  induction u as [|t u IH]; intros st s v s' Hs H; cbn [sw] in H.
  - rewrite app_nil_r. destruct s as [|[|[|s]]]; [injection H as <- <-; unfold phi, full; rewrite !V_app; cbn [fold_left]; lia ..| |lia].
    destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; injection H as <- <-; cbn [rev];
      rewrite <- ?app_assoc; cbn [app]; unfold phi, full; rewrite <- ?app_assoc; cbn [app]; rewrite !V_app, !tsum_app; cbn [fold_left tsum fold_right]; lia.
  - assert (D : sw (t :: st) u s = Some (v, s') \/ (t = 4 /\ exists x st', st = 2 :: x :: st' /\ sw (2 :: 3 :: S x :: st') u s = Some (v, s')) \/
      t = 4 /\ exists st', st = 3 :: st' /\ v = rev st' ++ [2;2] ++ u /\ s' = s).
    { destruct t as [|[|[|[|[|t]]]]]; auto. destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; right; [left | right]; (split; [reflexivity|]).
      - exists x, st. auto.
      - exists st. injection H as <- <-. auto. }
    destruct D as [H' | [(-> & x & st' & -> & H') | (-> & st' & -> & -> & ->)]].
    + apply IH in H'; [|exact Hs]. rewrite rvc in H'. exact H'.
    + apply IH in H'; [|exact Hs]. rewrite !rvc in *. rewrite H'. unfold phi, full. rewrite <- !app_assoc. cbn [app]. rewrite !tsum_app. cbn [tsum fold_right].
      replace (V (rev st' ++ S x :: 3 :: 2 :: u ++ [s + 2])) with (V (rev st' ++ x :: 2 :: 4 :: u ++ [s + 2])) by (symmetry; acc). lia.
    + rewrite rvc. unfold phi, full. rewrite <- !app_assoc. cbn [app]. rewrite !tsum_app. cbn [tsum fold_right].
      replace (V (rev st' ++ 2 :: 2 :: u ++ [s + 2])) with (V (rev st' ++ 3 :: 4 :: u ++ [s + 2])) by (symmetry; acc). lia.
Qed.

(* the round that reaches the maximum changes no token *)
Definition fx q := q = sF \/ q = sX.
Lemma fx_app a b : fx (rn sR a) -> fx (rn sR (a ++ b)).
Proof. rewrite rn_app. intros [-> | ->]; [left; apply rn_F | right; apply rn_X]. Qed.
Lemma sw_back u : forall st s v s', Forall (le 2) st -> wf u -> sw st u s = Some (v, s') -> v = rev st ++ u /\ s' = S s \/ s' = O \/ fx (rn sR v).
Proof.
  assert (H3 : forall a x, 2 <= x -> fx (rn sR (a ++ [S x; 3]))).
  { intros a x Hx. rewrite rn_app. destruct x as [|[|[|[|x]]]]; [lia | lia | ..]; destruct (rn sR a); cbn; unfold fx; auto. }
  induction u as [|t u IH]; intros st s v s' Hw Hu H; cbn [sw] in H.
  - rewrite app_nil_r. destruct s as [|[|s]]; [injection H as <- <-; auto ..|].
    destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; injection H as <- <-; [|auto].
    right. right. cbn [rev]. rewrite <- app_assoc. apply H3. inversion Hw as [|? ? _ Hw1]; subst. inversion Hw1; assumption.
  - inversion Hu as [|? ? Ht Hu']; subst.
    assert (D : sw (t :: st) u s = Some (v, s') \/ (exists x st', st = 2 :: x :: st' /\ sw (2 :: 3 :: S x :: st') u s = Some (v, s')) \/
      exists st', st = 3 :: st' /\ v = rev st' ++ [2;2] ++ u).
    { destruct t as [|[|[|[|[|t]]]]]; auto. destruct st as [|[|[|[|[|t]]]] st]; try discriminate; [destruct st as [|x st]; [discriminate|]|]; right.
      - left. exists x, st. auto.
      - right. exists st. injection H as <- _. auto. }
    destruct D as [H' | [(x & st' & -> & H') | (st' & -> & ->)]].
    + apply IH in H'; [|apply Forall_cons; [lia | assumption] | exact Hu']. rewrite rvc in H'. exact H'.
    + apply IH in H'; [| | exact Hu'].
      * destruct H' as [[-> _] | H']; [|tauto]. inversion Hw as [|? ? _ Hw1]; subst. inversion Hw1; subst. right. right. rewrite !rvc. change (rev st' ++ S x :: 3 :: 2 :: u) with (rev st' ++ [S x;3] ++ 2 :: u). rewrite app_assoc. apply fx_app, H3. assumption.
      * inversion Hw as [|? ? _ Hw1]; subst. inversion Hw1; subst. apply Forall_cons; [lia|]. apply Forall_cons; [lia|]. apply Forall_cons; [lia | assumption].
    + right. right. rewrite app_assoc. apply fx_app. rewrite rn_app. destruct (rn sR (rev st')); cbn; unfold fx; auto.
Qed.
Lemma sw_t23 u : forall st, t23 u -> sw st u O = Some (rev st ++ u, S O).
Proof.
  induction u as [|t u IH]; intros st H; cbn [sw]; [rewrite app_nil_r; reflexivity|]. inversion H as [|? ? Ht H']; subst.
  destruct Ht as [-> | ->]; rewrite (IH _ H'), rvc; reflexivity.
Qed.
Theorem fill_pre u s : wf u -> s <= 2 -> rn sR (full u s) <> sX -> ~ mx u s -> exists v r, mx v (S O) /\ wf v /\ length v = length u /\
  phi v O = (phi u s + 3 * Z.of_nat r)%Z /\ forall l, C l u s -->* C (l <* [1]^^(3 * r)) v O.
Proof.
  remember (Z.to_nat ((2 * 2 ^ Z.of_nat (S (length u)) - V (full u s)) * (Z.of_nat (length u) + 3) + Z.of_nat (n4 (full u s)))) as m eqn:Em.
  revert u s Em. induction m as [m IH] using lt_wf_ind. intros u s Em Hu Hs HJ.
  intros HM.
  { destruct (sw_good u [] s Hu Hs (conj (Forall_nil _) I) HJ HM) as (v & s' & H & HJ' & Hl & HV). cbn [rev app length Nat.add] in *.
    assert (W1 : wf v /\ s' <= 2) by (destruct (round u s v s' 0inf Hu Hs H) as (P & Q & _); auto). destruct W1 as [Hv Hs'].
    assert (Hfu : forall u s, wf u -> s <= 2 -> wf (full u s)) by (intros; apply Forall_app; split; [assumption | wft]).
    pose proof (sw_phi u [] s v s' Hs H) as HP. cbn [rev app] in HP.
    assert (D : mx v s' \/ ~ mx v s').
    { unfold mx. destruct (Nat.eq_dec s' (S O)) as [E | E]; [|right; tauto]. destruct (rn sR v); auto; right; intros [_ [E1 | E1]]; discriminate. }
    destruct D as [D | HM'].
    { destruct D as [-> D]. destruct (sw_back u [] s v (S O) (Forall_nil _) Hu H) as [[E1 E2] | [E1 | [E1 | E1]]]; [|discriminate | destruct D; congruence ..].
      cbn [rev app] in E1. subst v. injection E2 as <-. exists u, O. split; [split; auto|]. split; [exact Hu|]. split; [reflexivity|]. split; [lia|]. intros l. finish. }
    pose proof (V_bound _ (Hfu _ _ Hu Hs)) as B1. pose proof (V_bound _ (Hfu _ _ Hv Hs')) as B2.
    pose proof (n4_len (full v s')) as N2. pose proof (n4_len (full u s)) as N1.
    unfold full in B1, B2, N1, N2. rewrite app_length in *. cbn [length] in *. rewrite Hl in *. rewrite Nat.add_1_r in *.
    fold (full u s) in *. fold (full v s') in *.
    set (P := (2 * 2 ^ Z.of_nat (S (length u)))%Z) in *.
    destruct (IH (Z.to_nat ((P - V (full v s')) * (Z.of_nat (length u) + 3) + Z.of_nat (n4 (full v s'))))) with (u := v) (s := s') as (w & r & Hw & Hww & Hlw & HPw & HR).
    + subst m. apply Z2Nat.inj_lt; [nia | nia |]. destruct HV as [-> | [-> HV]]; nia.
    + rewrite Hl. reflexivity.
    + exact Hv.
    + exact Hs'.
    + exact HJ'.
    + exact HM'.
    + exists w, (S r). split; [exact Hw|]. split; [exact Hww|]. split; [congruence|]. split; [lia|]. intros l.
      destruct (round u s v s' l Hu Hs H) as (_ & _ & H1). follow H1. follow HR. rewrite ones_l. finish. }
Qed.
Theorem fill u s : wf u -> s <= 2 -> rn sR (full u s) <> sX -> exists v r, mx v (S O) /\ wf v /\ length v = length u /\
  phi v (S O) = (phi u s + 3 * Z.of_nat r)%Z /\ forall l, C l u s -->* C (l <* [1]^^(3 * r)) v (S O).
Proof.
  intros Hu Hs HJ. assert (D : mx u s \/ ~ mx u s).
  { unfold mx. destruct (Nat.eq_dec s (S O)) as [E | E]; [|right; tauto]. destruct (rn sR u); auto; right; intros [_ [H | H]]; discriminate. }
  destruct D as [[-> HM] | HM].
  - exists u, O. split; [split; auto|]. split; [exact Hu|]. split; [reflexivity|]. split; [lia|]. intros l. finish.
  - destruct (fill_pre u s Hu Hs HJ HM) as (v & r & [_ Hm] & Hv & Hl & HP & HR).
    assert (Hv3 : t23 v).
    { destruct (mx_word v Hv) as (M1 & M2 & _). destruct Hm as [Hm | Hm]; [rewrite (M1 Hm); constructor|]. destruct (M2 Hm) as (k & [[-> _] | ->]); [|apply Forall_cons; [lia|]]; apply D32_t23. }
    pose proof (sw_t23 v [] Hv3) as H. pose proof (sw_phi v [] O v (S O) ltac:(lia) H) as HP1. cbn [rev app] in HP1.
    exists v, (S r). split; [split; auto|]. split; [exact Hv|]. split; [exact Hl|]. split; [lia|]. intros l. follow HR.
    destruct (round v O v (S O) (l <* [1]^^(3 * r)) Hv ltac:(lia) H) as (_ & _ & H1). follow H1.
    replace (l <* [1]^^(3 * r) <* [1;1;1]) with (l <* [1]^^(3 * S r)); [finish|]. change [1;1;1] with ([1]^^3). rewrite side_app, <- lpow_add. do 2 f_equal. lia.
Qed.
Print Assumptions fill.
End Count.
