(* Merge, second half, token form: walkers with a pending carry at the bottom.
   Holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA. A counter on the tape is a token list (lengths of the 1-runs
   after its wall); one sweep round (erase to the top, turn, copy back) is generic in the tokens (round_tok), and the
   bottom steps between rounds are local rules on a few concrete tokens (es'). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenH HoldRules HoldMerge HoldMerge2.
From Coq Require Import Ascii String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Set Warnings "-abstract-large-number".

Module H7846c.
Notation tm := HR.tm.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Ltac hr := first [exact HR.h_decode1 | exact HR.h_erase1 | exact HR.h_low1 | exact HR.h_turn1 | exact HR.h_turn2 | exact HR.h_lowexit1 | exact HR.h_fast | exact HR.h_low3 | exact HR.h_exit3_0 | exact HR.h_exit3_2 | exact HR.h_trig_m | exact HR.h_trig_1 | exact HR.h_exitT | exact HR.h_fire2 | exact HR.h_fire3_m | exact HR.h_fire3_1 | exact HR.h_turnL | exact HR.h_detach | exact HR.h_top3 | exact HR.h_era1 | exact HR.h_exhaust | exact HR.h_mark | exact HR.h_absorb | exact HR.h_opening | exact HR.h_seed | exact HR.h_rs_open | exact HR.h_low9 | exact HR.h_trig_mg | exact HR.h_trig_1g | exact HR.h_e2_0 | exact HR.h_e2_2 | exact HR.h_e3_0].

Definition ttop tp : list nat := match tp with TLone => [3] | TDig d => [ta d; tb d] end.
Lemma base_tok tp L: base tp L = tokside (ttop tp) (L <* [0]).
Proof. destruct tp as [d|]; [destruct d|]; reflexivity. Qed.
Lemma tokside_app a b Z: tokside (a ++ b) Z = tokside b (tokside a Z).
Proof. unfold tokside. apply fold_left_app. Qed.
Lemma lstack_tok' tp V L: lstack (rev V) (base tp L) = tokside (ttop tp ++ toks V) (L <* [0]).
Proof. rewrite lstack_tok, rev_involutive, base_tok, tokside_app. reflexivity. Qed.
Lemma dec_split d y: y <* dec d = y <* [1] <* [0] <* [1]^^(ta d) <* [0] <* [1]^^(tb d - 1).
Proof. destruct d; reflexivity. Qed.

(* copy-end: the counter with its last 1 not yet written, head C on it *)
Definition CE (tau : list nat) (n : nat) (Z : side) := tokside tau Z <* [0] <* [1]^^n.
Lemma ce_eq tp V0 d L: tbok tp ->
  decstack (V0 ++ [d]) (L <* TB tp) = CE (ttop tp ++ toks V0 ++ [ta d]) (tb d - 1) (L <* [0]).
Proof.
  intros Ht. rewrite decstack_app, dec_split, dec_l, (TB_base tp L Ht), lstack_tok'.
  unfold CE. rewrite app_assoc, !tokside_app. reflexivity.
Qed.

Lemma round tp V L r: topok tp -> V <> [] -> count3 V = O ->
  lstack (rev V) (base tp L) {{A}}> [0;0;0;0] *> r -->* decstack V (L <* [1;1;1] <* TB tp) {{C}}> [1;1] *> r.
Proof.
  intros Ht Hn H3. follow H7846b.erasesH. rewrite Ers_cat. repeat rewrite Str_app_assoc.
  change ([0] *> [0;0;0] *> ?X) with ([0;0;0;0] *> X).
  follow (fun R => H7846b.turnBH tp L R Ht).
  follow (H7846b.rcopy_tp tp V (L <* [1;1;1]) r Hn H3). finish.
Qed.

(* reading a token list as a counter *)
Definition dg_of (a b : nat) : dg :=
  match a, b with 2, 3 => Dm | 2, 2 => D0 | 3, 3 => D1 | 3, 2 => D2 | _, _ => D3 end.
Fixpoint pairs (tau : list nat) : list dg := match tau with a :: b :: t => dg_of a b :: pairs t | _ => [] end.
Definition t23 (tau : list nat) := Forall (fun n => n = 2 \/ n = 3) tau.
Lemma pairs_ok n: forall tau, length tau <= n -> t23 tau -> Nat.even (length tau) = true ->
  toks (pairs tau) = tau /\ count3 (pairs tau) = O.
Proof.
  induction n as [|n IH]; intros tau Hl H23 He.
  - destruct tau; [split; reflexivity | cbn in Hl; lia].
  - destruct tau as [|a [|b t]]; [split; reflexivity | discriminate |].
    inversion H23 as [|? ? Ha H23']; subst. inversion H23' as [|? ? Hb Ht]; subst.
    cbn [length] in Hl, He. rewrite Nat.even_succ_succ in He.
    destruct (IH t ltac:(lia) Ht He) as [E1 E2].
    cbn [pairs toks count3].
    destruct Ha as [-> | ->]; destruct Hb as [-> | ->]; cbn; rewrite E1; split; auto.
Qed.
Definition tokok (tau : list nat) := exists t, tau = 3 :: t /\ t23 t /\ 2 <= length t.
Lemma read_tok tau: tokok tau -> exists tp V, topok tp /\ V <> [] /\ count3 V = O /\ ttop tp ++ toks V = tau.
Proof.
  intros [t [-> [H23 Hl]]].
  destruct (Nat.even (length t)) eqn:E.
  - destruct (pairs_ok (length t) t (le_n _) H23 E) as [E1 E2].
    exists TLone, (pairs t). split; [right; right; reflexivity|]. split; [|split; [exact E2 | cbn; rewrite E1; reflexivity]].
    intro H. rewrite H in E1. cbn in E1. subst t. cbn in Hl. lia.
  - destruct t as [|x t]; [cbn in Hl; lia|]. inversion H23 as [|? ? Hx H23']; subst.
    cbn [length] in E, Hl. rewrite Nat.even_succ in E. rewrite <- Nat.negb_even in E.
    apply negb_false_iff in E.
    destruct (pairs_ok (length t) t (le_n _) H23' E) as [E1 E2].
    exists (TDig (dg_of 3 x)), (pairs t).
    split; [destruct Hx as [-> | ->]; unfold topok; auto|].
    split; [intro H; rewrite H in E1; cbn in E1; subst t; cbn in Hl; lia|].
    split; [exact E2|]. destruct Hx as [-> | ->]; cbn; rewrite E1; reflexivity.
Qed.


Lemma round_tok tau0 a b L r: tokok (tau0 ++ [a; b]) ->
  tokside (tau0 ++ [a; b]) (L <* [0]) {{A}}> [0;0;0;0] *> r -->*
  CE (tau0 ++ [a]) (b - 1) (L <* [1;1;1] <* [0]) {{C}}> [1;1] *> r.
Proof.
  intros H. destruct (read_tok _ H) as [tp [V [Ht [Hn [H3 E]]]]].
  destruct (exists_last Hn) as [V0 [d ->]].
  rewrite toks_app in E. cbn [toks] in E.
  replace (ttop tp ++ toks V0 ++ [ta d; tb d]) with ((ttop tp ++ toks V0 ++ [ta d]) ++ [tb d]) in E
    by (rewrite <- !app_assoc; reflexivity).
  replace (tau0 ++ [a; b]) with ((tau0 ++ [a]) ++ [b]) in E by (rewrite <- app_assoc; reflexivity).
  apply app_inj_tail in E as [E Eb]. subst b.
  replace (tau0 ++ [a; tb d]) with ((tau0 ++ [a]) ++ [tb d]) by (rewrite <- app_assoc; reflexivity). rewrite <- E.
  replace ((ttop tp ++ toks V0 ++ [ta d]) ++ [tb d]) with (ttop tp ++ toks (V0 ++ [d]))
    by (rewrite toks_app; cbn [toks]; rewrite <- !app_assoc; reflexivity).
  rewrite <- lstack_tok'. follow (round tp (V0 ++ [d]) L r Ht Hn H3).
  rewrite (ce_eq tp V0 d (L <* [1;1;1]) (topok_tb _ Ht)). finish.
Qed.

Lemma ce_app t0 t k Z: CE (t0 ++ t) k Z = CE t k (tokside t0 Z).
Proof. unfold CE. rewrite tokside_app. reflexivity. Qed.
Lemma round_tok1 tau a L r: tokok (tau ++ [a]) -> tau <> [] ->
  tokside (tau ++ [a]) (L <* [0]) {{A}}> [0;0;0;0] *> r -->* CE tau (a - 1) (L <* [1;1;1] <* [0]) {{C}}> [1;1] *> r.
Proof.
  intros H Hn. destruct (exists_last Hn) as [t [x ->]].
  rewrite <- app_assoc in *. cbn [app] in *. apply (round_tok t x a L r H).
Qed.
Lemma tokok_of tau1 tl: t23 tau1 -> 1 <= length tau1 -> t23 tl -> tl <> [] -> tokok ((3 :: tau1) ++ tl).
Proof.
  intros H1 Hl H2 Hn. exists (tau1 ++ tl). split; [reflexivity|]. split; [apply Forall_app; auto|].
  rewrite app_length. destruct tl; [congruence|]. cbn. lia.
Qed.
Ltac t23t := unfold t23; repeat (apply Forall_cons; [lia|]); apply Forall_nil.

(* local bottom rules of the pending-carry restart, generated by gen3coq.py *)
Lemma pc3_m_0: forall X r, CE [2] 2 X {{C}}> [1;1] *> [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;3] X {{A}}> [0;0;0;0] *> [1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_m_1: forall X r, CE [2] 2 X {{C}}> [1;1] *> [1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;3;3] X {{A}}> [0;0;0;0] *> [1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_m_2: forall X r, CE [2;3] 2 X {{C}}> [1;1] *> [1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;3] X {{A}}> [0;0;0;0] *> [0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_m_3: forall X r, CE [2] 2 X {{C}}> [1;1] *> [0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r -->*
  tokside [2] X {{A}}> [0;0;0;0] *> [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_m_4: forall X r, CE [] 1 X {{C}}> [1;1] *> [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r -->*
  tokside [2;2;2;2;2;2] X <* [1;0] {{C}}> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_0_0: forall X r, CE [2] 1 X {{C}}> [1;1] *> [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;2] X {{A}}> [0;0;0;0] *> [1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_0_1: forall X r, CE [2] 1 X {{C}}> [1;1] *> [1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;2;3] X {{A}}> [0;0;0;0] *> [1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_0_2: forall X r, CE [2;2] 2 X {{C}}> [1;1] *> [1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;2] X {{A}}> [0;0;0;0] *> [0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_0_3: forall X r, CE [2] 1 X {{C}}> [1;1] *> [0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r -->*
  tokside [3;3;2;2;2;2] X <* [1;0] {{C}}> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_1_0: forall X r, CE [3] 2 X {{C}}> [1;1] *> [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [3;3] X {{A}}> [0;0;0;0] *> [1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_1_1: forall X r, CE [3] 2 X {{C}}> [1;1] *> [1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [3;3;3] X {{A}}> [0;0;0;0] *> [1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_1_2: forall X r, CE [3;3] 2 X {{C}}> [1;1] *> [1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [3;3] X {{A}}> [0;0;0;0] *> [0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_1_3: forall X r, CE [3] 2 X {{C}}> [1;1] *> [0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r -->*
  tokside [3] X {{A}}> [0;0;0;0] *> [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_1_4: forall X r, CE [] 2 X {{C}}> [1;1] *> [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r -->*
  tokside [3;2;2;2;2;2] X <* [1;0] {{C}}> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_2_0: forall X r, CE [3] 1 X {{C}}> [1;1] *> [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [3;2] X {{A}}> [0;0;0;0] *> [1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_2_1: forall X r, CE [3] 1 X {{C}}> [1;1] *> [1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [3;2;3] X {{A}}> [0;0;0;0] *> [1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_2_2: forall X r, CE [3;2] 2 X {{C}}> [1;1] *> [1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [3;2] X {{A}}> [0;0;0;0] *> [0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma pc3_2_3: forall X r, CE [3] 1 X {{C}}> [1;1] *> [0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r -->*
  tokside [4;3;2;2;2;2] X <* [1;0] {{C}}> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.

(* the frozen walker with a pending carry (lone, d0 = D3, last digit e with a 3-token at its end) *)
Lemma e34: forall l r, l <* [1;1;1;0] <* [1;1;1;1;0] {{A}}> [0;0;0;0] *> r -->*
  l {{A}}> [0;0;0;0;0;1;1;1;0;0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma pc_entry ws f e l0 R: tb e = 3 ->
  lstack (D3 :: rev (ws ++ [f; e])) (base TLone l0) <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R -->*
  tokside ((3 :: toks ws ++ [ta f]) ++ [tb f; ta e]) (l0 <* [0]) {{A}}> [0;0;0;0] *>
    [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> R.
Proof.
  intros He.
  replace (D3 :: rev (ws ++ [f; e])) with (rev ((ws ++ [f; e]) ++ [D3])) by (rewrite rev_app_distr; reflexivity).
  rewrite lstack_tok', !toks_app. cbn [toks ttop]. rewrite He. cbn [ta tb].
  replace ([3] ++ (toks ws ++ [ta f; tb f; ta e; 3]) ++ [4; 3]) with (((3 :: toks ws ++ [ta f]) ++ [tb f; ta e]) ++ [3; 4; 3])
    by (cbn; rewrite <- !app_assoc; reflexivity).
  rewrite tokside_app. set (Y := tokside ((3 :: toks ws ++ [ta f]) ++ [tb f; ta e]) (l0 <* [0])).
  change (tokside [3; 4; 3] Y <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R)
    with (Y <* [1;1;1;0] <* [1;1;1;1;0] <* [1;1;1;0] <* [0;0] <* [1;1;1] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> R).
  follow H7846b.rs3.
  change ([0;0;0;0;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> R) with ([0;0;0;0] *> [0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> R).
  follow e34. finish.
Qed.

Theorem pc3_chain_m tau1 L r: t23 tau1 -> 1 <= length tau1 ->
  tokside ((3 :: tau1) ++ [2;3]) (L <* [0]) {{A}}> [0;0;0;0] *> [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside ((3 :: tau1) ++ [2;2;2;2;2;2]) (L <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [0]) <* [1;0] {{C}}> r.
Proof.
  intros H23 Hl.
  replace ((3 :: tau1) ++ [2;3]) with (((3 :: tau1) ++ [2]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2]) 3 (L) ([0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_m_0. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2;3]) with (((3 :: tau1) ++ [2]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2]) 3 (L <* [1;1;1]) ([1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_m_1. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2;3;3]) with (((3 :: tau1) ++ [2;3]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2;3]) 3 (L <* [1;1;1] <* [1;1;1]) ([1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;3;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_m_2. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2;3]) with (((3 :: tau1) ++ [2]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2]) 3 (L <* [1;1;1] <* [1;1;1] <* [1;1;1]) ([0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_m_3. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2]) with (((3 :: tau1) ++ []) ++ [2]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ []) 2 (L <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1]) ([1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_m_4. rewrite <- tokside_app.
  finish.
Qed.
Theorem pc3_chain_0 tau1 L r: t23 tau1 -> 1 <= length tau1 ->
  tokside ((3 :: tau1) ++ [2;2]) (L <* [0]) {{A}}> [0;0;0;0] *> [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside ((3 :: tau1) ++ [3;3;2;2;2;2]) (L <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [0]) <* [1;0] {{C}}> r.
Proof.
  intros H23 Hl.
  replace ((3 :: tau1) ++ [2;2]) with (((3 :: tau1) ++ [2]) ++ [2]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2]) 2 (L) ([0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;2] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_0_0. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2;2]) with (((3 :: tau1) ++ [2]) ++ [2]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2]) 2 (L <* [1;1;1]) ([1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;2] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_0_1. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2;2;3]) with (((3 :: tau1) ++ [2;2]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2;2]) 3 (L <* [1;1;1] <* [1;1;1]) ([1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;2;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_0_2. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2;2]) with (((3 :: tau1) ++ [2]) ++ [2]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2]) 2 (L <* [1;1;1] <* [1;1;1] <* [1;1;1]) ([0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;2] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_0_3. rewrite <- tokside_app.
  finish.
Qed.
Theorem pc3_chain_1 tau1 L r: t23 tau1 -> 1 <= length tau1 ->
  tokside ((3 :: tau1) ++ [3;3]) (L <* [0]) {{A}}> [0;0;0;0] *> [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside ((3 :: tau1) ++ [3;2;2;2;2;2]) (L <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [0]) <* [1;0] {{C}}> r.
Proof.
  intros H23 Hl.
  replace ((3 :: tau1) ++ [3;3]) with (((3 :: tau1) ++ [3]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [3]) 3 (L) ([0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_1_0. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [3;3]) with (((3 :: tau1) ++ [3]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [3]) 3 (L <* [1;1;1]) ([1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_1_1. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [3;3;3]) with (((3 :: tau1) ++ [3;3]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [3;3]) 3 (L <* [1;1;1] <* [1;1;1]) ([1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3;3;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_1_2. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [3;3]) with (((3 :: tau1) ++ [3]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [3]) 3 (L <* [1;1;1] <* [1;1;1] <* [1;1;1]) ([0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_1_3. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [3]) with (((3 :: tau1) ++ []) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ []) 3 (L <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1]) ([1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_1_4. rewrite <- tokside_app.
  finish.
Qed.
Theorem pc3_chain_2 tau1 L r: t23 tau1 -> 1 <= length tau1 ->
  tokside ((3 :: tau1) ++ [3;2]) (L <* [0]) {{A}}> [0;0;0;0] *> [0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside ((3 :: tau1) ++ [4;3;2;2;2;2]) (L <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [0]) <* [1;0] {{C}}> r.
Proof.
  intros H23 Hl.
  replace ((3 :: tau1) ++ [3;2]) with (((3 :: tau1) ++ [3]) ++ [2]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [3]) 2 (L) ([0;1;1;1;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3;2] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_2_0. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [3;2]) with (((3 :: tau1) ++ [3]) ++ [2]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [3]) 2 (L <* [1;1;1]) ([1;1;1;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3;2] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_2_1. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [3;2;3]) with (((3 :: tau1) ++ [3;2]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [3;2]) 3 (L <* [1;1;1] <* [1;1;1]) ([1;1;1;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3;2;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_2_2. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [3;2]) with (((3 :: tau1) ++ [3]) ++ [2]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [3]) 2 (L <* [1;1;1] <* [1;1;1] <* [1;1;1]) ([0;0;1;1;1;1;1;1;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [3;2] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub]. follow pc3_2_3. rewrite <- tokside_app.
  finish.
Qed.

(* The whole pending-carry case: a frozen lone walker whose last digit e ends in a 3-token reaches the token-form
   restart. The tail tl and the number k of 111-blocks depend only on (tb f, ta e). *)
Theorem pc_walker ws f e l0 R: tb e = 3 -> e <> D3 -> t23 (toks ws ++ [ta f]) ->
  exists k tl,
  lstack (D3 :: rev (ws ++ [f; e])) (base TLone l0) <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R -->*
  tokside ((3 :: toks ws ++ [ta f]) ++ tl) (l0 <* [1;1;1]^^k <* [0]) <* [1;0] {{C}}> R.
Proof.
  intros He Hne H23.
  assert (Hl: 1 <= length (toks ws ++ [ta f])) by (rewrite app_length; cbn; lia).
  pose proof (pc_entry ws f e l0 R He) as HE.
  destruct e; try discriminate He; try (exfalso; apply Hne; reflexivity).
  all: destruct f.
  all: cbn [ta tb] in *.
  all: first
   [ exists 5, [2;2;2;2;2;2]; eapply evstep_trans; [exact HE|]; follow (pc3_chain_m _ l0 R H23 Hl); finish
   | exists 4, [3;3;2;2;2;2]; eapply evstep_trans; [exact HE|]; follow (pc3_chain_0 _ l0 R H23 Hl); finish
   | exists 5, [3;2;2;2;2;2]; eapply evstep_trans; [exact HE|]; follow (pc3_chain_1 _ l0 R H23 Hl); finish
   | exists 4, [4;3;2;2;2;2]; eapply evstep_trans; [exact HE|]; follow (pc3_chain_2 _ l0 R H23 Hl); finish ].
Qed.

End H7846c.
Print Assumptions H7846c.pc3_chain_m. Print Assumptions H7846c.pc3_chain_2. Print Assumptions H7846c.pc_walker.
