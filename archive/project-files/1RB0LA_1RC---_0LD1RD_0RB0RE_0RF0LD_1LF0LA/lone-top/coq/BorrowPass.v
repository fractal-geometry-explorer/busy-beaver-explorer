From BusyCoq Require Import Individual62 ES_v3 TCTheory TC_Ours TC_Borrow.
From Coq Require Import String List Lia.
Import ListNotations.
Open Scope string_scope.
Notation tm := Ours.tm.
Notation SA := A.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Global Hint Resolve Ours.decode1 Ours.erase1 Ours.turn1 Ours.turn2 Ours.fire2 Ours.fire3_m Ours.fire3_1 Ours.turnL Ours.detach : core.

(* a pass with arbitrary right junk Z, starting after the low digit has been consumed *)
Lemma passZ l0 tp t ts tx tp' rout Z r: topok tp -> RP tp [] (t :: ts) tx tp' rout ->
  lstack (rev (t :: ts)) (base tp l0) {{SA}}> [0;0;0;0] *> Z *> r -->*
  decstack (rev rout) (l0 <* [1;1;1] <* tx <* TB tp') {{C}}> [1;1] *> Z *> r.
Proof.
  intros Htp HRP.
  follow erases. rewrite Ers_cat. repeat rewrite Str_app_assoc. change ([0] *> [0;0;0] *> ?X) with ([0;0;0;0] *> X).
  follow (fun R => turnB tm SA Ours.erase1 Ours.turn1 Ours.turn2 Ours.turnL tp l0 R Htp). rewrite dec_input, Bt_Bs.
  follow (rpass tm SA Ours.decode1 Ours.erase1 Ours.turn1 Ours.turn2 Ours.fire2 Ours.fire3_m Ours.fire3_1 Ours.turnL Ours.detach tp [] (t :: ts) tx tp' rout (l0 <* [1;1;1]) ([1;1] *> Z *> r) HRP). finish.
Qed.
Definition Zb0 : list Sym := [1;1;1;0;0;1;1;1;1;1;1;1;1;1;1].
Definition Zb1 : list Sym := [0;1;1;1;0;0;0;1;1;1;1;1;1;1;1;1;1].
Definition Zb2 : list Sym := [0;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1].
Definition Zb3 : list Sym := [0;0;1;1;1;0;0;0;1;1;1;1;1;1;1;1;1;1].
Definition Zc1 : list Sym := [1;1;1;0;1;1;1;1;1;1;1;1;1;1].
Definition Zc2 : list Sym := [1;1;1;1;1;1;1;1;1;1;1;1;1].
Definition Zc3 : list Sym := [1;1;1;0;0;0;1;1;1;1;1;1;1;1;1;1].
Lemma X_Zb0_done e x l r: (e = D0 /\ x = Dm) \/ (e = D2 /\ x = D1) ->
  l <* dec e {{C}}> [1;1] *> Zb0 *> r -->* l <* [1] <* Rl x <* Rl D2 <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof.
  intros H; repeat match goal with H: _ \/ _ |- _ => destruct H | H: _ /\ _ |- _ => destruct H end; subst; unfold Zb0;
  first [exact (Borrow.ex_Zb0_0 l r) | exact (Borrow.ex_Zb0_2 l r)].
Qed.
Lemma X_Zb1_pass e x l r: (e = Dm /\ x = Dm) \/ (e = D0 /\ x = D0) \/ (e = D1 /\ x = D1) \/ (e = D2 /\ x = D2) ->
  l <* dec e {{C}}> [1;1] *> Zb1 *> r -->* l <* [1] {{SA}}> [0] *> Er x *> Zc1 *> r.
Proof.
  intros H; repeat match goal with H: _ \/ _ |- _ => destruct H | H: _ /\ _ |- _ => destruct H end; subst; unfold Zb1;
  first [exact (Borrow.ex_Zb1_m l r) | exact (Borrow.ex_Zb1_0 l r) | exact (Borrow.ex_Zb1_1 l r) | exact (Borrow.ex_Zb1_2 l r)].
Qed.
Lemma X_Zb2_pass e x l r: (e = Dm /\ x = Dm) \/ (e = D0 /\ x = D0) \/ (e = D1 /\ x = D1) \/ (e = D2 /\ x = D2) ->
  l <* dec e {{C}}> [1;1] *> Zb2 *> r -->* l <* [1] {{SA}}> [0] *> Er x *> Zc2 *> r.
Proof.
  intros H; repeat match goal with H: _ \/ _ |- _ => destruct H | H: _ /\ _ |- _ => destruct H end; subst; unfold Zb2;
  first [exact (Borrow.ex_Zb2_m l r) | exact (Borrow.ex_Zb2_0 l r) | exact (Borrow.ex_Zb2_1 l r) | exact (Borrow.ex_Zb2_2 l r)].
Qed.
Lemma X_Zb3_pass e x l r: (e = Dm /\ x = D0) \/ (e = D1 /\ x = D2) ->
  l <* dec e {{C}}> [1;1] *> Zb3 *> r -->* l <* [1] {{SA}}> [0] *> Er x *> Zc3 *> r.
Proof.
  intros H; repeat match goal with H: _ \/ _ |- _ => destruct H | H: _ /\ _ |- _ => destruct H end; subst; unfold Zb3;
  first [exact (Borrow.ex_Zb3_m l r) | exact (Borrow.ex_Zb3_1 l r)].
Qed.
Lemma X_Zc1_done e x l r: (e = Dm /\ x = Dm) \/ (e = D0 /\ x = D0) \/ (e = D1 /\ x = D1) \/ (e = D2 /\ x = D2) ->
  l <* dec e {{C}}> [1;1] *> Zc1 *> r -->* l <* [1] <* Rl x <* Rl Dm <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof.
  intros H; repeat match goal with H: _ \/ _ |- _ => destruct H | H: _ /\ _ |- _ => destruct H end; subst; unfold Zc1;
  first [exact (Borrow.ex_Zc1_m l r) | exact (Borrow.ex_Zc1_0 l r) | exact (Borrow.ex_Zc1_1 l r) | exact (Borrow.ex_Zc1_2 l r)].
Qed.
Lemma X_Zc2_done e x l r: (e = Dm /\ x = Dm) \/ (e = D0 /\ x = D0) \/ (e = D1 /\ x = D1) \/ (e = D2 /\ x = D2) ->
  l <* dec e {{C}}> [1;1] *> Zc2 *> r -->* l <* [1] <* Rl x <* Rl D0 <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof.
  intros H; repeat match goal with H: _ \/ _ |- _ => destruct H | H: _ /\ _ |- _ => destruct H end; subst; unfold Zc2;
  first [exact (Borrow.ex_Zc2_m l r) | exact (Borrow.ex_Zc2_0 l r) | exact (Borrow.ex_Zc2_1 l r) | exact (Borrow.ex_Zc2_2 l r)].
Qed.
Lemma X_Zc3_done e x l r: (e = D0 /\ x = Dm) \/ (e = D2 /\ x = D1) ->
  l <* dec e {{C}}> [1;1] *> Zc3 *> r -->* l <* [1] <* Rl x <* Rl D1 <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof.
  intros H; repeat match goal with H: _ \/ _ |- _ => destruct H | H: _ /\ _ |- _ => destruct H end; subst; unfold Zc3;
  first [exact (Borrow.ex_Zc3_0 l r) | exact (Borrow.ex_Zc3_2 l r)].
Qed.

Definition b3x d := match d with Dm => D0 | D1 => D2 | d => d end.


(* d0 = 0: one pass; low digit of ws loses 1, d0 becomes 2 *)
Lemma borrow0 l0 tp t ts tx tp' e rout r: topok tp -> RP tp [] (t :: ts) tx tp' (e :: rout) -> tbok tp' ->
  e = D0 \/ e = D2 ->
  RecT l0 tp (t :: ts) D0 ([0;1;1;1;1;1;1;0;0;0;0] *> r) -->*
  RecT (l0 <* [1;1;1] <* tx) tp' (rev rout ++ [pz e]) D2 ([1;1;1;1;1;1] *> r).
Proof.
  intros Htp HRP Htp' He. unfold RecT. cbn [lstack].
  follow (Borrow.otrig_0 (lstack (rev (t :: ts)) (base tp l0)) r).
  follow (passZ l0 tp t ts tx tp' (e :: rout) Zb0 r Htp HRP).
  cbn [rev]. rewrite decstack_app. cbn [decstack].
  follow (X_Zb0_done e (pz e) (decstack (rev rout) (l0 <* [1;1;1] <* tx <* TB tp')) r
            ltac:(destruct He as [-> | ->]; [left|right]; split; reflexivity)).
  rewrite dec_l, (TB_base tp' _ Htp'), rev_app_distr, rev_involutive. cbn [rev app lstack]. finish.
Qed.

(* d0 = 1 or 2: two passes; d0 drops by 2, ws only normalised twice *)
Lemma borrow12 l0 tp t ts tx tp1 e rout tx2 tp' e2 rout2 d0 r: topok tp -> d0 = D1 \/ d0 = D2 ->
  RP tp [] (t :: ts) tx tp1 (e :: rout) -> topok tp1 -> e <> D3 ->
  RP tp1 [] (rev (e :: rout)) tx2 tp' (e2 :: rout2) -> tbok tp' -> e2 <> D3 ->
  RecT l0 tp (t :: ts) d0 ([0;1;1;1;1;1;1;0;0;0;0] *> r) -->*
  RecT (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2) tp' (rev rout2 ++ [e2]) (match d0 with D1 => Dm | _ => D0 end) ([1;1;1;1;1;1] *> r).
Proof.
  intros Htp Hd0 HRP Htp1 He HRP2 Htp' He2. unfold RecT. cbn [lstack].
  assert (E: forall Z, (d0 = D1 /\ Z = Zb1) \/ (d0 = D2 /\ Z = Zb2) ->
     lstack (rev (t :: ts)) (base tp l0) <* Rl d0 <* [1;0] {{C}}> [0;1;1;1;1;1;1;0;0;0;0] *> r -->*
     lstack (rev (t :: ts)) (base tp l0) {{SA}}> [0;0;0;0] *> Z *> r).
  { intros Z [[-> ->] | [-> ->]]; [exact (Borrow.otrig_1 _ r) | exact (Borrow.otrig_2 _ r)]. }
  destruct Hd0 as [-> | ->].
  - follow (E Zb1 (or_introl (conj eq_refl eq_refl))).
    follow (passZ l0 tp t ts tx tp1 (e :: rout) Zb1 r Htp HRP).
    cbn [rev]. rewrite decstack_app. cbn [decstack].
    follow (X_Zb1_pass e e (decstack (rev rout) (l0 <* [1;1;1] <* tx <* TB tp1)) r
              ltac:(destruct e; try congruence; auto 10)).
    follow (back tm SA Ours.erase1 Ours.turn1 Ours.turn2 Ours.turnL tp1 (rev rout) (l0 <* [1;1;1] <* tx) e (Zc1 *> r) Htp1).
    rewrite rev_involutive.
    replace (Ercat rout *> Er' e *> Zc1 *> r) with (Ercat (rev (rev (e :: rout))) *> Zc1 *> r)
      by (rewrite rev_involutive; cbn [Ercat]; rewrite Str_app_assoc; reflexivity).
    rewrite (dec_inputB _ _ (rev_cons_nn e rout)).
    follow (rpass tm SA Ours.decode1 Ours.erase1 Ours.turn1 Ours.turn2 Ours.fire2 Ours.fire3_m Ours.fire3_1 Ours.turnL Ours.detach
              tp1 [] (rev (e :: rout)) tx2 tp' (e2 :: rout2) (l0 <* [1;1;1] <* tx <* [1;1;1]) ([1;1] *> Zc1 *> r) HRP2).
    cbn [rev]. rewrite decstack_app. cbn [decstack].
    follow (X_Zc1_done e2 e2 (decstack (rev rout2) (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2 <* TB tp')) r
              ltac:(destruct e2; try congruence; auto 10)).
    rewrite dec_l, (TB_base tp' _ Htp'), rev_app_distr, rev_involutive. cbn [rev app lstack]. finish.
  - follow (E Zb2 (or_intror (conj eq_refl eq_refl))).
    follow (passZ l0 tp t ts tx tp1 (e :: rout) Zb2 r Htp HRP).
    cbn [rev]. rewrite decstack_app. cbn [decstack].
    follow (X_Zb2_pass e e (decstack (rev rout) (l0 <* [1;1;1] <* tx <* TB tp1)) r
              ltac:(destruct e; try congruence; auto 10)).
    follow (back tm SA Ours.erase1 Ours.turn1 Ours.turn2 Ours.turnL tp1 (rev rout) (l0 <* [1;1;1] <* tx) e (Zc2 *> r) Htp1).
    rewrite rev_involutive.
    replace (Ercat rout *> Er' e *> Zc2 *> r) with (Ercat (rev (rev (e :: rout))) *> Zc2 *> r)
      by (rewrite rev_involutive; cbn [Ercat]; rewrite Str_app_assoc; reflexivity).
    rewrite (dec_inputB _ _ (rev_cons_nn e rout)).
    follow (rpass tm SA Ours.decode1 Ours.erase1 Ours.turn1 Ours.turn2 Ours.fire2 Ours.fire3_m Ours.fire3_1 Ours.turnL Ours.detach
              tp1 [] (rev (e :: rout)) tx2 tp' (e2 :: rout2) (l0 <* [1;1;1] <* tx <* [1;1;1]) ([1;1] *> Zc2 *> r) HRP2).
    cbn [rev]. rewrite decstack_app. cbn [decstack].
    follow (X_Zc2_done e2 e2 (decstack (rev rout2) (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2 <* TB tp')) r
              ltac:(destruct e2; try congruence; auto 10)).
    rewrite dec_l, (TB_base tp' _ Htp'), rev_app_distr, rev_involutive. cbn [rev app lstack]. finish.
Qed.
