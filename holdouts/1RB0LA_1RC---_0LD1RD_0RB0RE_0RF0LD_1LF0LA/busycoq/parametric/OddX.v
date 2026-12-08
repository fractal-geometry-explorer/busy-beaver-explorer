(* The odd-gap borrow for a counter whose word may hold extended digits:
   RecTX ws d0 (0 1^6 0000 r) -->* RecTX ws' d0' (1^6 r) with value 4 v - 2 kept as wvx (ws' ++ [d0']). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module OddX.
Import Ours RPX RPXE IncX IncX2.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Notation Zb0 := [1;1;1;0;0;1;1;1;1;1;1;1;1;1;1].
Notation Zb1 := [0;1;1;1;0;0;0;1;1;1;1;1;1;1;1;1;1].
Notation Zb2 := [0;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1].
Notation Zb3 := [0;0;1;1;1;0;0;0;1;1;1;1;1;1;1;1;1;1].
Notation Zc1 := [1;1;1;0;1;1;1;1;1;1;1;1;1;1].
Notation Zc2 := [1;1;1;1;1;1;1;1;1;1;1;1;1].
Notation Zc3 := [1;1;1;0;0;0;1;1;1;1;1;1;1;1;1;1].

Definition bor0 (p : dg) : dx := match p with Dm => PM | D0 => Sd Dm | D1 => P0 | D2 => Sd D1 | D3 => P2 end.
Definition up3 (p : dg) : option dx := match p with Dm => Some (Sd D0) | D1 => Some (Sd D2) | D3 => Some F4 | _ => None end.
Definition pr3 (p : dg) : dx := match p with D0 => P0 | _ => P2 end.

Lemma ex_b0 p l r: l <* dec p {{C}}> [1;1] *> Zb0 *> r -->* l <* [1] <* Rlx (bor0 p) <* Rl D2 <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof. destruct p; [exact (BorXr.bx_Zb0_m l r) | exact (BorXr.bx_Zb0_0 l r) | exact (BorXr.bx_Zb0_1 l r) | exact (BorXr.bx_Zb0_2 l r) | exact (BorXr.bx_Zb0_3 l r)]. Qed.
Lemma ex_c3 p l r: l <* dec p {{C}}> [1;1] *> Zc3 *> r -->* l <* [1] <* Rlx (bor0 p) <* Rl D1 <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof. destruct p; [exact (BorXr.bx_Zc3_m l r) | exact (BorXr.bx_Zc3_0 l r) | exact (BorXr.bx_Zc3_1 l r) | exact (BorXr.bx_Zc3_2 l r) | exact (BorXr.bx_Zc3_3 l r)]. Qed.
Lemma ex_c1 p l r: l <* dec p {{C}}> [1;1] *> Zc1 *> r -->* l <* [1] <* Rl p <* Rl Dm <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof. destruct p; [exact (BorXr.bx_Zc1_m l r) | exact (BorXr.bx_Zc1_0 l r) | exact (BorXr.bx_Zc1_1 l r) | exact (BorXr.bx_Zc1_2 l r) | exact (BorXr.bx_Zc1_3 l r)]. Qed.
Lemma ex_c2 p l r: l <* dec p {{C}}> [1;1] *> Zc2 *> r -->* l <* [1] <* Rl p <* Rl D0 <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof. destruct p; [exact (BorXr.bx_Zc2_m l r) | exact (BorXr.bx_Zc2_0 l r) | exact (BorXr.bx_Zc2_1 l r) | exact (BorXr.bx_Zc2_2 l r) | exact (BorXr.bx_Zc2_3 l r)]. Qed.
Lemma ex_b1 p l r: l <* dec p {{C}}> [1;1] *> Zb1 *> r -->* l <* [1] {{SA}}> [0] *> Erx (Sd p) *> Zc1 *> r.
Proof. destruct p; [exact (BorXr.bx_Zb1_m l r) | exact (BorXr.bx_Zb1_0 l r) | exact (BorXr.bx_Zb1_1 l r) | exact (BorXr.bx_Zb1_2 l r) | exact (BorXr.bx_Zb1_3 l r)]. Qed.
Lemma ex_b2 p l r: l <* dec p {{C}}> [1;1] *> Zb2 *> r -->* l <* [1] {{SA}}> [0] *> Erx (Sd p) *> Zc2 *> r.
Proof. destruct p; [exact (BorXr.bx_Zb2_m l r) | exact (BorXr.bx_Zb2_0 l r) | exact (BorXr.bx_Zb2_1 l r) | exact (BorXr.bx_Zb2_2 l r) | exact (BorXr.bx_Zb2_3 l r)]. Qed.
Lemma ex_b3d p l r: p = D0 \/ p = D2 ->
  l <* dec p {{C}}> [1;1] *> Zb3 *> r -->* l <* [1] <* Rlx (pr3 p) <* Rl D1 <* [1;0] {{C}}> [1;1;1;1;1;1] *> r.
Proof. intros [-> | ->]; [exact (BorXr.bx_Zb3_0 l r) | exact (BorXr.bx_Zb3_2 l r)]. Qed.
Lemma ex_b3p p x l r: up3 p = Some x ->
  l <* dec p {{C}}> [1;1] *> Zb3 *> r -->* l <* [1] {{SA}}> [0] *> Erx x *> Zc3 *> r.
Proof.
  destruct p; cbn; intros H; try discriminate; injection H as <-;
  [exact (BorXr.bx_Zb3_m l r) | exact (BorXr.bx_Zb3_1 l r) | exact (BorXr.bx_Zb3_3 l r)].
Qed.

Lemma passZx l0 tp ws tx rout Z r: topok tp -> RPN tp [] ws tx tp rout ->
  lstackx (rev ws) (base tp l0) {{SA}}> [0;0;0;0] *> Z *> r -->*
  decstackx (rev rout) (l0 <* [1;1;1] <* tx <* TB tp) {{C}}> [1;1] *> Z *> r.
Proof.
  intros Htp HRP. follow erasesx.
  follow (turnB tm A erase1 turn1 turn2 turnL tp l0 (Ercatx (rev ws) *> Z *> r) Htp). rewrite dec_inputx.
  follow (rpassx tp [] ws tx tp rout (l0 <* [1;1;1]) ([1;1] *> Z *> r) (rpn_rpx _ _ _ _ _ _ HRP)). finish.
Qed.

Lemma pass2x W tp rest x tx2 rout2 Z r: topok tp -> RPN tp [] (rev (x :: rest)) tx2 tp rout2 ->
  decstackx (rev rest) (W <* TB tp) <* [1] {{SA}}> [0] *> Erx x *> Z *> r -->*
  decstackx (rev rout2) (W <* [1;1;1] <* tx2 <* TB tp) {{C}}> [1;1] *> Z *> r.
Proof.
  intros Htp HRP2.
  follow (backx tp (rev rest) W x (Z *> r) Htp). rewrite rev_involutive.
  replace (Ercatx rest *> Er'x x *> Z *> r) with (Ercatx (rev (rev (x :: rest))) *> Z *> r)
    by (rewrite rev_involutive; cbn [Ercatx]; rewrite Str_app_assoc; reflexivity).
  rewrite dec_inputx.
  follow (rpassx tp [] (rev (x :: rest)) tx2 tp rout2 (W <* [1;1;1]) ([1;1] *> Z *> r) (rpn_rpx _ _ _ _ _ _ HRP2)).
  finish.
Qed.

Lemma close2 W tp rout y d: tbok tp ->
  decstackx rout (W <* TB tp) <* [1] <* Rlx y <* Rl d <* [1;0] = lstackx (Sd d :: y :: rev rout) (base tp W) <* [1;0].
Proof.
  intros Hb. transitivity (decstackx rout (W <* TB tp) <* [1] <* ([1;0] ++ Rl d ++ Rlx y));
    [rewrite !side_app, <- !app_assoc; reflexivity|].
  rewrite (close_rec W tp rout _ Hb). cbn [lstackx Rlx]. rewrite !side_app, <- !app_assoc. reflexivity.
Qed.

Inductive BorX (tp : top) : list dx -> dg -> list dx -> dg -> list Sym -> Prop :=
  | B0 ws tx p rest : RPN tp [] ws tx tp (Sd p :: rest) -> BorX tp ws D0 (rev rest ++ [bor0 p]) D2 (tx ++ [1;1;1])
  | B1 ws tx p rest tx2 q rest2 : RPN tp [] ws tx tp (Sd p :: rest) ->
      RPN tp [] (rev (Sd p :: rest)) tx2 tp (Sd q :: rest2) ->
      BorX tp ws D1 (rev rest2 ++ [Sd q]) Dm (tx2 ++ [1;1;1] ++ tx ++ [1;1;1])
  | B2 ws tx p rest tx2 q rest2 : RPN tp [] ws tx tp (Sd p :: rest) ->
      RPN tp [] (rev (Sd p :: rest)) tx2 tp (Sd q :: rest2) ->
      BorX tp ws D2 (rev rest2 ++ [Sd q]) D0 (tx2 ++ [1;1;1] ++ tx ++ [1;1;1])
  | B3d ws tx p rest : p = D0 \/ p = D2 -> RPN tp [] ws tx tp (Sd p :: rest) ->
      BorX tp ws D3 (rev rest ++ [pr3 p]) D1 (tx ++ [1;1;1])
  | B3p ws tx p x rest tx2 q rest2 : up3 p = Some x -> RPN tp [] ws tx tp (Sd p :: rest) ->
      RPN tp [] (rev (x :: rest)) tx2 tp (Sd q :: rest2) ->
      BorX tp ws D3 (rev rest2 ++ [bor0 q]) D1 (tx2 ++ [1;1;1] ++ tx ++ [1;1;1]).


Lemma lst_rev W tp rest y d: lstackx (Sd d :: y :: rev (rev rest)) (base tp W) <* [1;0] =
  lstackx (Sd d :: rev (rev rest ++ [y])) (base tp W) <* [1;0].
Proof. rewrite rev_involutive, rev_app_distr, rev_involutive. reflexivity. Qed.

Lemma borx_sound tp ws d0 ws' d0' g l0 r: BorX tp ws d0 ws' d0' g -> topok tp ->
  RecTX l0 tp ws d0 ([0;1;1;1;1;1;1;0;0;0;0] *> r) -->* RecTX (l0 <* g) tp ws' d0' ([1;1;1;1;1;1] *> r).
Proof.
  intros HB Htp. assert (Hb: tbok tp) by (apply topok_tb; exact Htp). unfold RecTX.
  destruct HB as [ws tx p rest HR | ws tx p rest tx2 q rest2 HR HR2 | ws tx p rest tx2 q rest2 HR HR2
                 | ws tx p rest Hp HR | ws tx p x rest tx2 q rest2 Hx HR HR2]; cbn [lstackx Rlx].
  - follow (Borrow.otrig_0 (lstackx (rev ws) (base tp l0)) r).
    follow (passZx l0 tp ws tx (Sd p :: rest) Zb0 r Htp HR).
    cbn [rev]. rewrite decstackx_app. cbn [decx].
    follow (ex_b0 p (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp)) r).
    rewrite (close2 _ tp _ _ _ Hb), lst_rev, <- side_app. finish.
  - follow (Borrow.otrig_1 (lstackx (rev ws) (base tp l0)) r).
    follow (passZx l0 tp ws tx (Sd p :: rest) Zb1 r Htp HR).
    cbn [rev]. rewrite decstackx_app. cbn [decx].
    follow (ex_b1 p (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp)) r).
    follow (pass2x (l0 <* [1;1;1] <* tx) tp rest (Sd p) tx2 (Sd q :: rest2) Zc1 r Htp HR2).
    cbn [rev]. rewrite decstackx_app. cbn [decx].
    follow (ex_c1 q (decstackx (rev rest2) (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2 <* TB tp)) r).
    change (Rl q) with (Rlx (Sd q)). rewrite (close2 _ tp _ _ _ Hb), lst_rev, <- !side_app. finish.
  - follow (Borrow.otrig_2 (lstackx (rev ws) (base tp l0)) r).
    follow (passZx l0 tp ws tx (Sd p :: rest) Zb2 r Htp HR).
    cbn [rev]. rewrite decstackx_app. cbn [decx].
    follow (ex_b2 p (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp)) r).
    follow (pass2x (l0 <* [1;1;1] <* tx) tp rest (Sd p) tx2 (Sd q :: rest2) Zc2 r Htp HR2).
    cbn [rev]. rewrite decstackx_app. cbn [decx].
    follow (ex_c2 q (decstackx (rev rest2) (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2 <* TB tp)) r).
    change (Rl q) with (Rlx (Sd q)). rewrite (close2 _ tp _ _ _ Hb), lst_rev, <- !side_app. finish.
  - follow (Borrow.otrig_3 (lstackx (rev ws) (base tp l0)) r).
    follow (passZx l0 tp ws tx (Sd p :: rest) Zb3 r Htp HR).
    cbn [rev]. rewrite decstackx_app. cbn [decx].
    follow (ex_b3d p (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp)) r Hp).
    rewrite (close2 _ tp _ _ _ Hb), lst_rev, <- side_app. finish.
  - follow (Borrow.otrig_3 (lstackx (rev ws) (base tp l0)) r).
    follow (passZx l0 tp ws tx (Sd p :: rest) Zb3 r Htp HR).
    cbn [rev]. rewrite decstackx_app. cbn [decx].
    follow (ex_b3p p x (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp)) r Hx).
    follow (pass2x (l0 <* [1;1;1] <* tx) tp rest x tx2 (Sd q :: rest2) Zc3 r Htp HR2).
    cbn [rev]. rewrite decstackx_app. cbn [decx].
    follow (ex_c3 q (decstackx (rev rest2) (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2 <* TB tp)) r).
    rewrite (close2 _ tp _ _ _ Hb), lst_rev, <- !side_app. finish.
Qed.
End OddX.
Print Assumptions OddX.borx_sound.
