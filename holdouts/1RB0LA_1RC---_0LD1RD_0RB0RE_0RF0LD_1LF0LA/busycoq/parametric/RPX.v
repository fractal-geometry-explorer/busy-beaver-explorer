(* busycoq's rightward pass RP extended to the digits 0' 2' (-2)' 4 of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr.
From Coq Require Import List Lia ZArith.
Open Scope list_scope.
Import ListNotations.
Module RPX.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Inductive dx := Sd (d : dg) | P0 | P2 | PM | F4.
Definition btx x : list Sym := match x with Sd d => bt d | P0 => [1;1;0;1;1;1;0;0] | P2 => [1;1;0;0;1;1;1;0;0]
  | PM => [1;1;1;1;1;0;0] | F4 => [1;1;0;0;1;1;1] end.
Definition decx x : list Sym := match x with Sd d => dec d | P0 => [1;1;1;0;1;1;1;0;1] | P2 => [1;1;1;0;1;1;1;1;0;1]
  | PM => [1;1;1;0;1;1;0;1] | F4 => [1;0;1;1;1;1;0;1] end.
Definition Rlx x : list Sym := match x with Sd d => Rl d | P0 => [1;1;1;1;0;1;1;1;0] | P2 => [1;1;1;1;0;1;1;1;1;0]
  | PM => [1;1;1;1;0;1;1;0] | F4 => [1;1;0;1;1;1;1;0] end.
Definition Erx x : list Sym := match x with Sd d => Er d | P0 => [0;0;0;0;1;1;1;0;0;1;1;1] | P2 => [0;0;0;0;0;1;1;1;0;0;1;1;1]
  | PM => [0;0;0;1;1;1;0;0;1;1;1] | F4 => [0;0;0;0;0;1;1;1;1;1;1] end.
Definition Er'x x : list Sym := match x with Sd d => Er' d | P0 => [0;1;1;1;0;0;1;1;1] | P2 => [0;0;1;1;1;0;0;1;1;1]
  | PM => [1;1;1;0;0;1;1;1] | F4 => [0;0;1;1;1;1;1;1] end.

Fixpoint decstackx ds l := match ds with [] => l | d :: ds => decstackx ds (l <* decx d) end.
Fixpoint lstackx ds l := match ds with [] => l | d :: ds => lstackx ds l <* Rlx d end.
Fixpoint Ercatx ds : list Sym := match ds with [] => [] | d :: ds => Ercatx ds ++ Er'x d end.
Fixpoint Btx ds : list Sym := match ds with [] => [] | d :: ds => btx d ++ [1] ++ Btx ds end.

Lemma erase1x d l r: l <* Rlx d {{SA}}> [0;0;0;0] *> r -->* l {{SA}}> [0] *> Erx d *> r.
Proof. destruct d; [apply erase1 | apply RPXr.er_P0 | apply RPXr.er_P2 | apply RPXr.er_PM | apply RPXr.er_F4]. Qed.
Lemma Er_splitx d r: [0] *> Erx d *> r = [0;0;0;0] *> Er'x d *> r.
Proof. destruct d; try reflexivity. apply Er_split. Qed.
Lemma erasesx ds l r: lstackx ds l {{SA}}> [0;0;0;0] *> r -->* l {{SA}}> [0;0;0;0] *> Ercatx ds *> r.
Proof.
  revert l r; induction ds as [|d ds IH]; intros; cbn [lstackx Ercatx].
  - finish.
  - follow erase1x. rewrite Er_splitx. follow IH. rewrite Str_app_assoc. finish.
Qed.
Lemma decstackx_app ds d l: decstackx (ds ++ [d]) l = decstackx ds l <* decx d.
Proof. revert l; induction ds as [|d' ds IH]; intros; cbn [app decstackx]; [reflexivity | apply IH]. Qed.
Lemma decx_Rlx d y: y <* decx d <* [1] = y <* [1] <* Rlx d.
Proof. destruct d; try reflexivity. apply dec_Rl. Qed.
Lemma dec_lx ds y: decstackx ds y <* [1] = lstackx (rev ds) (y <* [1]).
Proof.
  revert y; induction ds as [|d ds IH]; intros; cbn [decstackx rev]; [reflexivity|].
  rewrite IH. clear IH. revert y. induction (rev ds) as [|x xs IH]; intros; cbn [app lstackx];
    [apply decx_Rlx | rewrite IH; reflexivity].
Qed.
Lemma Ercatx_rev ds: Ercatx (rev ds) = flat_map Er'x ds.
Proof.
  induction ds as [|d ds IH]; [reflexivity|]. cbn [rev flat_map].
  assert (A: forall xs y, Ercatx (xs ++ [y]) = Er'x y ++ Ercatx xs) by
    (induction xs as [|x xs IHx]; intros; cbn [app Ercatx]; [symmetry; apply app_nil_r | rewrite IHx, app_assoc; reflexivity]).
  rewrite A, IH. reflexivity.
Qed.
Lemma bt_Er'x t r: [1;1] *> Er'x t *> r = btx t *> [1] *> [1;1] *> r.
Proof. destruct t; try reflexivity. apply bt_Er'. Qed.
Lemma dec_inputx ds r: [1;1] *> Ercatx (rev ds) *> r = Btx ds *> [1;1] *> r.
Proof.
  rewrite Ercatx_rev. revert r; induction ds as [|d ds IH]; intros; [reflexivity|].
  cbn [flat_map Btx]. rewrite !Str_app_assoc, bt_Er'x, IH. reflexivity.
Qed.

Lemma backx tp ds W e R: topok tp ->
  decstackx ds (W <* TB tp) <* [1] {{SA}}> [0] *> Erx e *> R -->*
  W <* [1;1;1] <* TB tp {{C}}> [1;1] *> Ercatx (rev ds) *> Er'x e *> R.
Proof.
  intros Htp. rewrite dec_lx, (TB_base tp W (topok_tb tp Htp)), Er_splitx.
  follow erasesx.
  follow (turnB tm A erase1 turn1 turn2 turnL tp W (Ercatx (rev ds) *> Er'x e *> R) Htp). finish.
Qed.

Definition thru (p c : dx) : option (dx * dx) :=
  match p, c with
  | Sd D0, Sd D3 => Some (Sd D1, Sd Dm) | Sd D2, Sd D3 => Some (Sd D3, Sd Dm)
  | Sd D0, F4 => Some (Sd D1, Sd D0) | Sd D2, F4 => Some (Sd D3, Sd D0)
  | Sd D0, P2 => Some (P0, Sd D2) | Sd D2, P2 => Some (P2, Sd D2)
  | Sd Dm, PM => Some (PM, Sd D2) | Sd D0, PM => Some (Sd Dm, Sd D2) | Sd D1, PM => Some (P0, Sd D2)
  | Sd D2, PM => Some (Sd D1, Sd D2) | Sd D3, PM => Some (P2, Sd D2)
  | _, _ => None end.
Definition rst (p c : dx) : option (dx * dx) :=
  match p, c with
  | Sd Dm, Sd D3 => Some (Sd D0, Sd Dm) | Sd D1, Sd D3 => Some (Sd D2, Sd Dm)
  | PM, Sd D3 => Some (Sd Dm, Sd Dm) | P0, Sd D3 => Some (Sd D1, Sd Dm) | P2, Sd D3 => Some (Sd D3, Sd Dm)
  | Sd Dm, P2 => Some (Sd D0, PM) | Sd D1, P2 => Some (Sd D2, PM) | Sd D3, P2 => Some (F4, PM)
  | Sd Dm, F4 => Some (Sd D0, Sd D0) | Sd D1, F4 => Some (Sd D2, Sd D0) | Sd D3, F4 => Some (F4, Sd D0)
  | Sd d, P0 => Some (Sd d, Sd D0)
  | _, _ => None end.
Definition restx n : list Sym := match n with Sd Dm => [1;1;1;0;1] | Sd D0 => [1;1;1;1] | PM => [1;1;1;0;0;1] | _ => [] end.

Lemma thru_ok p c p' c' l r: thru p c = Some (p', c') ->
  l <* decx p {{C}}> btx c *> [1] *> r -->* l <* decx p' <* decx c' {{C}}> r.
Proof.
  intros H.
  destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-;
  first [ apply RPXr.th_0_3 | apply RPXr.th_2_3 | apply RPXr.th_0_F4 | apply RPXr.th_2_F4 | apply RPXr.th_0_P2
        | apply RPXr.th_2_P2 | apply RPXr.th_m_PM | apply RPXr.th_0_PM | apply RPXr.th_1_PM | apply RPXr.th_2_PM
        | apply RPXr.th_3_PM ].
Qed.
Lemma rst_ok p c e n l r: rst p c = Some (e, n) ->
  l <* decx p {{C}}> btx c *> [1] *> r -->* l <* [1] {{SA}}> [0] *> Erx e *> restx n *> r.
Proof.
  intros H.
  destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-;
  first [ apply RPXr.rs_m_3 | apply RPXr.rs_1_3 | apply RPXr.rs_PM_3 | apply RPXr.rs_P0_3 | apply RPXr.rs_P2_3
        | apply RPXr.rs_m_P2 | apply RPXr.rs_1_P2 | apply RPXr.rs_3_P2 | apply RPXr.rs_m_F4 | apply RPXr.rs_1_F4
        | apply RPXr.rs_3_F4 | apply RPXr.rs_m_P0 | apply RPXr.rs_0_P0 | apply RPXr.rs_1_P0 | apply RPXr.rs_2_P0
        | apply RPXr.rs_3_P0 ].
Qed.
Lemma rest_bt p c e n X: rst p c = Some (e, n) -> [1;1] *> restx n *> X = btx n *> [1] *> X.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; reflexivity. Qed.

Inductive RPX : top -> list dx -> list dx -> list Sym -> top -> list dx -> Prop :=
  | X_nil tp rout : RPX tp rout [] [] tp rout
  | X_can tp rout d ds tx tp' rout' : d <> D3 -> RPX tp (Sd d :: rout) ds tx tp' rout' -> RPX tp rout (Sd d :: ds) tx tp' rout'
  | X_thru tp rout p c p' c' ds tx tp' rout' : thru p c = Some (p', c') ->
      RPX tp (c' :: p' :: rout) ds tx tp' rout' -> RPX tp (p :: rout) (c :: ds) tx tp' rout'
  | X_top ds tx tp' rout' : RPX (TDig D3) [Sd Dm] ds tx tp' rout' -> RPX (TDig D2) [] (Sd D3 :: ds) tx tp' rout'
  | X_detach ds tx tp' rout' : RPX TLone [] ds tx tp' rout' -> RPX TLone [] (Sd D3 :: ds) (tx ++ EXT) tp' rout'
  | X_rs tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' : topok tp -> rst p c = Some (e, n) ->
      RPX tp [] (rev (e :: rout)) tx1 tp1 rout2 -> RPX tp1 rout2 (n :: ds) tx2 tp' rout' ->
      RPX tp (p :: rout) (c :: ds) (tx2 ++ tx1 ++ [1;1;1]) tp' rout'.

Lemma rpassx tp rout ds tx tp' rout' W r: RPX tp rout ds tx tp' rout' ->
  decstackx (rev rout) (W <* TB tp) {{C}}> Btx ds *> r -->* decstackx (rev rout') (W <* tx <* TB tp') {{C}}> r.
Proof.
  intros H; revert W r.
  induction H as [tp rout | tp rout d ds tx tp' rout' Hd _ IH | tp rout p c p' c' ds tx tp' rout' Ht _ IH
                 | ds tx tp' rout' _ IH | ds tx tp' rout' _ IH
                 | tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' Htp Hr _ IH1 _ IH2]; intros W r.
  - finish.
  - cbn [Btx btx]. repeat rewrite Str_app_assoc.
    follow (decode1 d (decstackx (rev rout) (W <* TB tp)) (Btx ds *> r) Hd).
    change (decstackx (rev rout) (W <* TB tp) <* dec d) with (decstackx (rev rout) (W <* TB tp) <* decx (Sd d)).
    rewrite <- decstackx_app. apply IH.
  - cbn [Btx rev]. rewrite decstackx_app. repeat rewrite Str_app_assoc.
    follow (thru_ok p c p' c' (decstackx (rev rout) (W <* TB tp)) (Btx ds *> r) Ht).
    rewrite <- !decstackx_app.
    replace ((rev rout ++ [p']) ++ [c']) with (rev (c' :: p' :: rout)) by (cbn [rev]; rewrite <- app_assoc; reflexivity).
    apply IH.
  - cbn [Btx btx rev decstackx TB]. repeat rewrite Str_app_assoc.
    change (W <* [1;0;1;1;1;0;0]) with (W <* [1;1;1;0;0] <* [1;0]).
    follow fire2. apply (IH W r).
  - cbn [Btx btx rev decstackx TB]. repeat rewrite Str_app_assoc.
    follow (detach W (Btx ds *> r)).
    follow (IH (W <* EXT) r).
    rewrite !side_app. finish.
  - cbn [Btx rev]. rewrite decstackx_app. repeat rewrite Str_app_assoc.
    follow (rst_ok p c e n (decstackx (rev rout) (W <* TB tp)) (Btx ds *> r) Hr).
    follow (backx tp (rev rout) W e (restx n *> Btx ds *> r) Htp).
    rewrite rev_involutive.
    replace (Ercatx rout *> Er'x e *> restx n *> Btx ds *> r)
      with (Ercatx (rev (rev (e :: rout))) *> restx n *> Btx ds *> r)
      by (rewrite rev_involutive; cbn [Ercatx]; rewrite Str_app_assoc; reflexivity).
    rewrite dec_inputx.
    follow (IH1 (W <* [1;1;1]) ([1;1] *> restx n *> Btx ds *> r)).
    rewrite (rest_bt p c e n _ Hr).
    replace (btx n *> [1] *> Btx ds *> r) with (Btx (n :: ds) *> r)
      by (cbn [Btx]; repeat rewrite Str_app_assoc; reflexivity).
    follow (IH2 (W <* [1;1;1] <* tx1) r).
    rewrite !side_app. finish.
Qed.

(* passes that stay below the top digit (no X_top / X_detach): values *)
Inductive RPN : top -> list dx -> list dx -> list Sym -> top -> list dx -> Prop :=
  | N_nil tp rout : RPN tp rout [] [] tp rout
  | N_can tp rout d ds tx tp' rout' : d <> D3 -> RPN tp (Sd d :: rout) ds tx tp' rout' -> RPN tp rout (Sd d :: ds) tx tp' rout'
  | N_thru tp rout p c p' c' ds tx tp' rout' : thru p c = Some (p', c') ->
      RPN tp (c' :: p' :: rout) ds tx tp' rout' -> RPN tp (p :: rout) (c :: ds) tx tp' rout'
  | N_rs tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' : topok tp -> rst p c = Some (e, n) ->
      RPN tp [] (rev (e :: rout)) tx1 tp1 rout2 -> RPN tp1 rout2 (n :: ds) tx2 tp' rout' ->
      RPN tp (p :: rout) (c :: ds) (tx2 ++ tx1 ++ [1;1;1]) tp' rout'.
Lemma rpn_rpx tp rout ds tx tp' rout': RPN tp rout ds tx tp' rout' -> RPX tp rout ds tx tp' rout'.
Proof. induction 1; [constructor | apply X_can | eapply X_thru | eapply X_rs]; eauto. Qed.

Definition dvx x : Z := match x with Sd d => dv d | P0 => 0 | P2 => 2 | PM => -2 | F4 => 4 end%Z.
Fixpoint wvx (l : list dx) : Z := match l with [] => 0%Z | d :: l => (dvx d * 4 ^ Z.of_nat (length l) + wvx l)%Z end.
Lemma wvx_app X Y: wvx (X ++ Y) = (wvx X * 4 ^ Z.of_nat (length Y) + wvx Y)%Z.
Proof.
  induction X as [|x X IH]; cbn [app wvx length]; [lia|].
  rewrite IH, length_app, Nat2Z.inj_add, Z.pow_add_r by lia. lia.
Qed.
Lemma thru_val p c p' c': thru p c = Some (p', c') -> (4 * dvx p + dvx c = 4 * dvx p' + dvx c')%Z.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; reflexivity. Qed.
Lemma rst_val p c e n: rst p c = Some (e, n) -> (4 * dvx p + dvx c = 4 * dvx e + dvx n)%Z.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; reflexivity. Qed.
Lemma swap2 X a b c d Y: (4 * dvx a + dvx b = 4 * dvx c + dvx d)%Z -> wvx (X ++ a :: b :: Y) = wvx (X ++ c :: d :: Y).
Proof.
  intros H. rewrite !wvx_app. cbn [wvx length].
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia. set (q := (4 ^ Z.of_nat (length Y))%Z).
  assert (E: ((4 * dvx a + dvx b) * q = (4 * dvx c + dvx d) * q)%Z) by (rewrite H; reflexivity). lia.
Qed.
Lemma rpn_meas tp rout ds tx tp' rout': RPN tp rout ds tx tp' rout' ->
  tp' = tp /\ length rout' = length rout + length ds /\ wvx (rev rout') = wvx (rev rout ++ ds) /\ exists k, tx = [1]^^k.
Proof.
  induction 1 as [tp rout | tp rout d ds tx tp' rout' Hd _ IH | tp rout p c p' c' ds tx tp' rout' Ht _ IH
                 | tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' Htp Hr _ IH1 _ IH2].
  - split; [reflexivity|]. split; [cbn [length]; lia|]. split; [rewrite app_nil_r; reflexivity | exists O; reflexivity].
  - destruct IH as (-> & L & V & K). split; [reflexivity|]. split; [cbn [length] in *; lia|]. split; [|exact K].
    rewrite V. cbn [rev]. rewrite <- app_assoc. reflexivity.
  - destruct IH as (-> & L & V & K). split; [reflexivity|]. split; [cbn [length] in *; lia|]. split; [|exact K].
    rewrite V. cbn [rev]. rewrite <- !app_assoc. cbn [app]. symmetry. apply swap2. apply thru_val. exact Ht.
  - destruct IH1 as (-> & L1 & V1 & [k1 ->]). destruct IH2 as (-> & L2 & V2 & [k2 ->]).
    rewrite length_rev in L1. cbn [length] in L1, L2.
    split; [reflexivity|]. split; [cbn [length]; lia|]. split.
    + rewrite V2, wvx_app, V1. cbn [rev app].
      replace (wvx (rev rout ++ [e]) * 4 ^ Z.of_nat (length (n :: ds)) + wvx (n :: ds))%Z
        with (wvx ((rev rout ++ [e]) ++ n :: ds)) by (rewrite wvx_app; reflexivity).
      rewrite <- !app_assoc. cbn [app]. symmetry. apply swap2. apply rst_val. exact Hr.
    + exists (k2 + k1 + 3). rewrite !lpow_add. rewrite <- !app_assoc. reflexivity.
Qed.
End RPX.
Print Assumptions RPX.rpassx.
Print Assumptions RPX.rpn_meas.
