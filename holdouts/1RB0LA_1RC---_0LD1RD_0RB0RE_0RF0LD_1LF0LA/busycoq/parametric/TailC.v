From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Module TailC.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Definition TREST : list Sym := [1;1;1;0;1;1;1;1;1;1;1;0;0;0;0;0;0].
Definition ZT : list Sym := [1;1;1;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1;1;0;0].
Lemma ttrig_0 : forall l r, l <* Rl D0 <* [1;0] {{C}}> TREST *> r -->* l {{A}}> [0;0;0;0] *> ZT *> r.
Proof. unfold TREST, ZT. rule. Qed.
Lemma tex_m : forall l r, l <* dec Dm {{C}}> [1;1] *> ZT *> r -->* l <* [1] <* Rl Dm <* Rl D1 <* Rl D0 <* Rl D0 <* [1;0] {{C}}> r.
Proof. unfold ZT. rule. Qed.
Lemma tex_0 : forall l r, l <* dec D0 {{C}}> [1;1] *> ZT *> r -->* l <* [1] <* Rl D0 <* Rl D1 <* Rl D0 <* Rl D0 <* [1;0] {{C}}> r.
Proof. unfold ZT. rule. Qed.
Lemma tex_1 : forall l r, l <* dec D1 {{C}}> [1;1] *> ZT *> r -->* l <* [1] <* Rl D1 <* Rl D1 <* Rl D0 <* Rl D0 <* [1;0] {{C}}> r.
Proof. unfold ZT. rule. Qed.
Lemma tex_2 : forall l r, l <* dec D2 {{C}}> [1;1] *> ZT *> r -->* l <* [1] <* Rl D2 <* Rl D1 <* Rl D0 <* Rl D0 <* [1;0] {{C}}> r.
Proof. unfold ZT. rule. Qed.

Lemma tex e l r: e <> D3 -> l <* dec e {{C}}> [1;1] *> ZT *> r -->* l <* [1] <* Rl e <* Rl D1 <* Rl D0 <* Rl D0 <* [1;0] {{C}}> r.
Proof. intros H; destruct e; [exact (tex_m l r)|exact (tex_0 l r)|exact (tex_1 l r)|exact (tex_2 l r)|congruence]. Qed.

Lemma passZ l0 tp t ts tx tp' rout Z r: topok tp -> RP tp [] (t :: ts) tx tp' rout ->
  lstack (rev (t :: ts)) (base tp l0) {{A}}> [0;0;0;0] *> Z *> r -->*
  decstack (rev rout) (l0 <* [1;1;1] <* tx <* TB tp') {{C}}> [1;1] *> Z *> r.
Proof.
  intros Htp HRP.
  follow (erases tm A erase1). rewrite Ers_cat. repeat rewrite Str_app_assoc. change ([0] *> [0;0;0] *> ?X) with ([0;0;0;0] *> X).
  follow (fun R => turnB tm A erase1 turn1 turn2 turnL tp l0 R Htp). rewrite dec_input, Bt_Bs.
  follow (rpass tm A decode1 erase1 turn1 turn2 fire2 fire3_m fire3_1 turnL detach tp [] (t :: ts) tx tp' rout (l0 <* [1;1;1]) ([1;1] *> Z *> r) HRP). finish.
Qed.

(* the tail event proper: from low digit 0, the rest 1^3 0 1^7 0^6 of T (after the absorb of its first 1^6) *)
Lemma tail0 l0 tp t ts tx tp' e rout r: topok tp -> RP tp [] (t :: ts) tx tp' (e :: rout) -> tbok tp' -> e <> D3 ->
  RecT l0 tp (t :: ts) D0 (TREST *> r) -->* RecT (l0 <* [1;1;1] <* tx) tp' (rev rout ++ [e; D1; D0]) D0 r.
Proof.
  intros Htp HRP Htp' He. unfold RecT. cbn [lstack].
  follow (ttrig_0 (lstack (rev (t :: ts)) (base tp l0)) r).
  follow (passZ l0 tp t ts tx tp' (e :: rout) ZT r Htp HRP).
  cbn [rev]. rewrite decstack_app. cbn [decstack].
  follow (tex e (decstack (rev rout) (l0 <* [1;1;1] <* tx <* TB tp')) r He).
  rewrite dec_l, (TB_base tp' _ Htp'), !rev_app_distr, rev_involutive. cbn [rev app lstack]. finish.
Qed.

Definition incKQo := incKQ tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0.

(* the whole tail step: 0^6 (three incs), 1^6 (absorb), then TREST *)
Lemma tail_step tp Q ws l0 r: dtop tp -> count3 Q = O -> scan false Q = Some false -> Inv ws D0 ->
  (3 * (wv (ws ++ [D0]) + 3) < 2 * (4 ^ Z.of_nat (S (length ws)) - 1))%Z ->
  exists ws' N tx e rout, RecT l0 tp (Q ++ ws) D0 ([0;0;0;0;0;0] *> [1;1;1;1;1;1] *> TREST *> r) -->*
      RecT (l0 <* [1]^^N <* [1;1;1] <* tx) tp (rev rout ++ [e; D1; D0]) D0 r /\
    Inv ws' D3 /\ length ws' = length ws /\ wv (ws' ++ [D3]) = (wv (ws ++ [D0]) + 3)%Z /\
    Inv (rev rout ++ [e; D1; D0]) D0 /\ length rout = length (Q ++ ws') /\
    wv ((rev rout ++ [e; D1; D0]) ++ [D0]) = (64 * wv ((Q ++ ws') ++ [D3]) + 16)%Z /\
    (exists k, tx = [1]^^k) /\
    N + 3 + length tx + cls ((rev rout ++ [e; D1; D0]) ++ [D0]) = cls (Q ++ ws ++ [D0]) + 29.
Proof.
  intros Hdt HQ HQs HI Hcap.
  assert (Htp: topok tp) by (destruct Hdt as [-> | ->]; unfold topok; auto).
  destruct (incKQo tp Q Hdt HQ 3 ws D0 l0 ([1;1;1;1;1;1] *> TREST *> r) HI ltac:(discriminate) Hcap)
    as (ws' & d0' & N & Hrun & HI' & Hdm & Hlen & Hwv & Hcl & _).
  assert (Hd: d0' = D3).
  { assert (Hm: Z.modulo (wv (ws' ++ [d0'])) 4 = 3%Z).
    { rewrite Hwv, wv_snoc. cbn [dv]. rewrite Z.add_0_r, <- Z.add_mod_idemp_l by lia.
      rewrite Z.mul_comm, Z_mod_mult. reflexivity. }
    rewrite wv_snoc in Hm. rewrite Z.add_comm, Z.mul_comm, Z_mod_plus_full in Hm.
    destruct d0'; cbn in Hm; try discriminate; [exfalso; apply Hdm; reflexivity | reflexivity]. }
  subst d0'.
  set (W := (Q ++ ws') ++ [D3]).
  assert (Hok: ok false W).
  { unfold W. rewrite <- app_assoc. unfold ok. rewrite scan_app, HQs. exact HI'. }
  assert (HW3: count3 W <> O).
  { unfold W. clear. induction (Q ++ ws') as [|d l IH]; [discriminate|]. destruct d; cbn; auto. }
  destruct (rp_exists tp Hdt (length W) (count3 W) (length W) [] W ltac:(cbn; lia) ltac:(lia) ltac:(lia) Hok)
    as (tx & rout' & HRP).
  destruct (rp_lowest tp [] W tx tp rout' HRP Hdt Hok HW3) as (X & B & HX & HB).
  destruct rout' as [|e rout].
  { cbn in HX. destruct X; discriminate. }
  assert (He: e <> D3).
  { intros ->. cbn in HX. destruct B as [|b B] using rev_ind.
    - apply app_inj_tail in HX. destruct HX as [_ H]. discriminate.
    - change (Dm :: B ++ [b]) with ((Dm :: B) ++ [b]) in HX. rewrite app_assoc in HX.
      apply app_inj_tail in HX. destruct HX as [_ <-].
      rewrite count3_app in HB. cbn in HB. lia. }
  destruct (rp_meas tp [] W tx tp (e :: rout) HRP Hdt Hok) as (Hl & Hc & Hv & Hk).
  destruct (rp_mono tp [] W tx tp (e :: rout) HRP Hdt [] ltac:(cbn; rewrite app_nil_r; exact Hok)) as (_ & Hok').
  rewrite app_nil_r in Hok'. cbn [rev] in Hok', Hv, Hl.
  assert (HInv: Inv (rev rout ++ [e; D1; D0]) D0).
  { unfold Inv; cbn [lowc]. change [e; D1; D0] with ((([e] ++ [D1]) ++ [D0])).
    rewrite !app_assoc. apply ok_stop; [auto|]. apply ok_stop; [auto|]. apply ok_stop; [auto|]. exact Hok'. }
  assert (Hl2: length rout = length (Q ++ ws')).
  { unfold W in Hl. rewrite app_length in Hl. cbn in Hl. lia. }
  assert (HWne: W <> []) by (unfold W; destruct (Q ++ ws'); discriminate).
  assert (Hv2: wv ((rev rout ++ [e; D1; D0]) ++ [D0]) = (64 * wv ((Q ++ ws') ++ [D3]) + 16)%Z).
  { replace ((rev rout ++ [e; D1; D0]) ++ [D0]) with ((((rev rout ++ [e]) ++ [D1]) ++ [D0]) ++ [D0])
      by (rewrite <- !app_assoc; reflexivity).
    rewrite (wv_snoc _ D0), (wv_snoc _ D0), (wv_snoc _ D1), Hv.
    cbn [app]. unfold W. cbn [dv]. ring. }
  assert (Hc2: N + 3 + length tx + cls ((rev rout ++ [e; D1; D0]) ++ [D0]) = cls (Q ++ ws ++ [D0]) + 29).
  { cbn [cls] in Hc. unfold W in Hc. repeat rewrite cls_app in *. rewrite cls_rev.
    cbn [cls cl] in *. lia. }
  destruct W as [|t ts] eqn:EW; [congruence|].
  exists ws', N, tx, e, rout. split; [|split; [exact HI'|split; [exact Hlen|split; [exact Hwv|split; [exact HInv|split; [exact Hl2|split; [exact Hv2|split; [exact Hk|exact Hc2]]]]]]]].
  follow Hrun.
  follow (recT_absorb tm absorb (l0 <* [1]^^N) tp (Q ++ ws') D3 (TREST *> r)).
  fold W. rewrite EW.
  follow (tail0 (l0 <* [1]^^N) tp t ts tx tp e rout r Htp HRP (topok_tb tp Htp) He). finish.
Qed.
End TailC.
Print Assumptions TailC.tail_step.
