From BusyCoq Require Import Individual62 ES_v3 TCGenH.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Set Warnings "-abstract-large-number".
Ltac hrule := unfold bt, dec, Rl, Er, Er', EXT, OVT, MLONE; let l := fresh "l" in let r := fresh "r" in
  lazymatch goal with
  | |- forall d : dg, _ => intros [] l r; intros; try congruence; es' & l r
  | |- forall _, _ -[_]->* _ => intros r; first [solve [finish] | es' & r]
  | |- _ => intros l r; es' & l r end.
Module HR.
Definition tm := Eval compute in (TM_from_str "1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA").
Notation SA := A.
Definition EXT1 : list Sym := [0;0;1;1;1;1].
Notation EXR := ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1).
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Lemma h_decode1 :forall d l r, d <> D3 -> l {{C}}> bt d *> [1] *> r -[tm]->* l <* dec d {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_erase1 :forall d l r, l <* Rl d {{SA}}> [0;0;0;0] *> r -[tm]->* l {{SA}}> [0] *> Er d *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_low1 :forall l r, l <* [1;0;1;1;1;0;1;1;1;0] {{C}}> [0;0] *> r -[tm]->* l {{SA}}> [0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_turn1 :forall l r, l <* [0] {{SA}}> [0;0;0;0] *> Er' D1 *> r -[tm]->* l <* [1;1;0;1;1;1;0;0;1;1;1] {{C}}> [1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_turn2 :forall l r, l <* [0] {{SA}}> [0;0;0;0] *> Er' D2 *> r -[tm]->* l <* [1;0;1;1;1;0;0;1;1;1] {{C}}> [1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_lowexit1 :forall l r, l {{C}}> [1;1;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1;0;1;1;0;1;1;1;0;1] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_fast :forall l r, l <* [1;0;1;1;0] {{C}}> [0;0] *> r -[tm]->* l <* [1;0;1;1;1;0;1] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_low3 :forall l r, l <* [1;0;1;1;1;0;1;1;1;1;0] {{C}}> [0;0] *> r -[tm]->* l {{SA}}> [0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_exit3_0 :forall l r, l <* dec D0 {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_exit3_2 :forall l r, l <* dec D2 {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_trig_m :forall l r, l <* dec Dm {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D0 *> [1;1;1;1;1;1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_trig_1 :forall l r, l <* dec D1 {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D2 *> [1;1;1;1;1;1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_exitT :forall l r, l {{C}}> [1;1;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1;0;1;1;0;1;1;0;1] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_fire2 :forall l r, l <* [1;0] {{C}}> bt D3 *> [1] *> r -[tm]->* l <* [1;1;0;1] <* dec Dm {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_fire3_m :forall l r, l <* [1;1;0;1;1;0] {{C}}> bt D3 *> r -[tm]->* l {{SA}}> [0] *> Er D0 *> [1;1;1;0] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_fire3_1 :forall l r, l <* [1;1;0;1;1;1;0] {{C}}> bt D3 *> r -[tm]->* l {{SA}}> [0] *> Er D2 *> [1;1;1;0] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_turnL :forall l r, l <* [0] <* [1;1;1;0] {{SA}}> [0;0;0;0] *> r -[tm]->* l <* [1;1;1] <* [1;1;0;0] {{C}}> [1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_detach :forall W r, W <* [1;1;0;0] {{C}}> bt D3 *> [1] *> r -[tm]->* W <* EXT <* [1;1;0;0] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_top3 :forall l r, l <* [1] <* [0] {{SA}}> [0;0;0;0] *> Er' D3 *> r -[tm]->* l <{{SA}} OVT *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_era1 :forall l r, l <* [1] <{{SA}} r -[tm]->* l <{{SA}} [0] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_exhaust :forall l r,
    l <* [1;1;0] <* [0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0] {{C}}> [0;0;0;0;0;0;0;0;0] *> r -[tm]->*
    l <* [1;1;0] {{SA}}> [0;0;0;0;0;0;0;0;0;0] *> EXR *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_mark :forall l r, l <* [1;1;0;1] {{SA}}> [0;0;0;0] *> r -[tm]->* l {{SA}}> [1;0;1;1;1;1;1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_absorb :forall l r, l <* [1;0] {{C}}> [1;1;1;1;1;1] *> r -[tm]->* l <* [1;1;0;1;1;0] <* [1;0] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_opening :forall l r, l <* [1;0] {{C}}> [0;1;1;1;1;1;1;1;0;1] *> r -[tm]->* l <* [0;0] <* [1;1;0;1;1;1] <* [1;1;0;0] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_seed :forall r, 0inf <{{SA}} [0] *> r -[tm]->* 0inf {{A}}> [0;0] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_rs_open :forall l r, l <* [1;1;0] <* [0;0] <* [1;1;1] {{SA}}> [0;0;0;0;0;0;0;0] *> r -[tm]->*
    l <* [1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;0] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_low9 :forall l r, l <* [1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;0] {{C}}> [0;0] *> r -[tm]->*
    l {{SA}}> [0;0;0;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_trig_mg :forall l r, l <* dec Dm {{C}}> [1;1;0;0] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D0 *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_trig_1g :forall l r, l <* dec D1 {{C}}> [1;1;0;0] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D2 *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_e2_0 :forall l r, l <* dec D0 {{C}}> [1;1;0;0;0;0] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D2 *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_e2_2 :forall l r, l <* dec D2 {{C}}> [1;1;0;0;0;0;0] *> r -[tm]->*
    l <* [1] {{SA}}> [0;0;0;0;0;0;1;1;1;1;1;1;0] *> r.
Proof. Timeout 120 hrule. Qed.
Lemma h_e3_0 :forall l r, l <* dec D0 {{C}}> [1;1;0;0;1;1;1;1;1;1;0;1;1;1;1;1;1;1] *> r -[tm]->*
    l <* [1;0;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1] {{C}}> r.
Proof. Timeout 120 hrule. Qed.
End HR.
