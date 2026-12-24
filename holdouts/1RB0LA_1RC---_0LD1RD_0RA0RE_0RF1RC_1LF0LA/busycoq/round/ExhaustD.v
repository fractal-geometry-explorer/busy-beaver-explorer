(* The local tape rules of busycoq's translated-counter argument (Section Gen of verify/PR_TranslatedCounter.v,
   BB6 branch 69c20cb), proved for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA with SA = A, and this machine's own
   form of the one rule that differs, `exhaust` (the end of a lone counter): it needs 8 blank cells, where
   busycoq's machine needs 7, and leaves 1^9 0 1^7 instead of 1^12 0 1^3. TCGen.v is PR_TranslatedCounter.v cut
   just before `Module TM1` (see check.sh). Every lemma is closed under the global context. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Open Scope string_scope.

Module Ours.
Definition tm := Eval compute in (TM_from_str "1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA").
Notation SA := A.
Lemma decode1 : forall d l r, d <> D3 -> l {{C}}> bt d *> [1] *> r -[tm]->* l <* dec d {{C}}> r.
Proof. rule. Qed.

Lemma erase1 : forall d l r, l <* Rl d {{SA}}> [0;0;0;0] *> r -[tm]->* l {{SA}}> [0] *> Er d *> r.
Proof. rule. Qed.

Lemma low1 : forall l r, l <* [1;0;1;1;1;0;1;1;1;0] {{C}}> [0;0] *> r -[tm]->* l {{SA}}> [0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. rule. Qed.

Lemma turn1 : forall l r, l <* [0] {{SA}}> [0;0;0;0] *> Er' D1 *> r -[tm]->* l <* [1;1;0;1;1;1;0;0;1;1;1] {{C}}> [1;1] *> r.
Proof. rule. Qed.

Lemma turn2 : forall l r, l <* [0] {{SA}}> [0;0;0;0] *> Er' D2 *> r -[tm]->* l <* [1;0;1;1;1;0;0;1;1;1] {{C}}> [1;1] *> r.
Proof. rule. Qed.

Lemma lowexit1 : forall l r, l {{C}}> [1;1;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1;0;1;1;0;1;1;1;0;1] {{C}}> r.
Proof. rule. Qed.

Lemma fast : forall l r, l <* [1;0;1;1;0] {{C}}> [0;0] *> r -[tm]->* l <* [1;0;1;1;1;0;1] {{C}}> r.
Proof. rule. Qed.

Lemma low3 : forall l r, l <* [1;0;1;1;1;0;1;1;1;1;0] {{C}}> [0;0] *> r -[tm]->* l {{SA}}> [0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. rule. Qed.

Lemma exit3_0 : forall l r, l <* dec D0 {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1] {{C}}> r.
Proof. rule. Qed.

Lemma exit3_2 : forall l r, l <* dec D2 {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1] {{C}}> r.
Proof. rule. Qed.

Lemma trig_m : forall l r, l <* dec Dm {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D0 *> [1;1;1;1;1;1;1] *> r.
Proof. rule. Qed.

Lemma trig_1 : forall l r, l <* dec D1 {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D2 *> [1;1;1;1;1;1;1] *> r.
Proof. rule. Qed.

Lemma exitT : forall l r, l {{C}}> [1;1;1;1;1;1;1;1;1] *> r -[tm]->* l <* [1;0;1;1;0;1;1;0;1] {{C}}> r.
Proof. rule. Qed.

Lemma fire2 : forall l r, l <* [1;0] {{C}}> bt D3 *> [1] *> r -[tm]->* l <* [1;1;0;1] <* dec Dm {{C}}> r.
Proof. rule. Qed.

Lemma fire3_m : forall l r, l <* [1;1;0;1;1;0] {{C}}> bt D3 *> r -[tm]->* l {{SA}}> [0] *> Er D0 *> [1;1;1;0] *> r.
Proof. rule. Qed.

Lemma fire3_1 : forall l r, l <* [1;1;0;1;1;1;0] {{C}}> bt D3 *> r -[tm]->* l {{SA}}> [0] *> Er D2 *> [1;1;1;0] *> r.
Proof. rule. Qed.

Lemma turnL : forall l r, l <* [0] <* [1;1;1;0] {{SA}}> [0;0;0;0] *> r -[tm]->* l <* [1;1;1] <* [1;1;0;0] {{C}}> [1;1] *> r.
Proof. rule. Qed.

Lemma detach : forall W r, W <* [1;1;0;0] {{C}}> bt D3 *> [1] *> r -[tm]->* W <* EXT <* [1;1;0;0] {{C}}> r.
Proof. rule. Qed.

Lemma top3 : forall l r, l <* [1] <* [0] {{SA}}> [0;0;0;0] *> Er' D3 *> r -[tm]->* l <{{SA}} OVT *> r.
Proof. rule. Qed.

Lemma era1 : forall l r, l <* [1] <{{SA}} r -[tm]->* l <{{SA}} [0] *> r.
Proof. rule. Qed.

Lemma mark : forall l r, l <* [1;1;0;1] {{SA}}> [0;0;0;0] *> r -[tm]->* l {{SA}}> [1;0;1;1;1;1;1;1] *> r.
Proof. rule. Qed.

Lemma absorb : forall l r, l <* [1;0] {{C}}> [1;1;1;1;1;1] *> r -[tm]->* l <* [1;1;0;1;1;0] <* [1;0] {{C}}> r.
Proof. rule. Qed.

Lemma opening : forall l r, l <* [1;0] {{C}}> [0;1;1;1;1;1;1;1;0;1] *> r -[tm]->* l <* [0;0] <* [1;1;0;1;1;1] <* [1;1;0;0] {{C}}> r.
Proof. rule. Qed.

Lemma seed : forall r, 0inf <{{SA}} [0] *> r -[tm]->* 0inf {{A}}> [0;0] *> r.
Proof. rule. Qed.

Lemma rs_open : forall l r, l <* [1;1;0] <* [0;0] <* [1;1;1] {{SA}}> [0;0;0;0;0;0;0;0] *> r -[tm]->*
    l <* [1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;0] {{C}}> r.
Proof. rule. Qed.

Lemma low9 : forall l r, l <* [1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;0] {{C}}> [0;0] *> r -[tm]->*
    l {{SA}}> [0;0;0;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. rule. Qed.

Lemma trig_mg : forall l r, l <* dec Dm {{C}}> [1;1;0;0] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D0 *> r.
Proof. rule. Qed.

Lemma trig_1g : forall l r, l <* dec D1 {{C}}> [1;1;0;0] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D2 *> r.
Proof. rule. Qed.

Lemma e2_0 : forall l r, l <* dec D0 {{C}}> [1;1;0;0;0;0] *> r -[tm]->* l <* [1] {{SA}}> [0] *> Er D2 *> r.
Proof. rule. Qed.

Lemma e2_2 : forall l r, l <* dec D2 {{C}}> [1;1;0;0;0;0;0] *> r -[tm]->*
    l <* [1] {{SA}}> [0;0;0;0;0;0;1;1;1;1;1;1;0] *> r.
Proof. rule. Qed.

Lemma e3_0 : forall l r, l <* dec D0 {{C}}> [1;1;0;0;1;1;1;1;1;1;0;1;1;1;1;1;1;1] *> r -[tm]->*
    l <* [1;0;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1] {{C}}> r.
Proof. rule. Qed.

(* The one rule that differs from #428: the lone counter's run-out leaves 1^9 0 1^7, not 1^12 ++ EXT1,
   and it reads 8 blank cells, not 7. *)
Lemma exhaust_ours : forall l r,
    l <* [1;1;0] <* [0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0] {{C}}> [0;0;0;0;0;0;0;0;0] *> r -[tm]->*
    l <* [1;1;0] {{SA}}> [0;0;0;0;0;0;0;0;0;0] *> [1;1;1;1;1;1;1;1;1;1;1;1;0;0;1;1;1;1] *> r.
Proof. rule. Qed.
(* what stands left of the walker during a whole cycle: 1^3 0 1^2 0 1^5 0 on blank tape *)
Definition PB : side := 0inf <* [0;1;1;1;1;1;0;1;1;0;1;1;1].
End Ours.
Print Assumptions Ours.exhaust_ours.
