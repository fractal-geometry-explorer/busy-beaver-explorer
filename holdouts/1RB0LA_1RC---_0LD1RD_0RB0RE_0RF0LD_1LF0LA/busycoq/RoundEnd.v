(* The end of a lone-top round of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA, for every descent.
   Uses busycoq's translated-counter theory recut without #428's own end-of-round hypotheses (TCGenD.v, written
   by mkTCGenD.py) and this machine's local rules (ExhaustD.v = Exhaust.v on top of TCGenD, module Ours).
   Build: check_roundend.sh.
   - s2end_ours: the run-out of the lone counter (exhaust, 8 blank cells) and busycoq's sweep, which turns every
     trail block 1^(k+2) 0 11 0 into a marker 0^k 1^6;
   - ritual: from state A on blank tape followed by 56 blank cells, the machine writes the restart tape
     (the same 2028 steps as from the blank start);
   - round_end: both together: the restart RS with the new packet in front of the remaining tape;
   - peak_to_restart / descent_to_restart: busycoq's descent s2_run first (from the full lone counter 2^N 1). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.

Module RoundEnd.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(* what exhaust leaves: 1^9 0 1^7 *)
Definition TX : list Sym := [1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1].
(* the left side at every restart, nearest cell first: RecT (0inf <* [1;1;1]) TLone [D1; D0] D2 *)
Definition L0l : list Sym := [1;0;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;1;1;1].
Definition SEEDR : list Sym := [0]^^13 ++ [1;1;1;1;1;1] ++ [0;0;0;0;0;0] ++ TX.
(* the restart configuration with stack r *)
Definition RS (r : side) : Q * tape := 0inf <* L0l {{C}}> SEEDR *> r.

Lemma RS_RecT r : RS r = RecT (0inf <* [1;1;1]) TLone [D1; D0] D2 (SEEDR *> r).
Proof. reflexivity. Qed.

Lemma s2end_ours k ks l r:
  RecT (S2T (k :: ks) l <* [1;1]) TLone [] D3 ([0;0;0;0;0;0;0;0] *> r) -->*
  l <{{A}} [0;0;0] *> S3B (k :: ks) *> [0;0;0;0;0;0] *> TX *> r.
Proof.
  unfold RecT. cbn [S2T rev lstack base Rl].
  change (S2T ks l <* [1]^^(S (S k)) <* [0;1;1;0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0])
    with (S2T ks l <* [1]^^(S (S k)) <* [1;1;0] <* [0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0]).
  follow exhaust_ours.
  change (S2T ks l <* [1]^^(S (S k)) <* [1;1;0] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> TX *> r)
    with (S2T (k :: ks) l <{{A}} [0;0;0] *> ([0;0;0;0;0;0] *> TX *> r)).
  follow (sweep tm A era1 mark (k :: ks) l ([0;0;0;0;0;0] *> TX *> r)). finish.
Qed.

Lemma ritual r : 0inf {{A}}> [0]^^56 *> r -->* RS r.
Proof.
  pose proof (run_spec tm 2028 (BoundedConfig.Build_T ([0]^^17) ([0]^^56) A R) 0inf r) as E.
  rewrite start_eq in E.
  replace (run tm 2028 (BoundedConfig.Build_T ([0]^^17) ([0]^^56) A R))
    with (BoundedConfig.Build_T L0l SEEDR C R) in E by (vm_compute; reflexivity).
  exact E.
Qed.

Lemma S3B_app l1 l2: S3B (l1 ++ l2) = S3B l2 ++ S3B l1.
Proof.
  induction l1 as [|k l1 IH]; cbn [app S3B]; [rewrite app_nil_r; reflexivity|].
  rewrite IH, <- app_assoc. reflexivity.
Qed.

(* the start of every round: the seed 0^13 1^6 0^6 1^9 0 1^7 is absorbed and the counter 112110|0 (7 digits,
   lone top, wall 1^21) faces the stack, 6 cells into its first gap (1218 steps, by computation) *)
Definition LF0 : list Sym := [1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;
  1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0]%list ++ [1]^^21.
Lemma round_start r : RS ([0;0;0;0;0;0] *> r) -->* RecT (0inf <* [1]^^21) TLone [D1;D1;D2;D1;D1;D0] D0 r.
Proof.
  pose proof (run_spec tm 1218 (BoundedConfig.Build_T L0l (SEEDR ++ [0;0;0;0;0;0]) C R) 0inf r) as E.
  replace (run tm 1218 (BoundedConfig.Build_T L0l (SEEDR ++ [0;0;0;0;0;0]) C R))
    with (BoundedConfig.Build_T LF0 [] C R) in E by (vm_compute; reflexivity).
  cbn [BoundedConfig.to_config] in E. unfold RS. rewrite <- Str_app_assoc.
  assert (EQ: RecT (0inf <* [1]^^21) TLone [D1;D1;D2;D1;D1;D0] D0 r = 0inf <* LF0 {{C}}> [] *> r).
  { reflexivity. }
  rewrite EQ. exact E.
Qed.

Lemma zeros_app a b (r : side) : [0]^^a *> [0]^^b *> r = [0]^^(a + b) *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

(* the whole end of a round: the trail S2T (ks ++ [kl]) on blank tape (its innermost block, the peak wall
   1^(kl+2) 0 11 0, directly on blank tape), the lone counter run out, 8 blank cells after it *)
Theorem round_end kl ks r: 52 <= kl ->
  RecT (S2T (ks ++ [kl]) 0inf <* [1;1]) TLone [] D3 ([0;0;0;0;0;0;0;0] *> r) -->*
  RS ([0]^^(kl - 52) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> TX *> r).
Proof.
  intros Hk.
  assert (E: exists k ks', ks ++ [kl] = k :: ks') by (destruct ks; eexists; eexists; reflexivity).
  destruct E as [k [ks' E]]. rewrite E.
  follow (s2end_ours k ks' 0inf r).
  rewrite <- E, S3B_app. cbn [S3B app].
  change ([0;0;0] *> ?X) with ([0] *> [0;0] *> X).
  follow seed.
  rewrite !Str_app_assoc.
  assert (EQ: forall R : side, [0;0] *> [0;0] *> [0]^^kl *> R = [0]^^56 *> ([0]^^(kl - 52) *> R)).
  { intros R. rewrite zeros_app.
    change ([0;0] *> [0;0] *> [0]^^kl *> R) with ([0]^^4 *> [0]^^kl *> R). rewrite zeros_app.
    f_equal. f_equal. lia. }
  rewrite EQ. apply ritual.
Qed.

(* busycoq's descent s2_run (generic, here from TCGenD with this machine's rules) followed by round_end:
   from the full lone counter 2^N 1 on the peak wall 1^(x+2) (on blank tape), with Z2 N + 8 blank cells,
   to the next restart. *)
Lemma KS_last N x: 1 <= N -> KS N x = removelast (KS N x) ++ [x + 3 * N + 9].
Proof.
  intros HN. destruct N as [|[|N]]; [lia| cbn; f_equal; lia |].
  change (KS (S (S N)) x) with (KS (S N) (2 * 4 ^ S (S N) - 3 * S (S N) - 8) ++ [x + 3 * S (S N) + 9]).
  rewrite removelast_last. reflexivity.
Qed.

Theorem peak_to_restart N x r: 1 <= N -> 43 <= x + 3 * N ->
  RecT (0inf <* [1;1] <* [1]^^x) TLone (repeat D2 N) D1 ([0]^^(Z2 N) *> [0;0;0;0;0;0;0;0] *> r) -->*
  RS ([0]^^(x + 3 * N - 43) *> [1;1;1;1;1;1] *> S3B (removelast (KS N x)) *> [0;0;0;0;0;0] *> TX *> r).
Proof.
  intros HN Hx.
  follow (s2_run tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1 exitT fire2
    fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0
    N HN 0inf x ([0;0;0;0;0;0;0;0] *> r)).
  pose proof (KS_last N x HN) as E. set (ks := removelast (KS N x)) in *. rewrite E.
  follow (round_end (x + 3 * N + 9) ks r ltac:(lia)).
  replace (x + 3 * N + 9 - 52) with (x + 3 * N - 43) by lia. finish.
Qed.

(* the general end of a round: the last descent starts from the full lone counter 2^N 1 whose wall 1^(x+2) sits
   on a trail S2T (ks0 ++ [kl]) on blank tape (kl + 2 = the oldest wall). In the real run this is reached in every
   round with N = 1, x = 18 (checked for 8 rounds by ../chkdesc.py). *)
Theorem descent_to_restart N x ks0 kl r: 1 <= N -> 52 <= kl ->
  RecT (S2T (ks0 ++ [kl]) 0inf <* [1;1] <* [1]^^x) TLone (repeat D2 N) D1 ([0]^^(Z2 N) *> [0;0;0;0;0;0;0;0] *> r) -->*
  RS ([0]^^(kl - 52) *> [1;1;1;1;1;1] *> S3B (KS N x ++ ks0) *> [0;0;0;0;0;0] *> TX *> r).
Proof.
  intros HN Hk.
  follow (s2_run tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1 exitT fire2
    fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0
    N HN (S2T (ks0 ++ [kl]) 0inf) x ([0;0;0;0;0;0;0;0] *> r)).
  rewrite <- S2T_app, app_assoc.
  apply (round_end kl (KS N x ++ ks0) r Hk).
Qed.

End RoundEnd.
Print Assumptions RoundEnd.peak_to_restart.
Print Assumptions RoundEnd.descent_to_restart.
Print Assumptions RoundEnd.round_end.
Print Assumptions RoundEnd.round_start.
