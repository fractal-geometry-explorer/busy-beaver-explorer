(* The overflow chain used as a shortcut at every merge of the holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA
   (higher/round/hyb.py, chain): a lone counter at its maximum D2^N D1 with any wall 1^x, on Z2 N blank cells,
   drops into the trail blocks KS N x and ends as the empty lone counter with low digit D3.
   This is busycoq's s2_run for this machine; all its hypotheses are the local rules of HoldRules.v.
   In run lengths: block k of S2T is 1^(k+2) 0 1 1 0, and KS N x = [x+12 or 2*4^2-2, ..., 2*4^N-2, x+3N+9] read from
   the counter outwards, so with the wall x+2 = 2*4^(N+1) - 3(N+1) - 6 every block is 1^(2*4^j). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenH HoldRules.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Module HChain.
Notation tm := HR.tm.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Notation EXT1 := HR.EXT1.
Ltac hr := first [exact HR.h_decode1 | exact HR.h_erase1 | exact HR.h_low1 | exact HR.h_turn1 | exact HR.h_turn2 | exact HR.h_lowexit1 | exact HR.h_fast | exact HR.h_low3 | exact HR.h_exit3_0 | exact HR.h_exit3_2 | exact HR.h_trig_m | exact HR.h_trig_1 | exact HR.h_exitT | exact HR.h_fire2 | exact HR.h_fire3_m | exact HR.h_fire3_1 | exact HR.h_turnL | exact HR.h_detach | exact HR.h_top3 | exact HR.h_era1 | exact HR.h_exhaust | exact HR.h_mark | exact HR.h_absorb | exact HR.h_opening | exact HR.h_seed | exact HR.h_rs_open | exact HR.h_low9 | exact HR.h_trig_mg | exact HR.h_trig_1g | exact HR.h_e2_0 | exact HR.h_e2_2 | exact HR.h_e3_0].

Theorem chain N: 1 <= N -> forall l x r,
  RecT (l <* [1;1] <* [1]^^x) TLone (repeat D2 N) D1 ([0]^^(Z2 N) *> r) -->*
  RecT (S2T (KS N x) l <* [1;1]) TLone [] D3 r.
Proof.
  intros HN l x r. eapply s2_run; try solve [hr | exact HN].
Qed.

(* the blocks, for the wall the run always has: x + 2 = 2 * 4^(N+1) - 3 (N+1) - 6 *)
Lemma KS_top N x: 2 <= N -> exists ks, KS N x = ks ++ [x + 3 * N + 9].
Proof. intros HN. destruct N as [|[|N]]; [lia | lia |]. eexists. reflexivity. Qed.
End HChain.
Print Assumptions HChain.chain.
