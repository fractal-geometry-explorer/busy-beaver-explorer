(* busycoq's counting lemma count_maxQ, extended to counters whose top digit is D1, for the holdout
   1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (bbchallenge 7846).
   TCD1.v is busycoq's verify/PR_TranslatedCounter.v up to count_maxQ, with `dtop` widened from
   {TDig D2, TLone} to {TDig D2, TLone, TDig D1} (made by mkTCD1.sh); every proof goes through unchanged
   except one destruct pattern. The bounded tape rules count_maxQ needs are proved here for the holdout's table
   by busycoq's own tactics. *)
From BusyCoq Require Import Individual62 ES_v3 TCD1.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Set Warnings "-abstract-large-number".

Ltac rule := unfold bt, dec, Rl, Er, Er', EXT, OVT, MLONE; let l := fresh "l" in let r := fresh "r" in
  lazymatch goal with
  | |- forall d : dg, _ => intros [] l r; intros; try congruence; es' & l r
  | |- forall _, _ -[_]->* _ => intros r; first [solve [finish] | es' & r]
  | |- _ => intros l r; es' & l r end.

Module H7846.
Definition tm := Eval compute in (TM_from_str "1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA").

(* From RecT l0 tp (Q ++ ws) d0 with 2k zeros on the right, where tp is TDig D2, TLone or TDig D1, Q has no D3,
   Inv ws d0, d0 <> Dm and 3 (wv (ws d0) + k) = 2 4^(|ws|+1) - 5, the machine reaches the counter at its maximum
   Q ++ D2^|ws| with low digit D1, having added N ones to the wall. *)
Theorem count_max tp Q: dtop tp -> count3 Q = O -> forall k ws d0 l0, Inv ws d0 -> d0 <> Dm ->
  (3 * (wv (ws ++ [d0]) + Z.of_nat k) = 2 * 4 ^ Z.of_nat (S (length ws)) - 5)%Z ->
  exists N, (forall r, RecT l0 tp (Q ++ ws) d0 ([0]^^(2 * k) *> r) -[tm]->*
    RecT (l0 <* [1]^^N) tp (Q ++ repeat D2 (length ws)) D1 r) /\
    N + cls (repeat D2 (length ws) ++ [D1]) = cls (ws ++ [d0]) + 2 * k.
Proof.
  intros Hdt HQ. eapply (count_maxQ tm A); [rule .. | exact Hdt | exact HQ].
Qed.

Corollary count_max_D1 Q: count3 Q = O -> forall k ws d0 l0, Inv ws d0 -> d0 <> Dm ->
  (3 * (wv (ws ++ [d0]) + Z.of_nat k) = 2 * 4 ^ Z.of_nat (S (length ws)) - 5)%Z ->
  exists N, (forall r, RecT l0 (TDig D1) (Q ++ ws) d0 ([0]^^(2 * k) *> r) -[tm]->*
    RecT (l0 <* [1]^^N) (TDig D1) (Q ++ repeat D2 (length ws)) D1 r) /\
    N + cls (repeat D2 (length ws) ++ [D1]) = cls (ws ++ [d0]) + 2 * k.
Proof. apply count_max. right; right; reflexivity. Qed.
End H7846.
Print Assumptions H7846.count_max_D1.
