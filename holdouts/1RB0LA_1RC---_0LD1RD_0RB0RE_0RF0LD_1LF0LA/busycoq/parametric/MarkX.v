(* Marker steps for counters with extended digits: even marker (absorb) and odd marker (borrow + absorb),
   and an odd gap followed by enough increments to clear the prime again. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr OddX OddX2 Climb.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module MarkX.
Import Ours RPX RPXE IncX IncX2 OddX OddX2 Climb.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Lemma recTX_absorb l0 tp ws d0 r: RecTX l0 tp ws d0 ([1;1;1;1;1;1] *> r) -->* RecTX l0 tp (ws ++ [Sd d0]) D0 r.
Proof. unfold RecTX. rewrite rev_app_distr. cbn [rev app lstackx Rlx]. follow absorb. finish. Qed.

(* even marker: value 4v, one more digit, 6 more cells *)
Lemma even_mark l0 tp ws d0 r: RecTX l0 tp ws d0 ([1;1;1;1;1;1] *> r) -->* RecTX l0 tp (ws ++ [Sd d0]) D0 r /\
  wvx ((ws ++ [Sd d0]) ++ [Sd D0]) = (4 * wvx (ws ++ [Sd d0]))%Z /\
  clsx ((ws ++ [Sd d0]) ++ [Sd D0]) = clsx (ws ++ [Sd d0]) + 6.
Proof.
  split; [apply recTX_absorb|]. split; [rewrite wvx_snoc; cbn [dvx dv]; lia|]. rewrite clsx_app. cbn. lia.
Qed.

(* odd marker: borrow then absorb; value 4(v-2), one more digit *)
Lemma odd_mark tp ws d0 l0 r: topok tp -> ws <> [] -> allstd ws -> InvX ws d0 -> d0 <> Dm -> nondeg ws d0 ->
  exists ws' N, RecTX l0 tp ws d0 ([0;1;1;1;1;1;1;0;0;0;0] *> r) -->* RecTX (l0 <* [1]^^N) tp ws' D0 r /\
    InvX ws' D0 /\ length ws' = S (length ws) /\
    wvx (ws' ++ [Sd D0]) = (4 * (wvx (ws ++ [Sd d0]) - 2))%Z /\ N + clsx (ws' ++ [Sd D0]) = clsx (ws ++ [Sd d0]) + 11.
Proof.
  intros Htp Hne Hst HI Hd0 Hnd.
  destruct (borx_exists tp ws d0 Htp Hne Hst HI Hd0 Hnd) as [w1 [d1 [N [HB [HI1 [L1 [V1 C1]]]]]]].
  exists (w1 ++ [Sd d1]), N. split.
  { follow (borx_sound tp ws d0 w1 d1 ([1]^^N) l0 r HB Htp). apply recTX_absorb. }
  split; [exact HI1|]. split; [rewrite length_app, L1; cbn; lia|].
  split; [rewrite wvx_snoc, V1; cbn [dvx dv]; lia|].
  rewrite (clsx_app (w1 ++ [Sd d1]) [Sd D0]). cbn [clsx clx Rlx Rl length]. lia.
Qed.
End MarkX.
Print Assumptions MarkX.odd_mark.
