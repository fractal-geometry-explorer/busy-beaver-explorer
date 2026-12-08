(* The middle of a lone-top round of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA: marker steps.
   Built on TCGenD (busycoq's translated-counter theory without #428's end hypotheses) and ExhaustD (module Ours).
   Copy into busycoq verify/ next to TCGenD.v and ExhaustD.v (see lone-top/parametric/coq/check_roundend.sh). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.

Module Middle.
Import Ours.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Definition iinc := iinc_sound tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach.
Definition rabs := recT_absorb tm absorb.

(* end of every marker step: one inc from low digit 2, then the marker 1^6 is absorbed *)
Lemma inc_absorb l0 tp ws r: topok tp ->
  RecT l0 tp ws D2 ([0;0;1;1;1;1;1;1] *> r) -->* RecT l0 tp (ws ++ [D3]) D0 r.
Proof.
  intros Htp.
  follow (iinc tp ws D2 ws D3 [] l0 ([1;1;1;1;1;1] *> r) (II_fast tp ws D2 (or_intror eq_refl)) Htp).
  follow (rabs l0 tp ws D3 r). finish.
Qed.
Definition incKQo := incKQ tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1
  exitT fire2 fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0.

(* one marker step: count K (2K zeros) inside the low part ws (Q untouched), ending on low digit 2,
   then 0 0 1^6: one more inc and the absorb. The new low part is ws' ++ [D3] with low digit 0. *)
Lemma marker_step tp Q ws K l0 r: dtop tp -> count3 Q = O -> Inv ws D0 ->
  (3 * (wv (ws ++ [D0]) + Z.of_nat K) < 2 * (4 ^ Z.of_nat (S (length ws)) - 1))%Z ->
  Z.modulo (wv (ws ++ [D0]) + Z.of_nat K) 4 = 2%Z ->
  exists ws' N, RecT l0 tp (Q ++ ws) D0 ([0]^^(2 * K) *> [0;0;1;1;1;1;1;1] *> r) -->*
      RecT (l0 <* [1]^^N) tp ((Q ++ ws') ++ [D3]) D0 r /\
    Inv (ws' ++ [D3]) D0 /\ length ws' = length ws /\ wv (ws' ++ [D2]) = (wv (ws ++ [D0]) + Z.of_nat K)%Z.
Proof.
  intros Hdt HQ HI Hcap Hmod.
  assert (Htp: topok tp) by (destruct Hdt as [-> | ->]; unfold topok; auto).
  destruct (incKQo tp Q Hdt HQ K ws D0 l0 ([0;0;1;1;1;1;1;1] *> r) HI ltac:(discriminate) Hcap)
    as (ws' & d0' & N & Hrun & HI' & Hdm & Hlen & Hwv & _ & _).
  assert (Hd: d0' = D2).
  { rewrite wv_snoc in Hwv. rewrite <- Hwv in Hmod.
    destruct d0'; cbn [dv] in Hmod; try reflexivity; exfalso; [apply Hdm; reflexivity| | | ];
    rewrite Z.add_comm, Z.mul_comm, Z_mod_plus_full in Hmod; cbn in Hmod; discriminate. }
  subst d0'.
  exists ws', N. split; [|split; [apply absorb_inv; exact HI'|split; [exact Hlen|exact Hwv]]].
  follow Hrun. follow (inc_absorb (l0 <* [1]^^N) tp (Q ++ ws') r Htp). finish.
Qed.
End Middle.
Print Assumptions Middle.marker_step.
