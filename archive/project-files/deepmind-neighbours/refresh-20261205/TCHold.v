From BusyCoq Require Import Individual62 ES_v3 TCGen.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Set Warnings "-abstract-large-number".
Module H7846.
Definition tm := Eval compute in (TM_from_str "1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA").
Notation Y0 := [0;1;1;1;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;0;0;1;1;1;1;1;1;1].
Notation Y1 := [0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;0;0;1;1;1;1;1;1;1].
Notation Y2 := [0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;0;0;1;1;1;1;1;1;1].
Notation Y3 := [0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1].
Notation YR := [1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;1].
Goal ~halts tm c0.
Proof.
  apply (nonhalt_of_base tm A [0;1;1;1] 6 [D2;D0;D2;D0;D2;D2] D0 Y0 YR [Y1;Y2;Y3])
    with (W := [D0;D2;D0;D2;D0;Dm;D1;D0;D0;D2;D0;D2;D0;D2;D2]) (d := D0) (N := 108059) (R := 107991).
  all: try solve [fact | rule].
  (* goals left: exhaust, mchain, the base case *)
  2: { cbn [mchain]. repeat split; intros; es' & l r. }
  (* exhaust fails: D reads 0 with 0000 on its right and the holdout's D0 = 0RA writes 0 where 1RA writes 1 *)
  1: assert_fails (solve [rule]).
  Show.


Abort.
End H7846.

Module Sibling.
Definition tm := Eval compute in (TM_from_str "1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA").
Notation Y0 := [0;1;1;1;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;0;0;1;1;1;1;1;1;1].
Notation Y1 := [0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;0;0;1;1;1;1;1;1;1].
Notation Y2 := [0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;0;0;1;1;1;1;1;1;1].
Notation Y3 := [0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1].
Notation YR := [1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;1].
Goal ~halts tm c0.
Proof.
  apply (nonhalt_of_base tm A [0;1;1;1] 6 [D2;D0;D2;D0;D2;D2] D0 Y0 YR [Y1;Y2;Y3])
    with (W := [D0;D2;D0;D2;D0;Dm;D1;D0;D0;D2;D0;D2;D0;D2;D2]) (d := D0) (N := 108059) (R := 107991).
  all: try solve [fact | rule].
  (* goals left: exhaust, mchain, the base case *)
  2: { cbn [mchain]. repeat split; intros; es' & l r. }
  (* exhaust fails: D reads 0 with 0000 on its right and the holdout's D0 = 0RA writes 0 where 1RA writes 1 *)
  1: assert_fails (solve [rule]).
  Show.


Abort.
End Sibling.
