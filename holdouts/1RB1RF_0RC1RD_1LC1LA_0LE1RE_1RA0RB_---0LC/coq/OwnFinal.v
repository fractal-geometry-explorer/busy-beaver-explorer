From BusyCoq Require Import Individual62.
From L3 Require lin3ybc_final.
From Chk Require Import Own.
Theorem own_never_halts : forall n, Own.run n Own.start <> None.
Proof. exact (transfer lin3ybc_final.never_halts). Qed.
Print Assumptions own_never_halts.
