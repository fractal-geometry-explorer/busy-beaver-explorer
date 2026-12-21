From Coq Require Import Lists.List PArith NArith.
From BusyCoq Require Import Individual62 H172044Sim H172044Run.
Definition summ (r : rr) := match r with RHalt => (O, O, true) | RNext c => (length (fr c), length (bk c), dir c) end.
Time Eval vm_compute in summ (run 4000000 start).
Time Eval vm_compute in summ (run 33554432 start).
