From BusyCoq Require Import M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.
From Coq Require Import NArith List.
Import ListNotations.
Import M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.Internal.
Local Open Scope N_scope.
Definition sstep (x : N * option TowerSymState * option N) :=
  match x with
  | (n, Some st, None) => if checkEntryInvM5StateStrict st then (n, Some st, Some n) else (n+1, stepTowerSym 350 0 st, None)
  | _ => x
  end.
Definition res (st : TowerSymState) (k : positive) :=
  let '(n, s, f) := Pos.iter sstep (0, Some st, None) k in (n, f, match s with Some s => Some (ts_done s, length (ts_v s)) | None => None end).
Time Eval vm_compute in res mkEntryStart 300000.
Definition startB := mkTowerSymState true [SVZ0] false DTEmpty 0 MCEmpty false.
Time Eval vm_compute in res startB 3000000.
