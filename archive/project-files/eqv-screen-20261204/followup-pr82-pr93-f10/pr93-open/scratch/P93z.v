From BusyCoq Require Import P93.
Require Import String. Open Scope string_scope.
Set Printing Depth 1000000. Set Printing Width 200.
Require Import List NArith.
Import P93.M489.
Definition iterF (m:N) (o:option FastState) : option FastState := N.iter m (fun o => match o with Some s => stepFast s | None => None end) o.
Definition s40k : option FastState := Eval vm_compute in iterF (2452241 - 40000)%N (Some initFastC).
Definition dumpo (o:option FastState) := match o with Some s => Some (fs_L s, normRTape (fs_R s), fs_mode s) | None => None end.
Definition dump (j:N) := dumpo (iterF (40000 - j)%N s40k).
Eval vm_compute in ("J40000", dump 40000).
Eval vm_compute in ("J20000", dump 20000).
Eval vm_compute in ("J12000", dump 12000).
Eval vm_compute in ("J6000", dump 6000).
