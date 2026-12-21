From BusyCoq Require Import P93.
Require Import String. Open Scope string_scope.
Set Printing Depth 1000000. Set Printing Width 200.
Require Import List NArith.
Import P93.M489.
Definition iterF (m:N) (o:option FastState) : option FastState := N.iter m (fun o => match o with Some s => stepFast s | None => None end) o.
Definition s3000 : option FastState := Eval vm_compute in iterF (2452241 - 3000)%N (Some initFastC).
Definition dumpo (o:option FastState) := match o with Some s => Some (fs_L s, normRTape (fs_R s), fs_mode s) | None => None end.
Definition dump (j:N) := dumpo (iterF (3000 - j)%N s3000).
Eval vm_compute in ("J3000", dump 3000).
Eval vm_compute in ("J1000", dump 1000).
Eval vm_compute in ("J300", dump 300).
Eval vm_compute in ("J100", dump 100).
Eval vm_compute in ("J30", dump 30).
Eval vm_compute in ("J10", dump 10).
Eval vm_compute in ("J3", dump 3).
Eval vm_compute in ("J1", dump 1).
