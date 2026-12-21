From BusyCoq Require Import P82.
Require Import String. Open Scope string_scope.
Set Printing Depth 1000000. Set Printing Width 200.
Require Import List NArith.
Import P82.M244.
Definition runN (m:N) : option FastState := N.iter m (fun o => match o with Some s => stepFast s | None => None end) (Some initFastB).
Definition dump (m:N) := match runN m with Some s => Some (fs_L s, normRTape (fs_R s), fs_mode s) | None => None end.
Eval vm_compute in ("J1", dump (2160350 - 1)%N).
Eval vm_compute in ("J3", dump (2160350 - 3)%N).
Eval vm_compute in ("J10", dump (2160350 - 10)%N).
Eval vm_compute in ("J30", dump (2160350 - 30)%N).
Eval vm_compute in ("J100", dump (2160350 - 100)%N).
Eval vm_compute in ("J300", dump (2160350 - 300)%N).
Eval vm_compute in ("J1000", dump (2160350 - 1000)%N).
Eval vm_compute in ("J3000", dump (2160350 - 3000)%N).
