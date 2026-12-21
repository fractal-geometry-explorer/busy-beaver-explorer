From BusyCoq Require Import P93.
Require Import String. Open Scope string_scope.
Set Printing Depth 1000000. Set Printing Width 200.
Require Import List NArith.
Import P93.M489.
Definition iterF (m:N) (o:option FastState) : option FastState := N.iter m (fun o => match o with Some s => stepFast s | None => None end) o.
Definition lsum (o:option FastState) := match o with Some s => Some (List.length (fs_L s), firstn 12 (fs_L s), fs_mode s) | None => None end.
Definition s1 := Eval vm_compute in iterF (2452241 - 2000000)%N (Some initFastC).
Eval vm_compute in ("J2000000", lsum s1).
Definition s2 := Eval vm_compute in iterF 1000000%N s1.
Eval vm_compute in ("J1000000", lsum s2).
Definition s3 := Eval vm_compute in iterF 700000%N s2.
Eval vm_compute in ("J300000", lsum s3).
Definition s4 := Eval vm_compute in iterF 200000%N s3.
Eval vm_compute in ("J100000", lsum s4).
Definition s5 := Eval vm_compute in iterF 60000%N s4.
Eval vm_compute in ("J40000", lsum s5).
Definition s6 := Eval vm_compute in iterF 30000%N s5.
Eval vm_compute in ("J10000", lsum s6).
