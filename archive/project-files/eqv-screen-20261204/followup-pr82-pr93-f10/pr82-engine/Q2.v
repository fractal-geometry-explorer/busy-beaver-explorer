From BusyCoq Require Import P82.
Require Import String. Open Scope string_scope.
Set Printing Depth 1000000. Set Printing Width 250.
Require Import List NArith.
Import ListNotations.
Import P82.M244.
Definition iterF (m:N) (o:option FastState) : option FastState := N.iter m (fun o => match o with Some s => stepFast s | None => None end) o.
Definition K := 5000%N.
Definition sK := Eval vm_compute in iterF (2160350 - K)%N (Some initFastB).
Fixpoint scan (n:nat) (j:N) (o:option FastState) (acc:list (N*FMode*nat*bool)) :=
  match n with O => acc | S n' =>
    match o with None => acc | Some s =>
      scan n' (j-1)%N (stepFast s) ((j, fs_mode s, length (fs_L s), runs_zeros (fs_L s))::acc) end end.
Definition hits := Eval vm_compute in scan 5001 K sK [].
Eval vm_compute in ("LAST", firstn 80 hits).
Eval vm_compute in ("ZEROS", firstn 20 (filter (fun x => match x with (_,_,_,b) => b end) hits)).
Definition dumpo (o:option FastState) := match o with Some s => Some (fs_L s, normRTape (fs_R s), fs_mode s) | None => None end.
Eval vm_compute in ("HALT", dumpo (iterF K sK)).
