From BusyCoq Require Import P93.
Require Import String. Open Scope string_scope.
Set Printing Depth 1000000. Set Printing Width 200.
Require Import List NArith.
Import ListNotations.
Import P93.M489.
Definition iterF (m:N) (o:option FastState) : option FastState := N.iter m (fun o => match o with Some s => stepFast s | None => None end) o.
Definition s40k := Eval vm_compute in iterF (2452241 - 40000)%N (Some initFastC).
Fixpoint scan (n:nat) (j:N) (o:option FastState) (acc:list (N*FMode)) : list (N*FMode) :=
  match n with O => acc | S n' =>
    match o with None => acc | Some s =>
      let acc' := if runs_zeros (fs_L s) then (j, fs_mode s)::acc else acc in
      scan n' (j-1)%N (stepFast s) acc' end end.
Definition hits := Eval vm_compute in scan 40000 40000%N s40k [].
Eval vm_compute in ("HITS", firstn 30 hits).
Definition lastJ := Eval vm_compute in match hits with (j,_)::_ => j | [] => 0%N end.
Definition dumpo (o:option FastState) := match o with Some s => Some (fs_L s, normRTape (fs_R s), fs_mode s) | None => None end.
Eval vm_compute in ("JLAST", lastJ).
Eval vm_compute in ("J", dumpo (iterF (40000 - lastJ)%N s40k)).
