From BusyCoq Require Import P82.
Require Import String. Open Scope string_scope.
Set Printing Depth 1000000. Set Printing Width 250.
Require Import List NArith.
Import ListNotations.
Import P82.M244.
Definition iterF (m:N) (o:option FastState) : option FastState := N.iter m (fun o => match o with Some s => stepFast s | None => None end) o.
Definition wlen (w:SymWord) : N := match w with
 | SW_raw l => N.of_nat (length l) | SW_D n => 2*n+3 | SW_S n => 2*n+3 | SW_PL n => 2*(n+4)+2*n+6 end.
Fixpoint rlen (xs:Runs) : N := match xs with [] => 0 | (w,k)::t => wlen w * k + rlen t end.
Fixpoint dlen (xs:Digits) : N := match xs with [] => 0 | (n,k)::t => (2*n+3)*k + dlen t end.
Definition K := 5000%N.
Definition sK := Eval vm_compute in iterF (2160350 - K)%N (Some initFastB).
Definition rsig (rt:RTape) := (rlen (r_raw rt), length (d_front rt), match d_front rt with [] => (0,0)%N | x::_ => x end, length (d_back rt), rlen (r_tail rt)).
Fixpoint scan (n:nat) (j:N) (o:option FastState) acc :=
  match n with O => acc | S n' =>
    match o with None => acc | Some s =>
      let rt := normRTape (fs_R s) in
      scan n' (j-1)%N (stepFast s) ((j, fs_mode s, rlen (fs_L s), rsig rt)::acc) end end.
Definition hits := Eval vm_compute in scan 5001 K sK [].
Eval vm_compute in ("ALL", hits).
