From BusyCoq Require Import P93.
Require Import List NArith.
Import P93.M489.
Set Printing Depth 1000000. Set Printing Width 200.
Fixpoint rpl (k:nat) (s:FastState) : bool * N * FastState :=
  match k with
  | O => match stepFast s with Some s' => (true, 1%N, s') | None => (false, 0%N, s) end
  | S k' => match rpl k' s with
            | (true, n1, s1) => match rpl k' s1 with (b, n2, s2) => (b, (n1+n2)%N, s2) end
            | r => r end
  end.
Eval vm_compute in (let '(b,n,s) := rpl 22 initFastC in (b, n, fs_mode s)).
