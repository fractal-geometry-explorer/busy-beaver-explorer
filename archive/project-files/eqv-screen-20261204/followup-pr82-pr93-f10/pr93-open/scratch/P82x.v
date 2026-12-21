From BusyCoq Require Import P82.
Require Import List NArith.
Import P82.M244.
Fixpoint rpl (k:nat) (s:FastState) : bool * N * FastState :=
  match k with
  | O => match stepFast s with Some s' => (true, 1%N, s') | None => (false, 0%N, s) end
  | S k' => match rpl k' s with
            | (true, n1, s1) => match rpl k' s1 with (b, n2, s2) => (b, (n1+n2)%N, s2) end
            | r => r end
  end.
Eval vm_compute in (let '(b,n,s) := rpl 22 initFastB in (fs_L s, normRTape (fs_R s))).
Print RTape. Print SymWord.
