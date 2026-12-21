From BusyCoq Require Import P82.
Require Import String. Open Scope string_scope.
Set Printing Depth 1000000. Set Printing Width 200.
Require Import List NArith.
Import ListNotations.
Import P82.M244.
Fixpoint rpl (k:nat) (s:FastState) : bool * N * FastState :=
  match k with
  | O => match stepFast s with Some s' => (true, 1%N, s') | None => (false, 0%N, s) end
  | S k' => match rpl k' s with
            | (true, n1, s1) => match rpl k' s1 with (b, n2, s2) => (b, (n1+n2)%N, s2) end
            | r => r end
  end.
Definition res := Eval vm_compute in rpl 22 initFastB.
Eval vm_compute in (let '(b,n,s) := res in (b, n, fs_mode s, length (fs_L s), length (r_raw (fs_R s)), length (d_front (fs_R s)), length (d_back (fs_R s)), length (r_tail (fs_R s)))).
