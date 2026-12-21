From BusyCoq Require Import OD2.
Require Import List NArith.
Import ListNotations.
Import OD2.MO.
Definition wlen (w:SymWord) : N := match w with
 | SW_raw l => N.of_nat (length l) | SW_D n => 2*n+3 | SW_S n => 2*n+3 | SW_PL n => 2*(n+4)+2*n+6 end.
Fixpoint rlen (xs:Runs) : N := match xs with [] => 0 | (w,k)::t => wlen w * k + rlen t end.
Fixpoint dlen (xs:Digits) : N := match xs with [] => 0 | (n,k)::t => (2*n+3)*k + dlen t end.
Definition tlen (s:FastState) : N := let rt := fs_R s in rlen (fs_L s) + rlen (r_raw rt) + dlen (d_front rt) + dlen (d_back rt) + rlen (r_tail rt).
Fixpoint rpl (k:nat) (s:FastState) : bool * N * FastState :=
  match k with
  | O => match stepFast s with Some s' => (true, 1%N, s') | None => (false, 0%N, s) end
  | S k' => match rpl k' s with
            | (true, n1, s1) => match rpl k' s1 with (b, n2, s2) => (b, (n1+n2)%N, s2) end
            | r => r end
  end.
Definition r16 := Eval vm_compute in rpl 16 initFastB.
Eval vm_compute in (let '(b,n,s) := r16 in (b, n, fs_mode s, N.log2 (tlen s))).
Definition r18 := Eval vm_compute in (let '(b,n,s) := r16 in rpl 17 s).
Eval vm_compute in (let '(b,n,s) := r18 in (b, n, fs_mode s, N.log2 (tlen s))).
Definition r19 := Eval vm_compute in (let '(b,n,s) := r18 in rpl 18 s).
Set Printing Width 100000. Set Printing Depth 1000000.
Fixpoint dumpN (n:nat) (s:FastState) acc := match n with O => rev acc | S n' =>
  if N.ltb 3000 (tlen s) then rev acc else
  match stepFast s with Some s' => dumpN n' s' ((fs_mode s', fs_L s', fs_R s')::acc) | None => rev acc end end.
Eval vm_compute in dumpN 200000 initFastB [].
