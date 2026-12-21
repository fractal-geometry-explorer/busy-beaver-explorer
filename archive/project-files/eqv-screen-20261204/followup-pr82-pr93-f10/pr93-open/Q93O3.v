From BusyCoq Require Import Individual62 OD3.
Require Import List NArith.
Import ListNotations.
Import OD3.MO3.
Fixpoint dlen (xs:Digits) : N := match xs with [] => 0 | (n,k)::t => (2*n+3)*k + dlen t end.
Definition wlen (w:SymWord) : N := match w with
 | SW_raw l => N.of_nat (length l) | SW_D n => 2*n+3 | SW_S n => 2*n+3 | SW_PL n => 2*(n+4)+2*n+6
 | SW_DEF a k => 2*a+k+5 | SW_DF ds => dlen ds | SW_DB ds => dlen ds end.
Fixpoint rlen (xs:Runs) : N := match xs with [] => 0 | (w,k)::t => wlen w * k + rlen t end.
Definition tlen (s:FastState) : N := let rt := fs_R s in rlen (fs_L s) + rlen (r_raw rt) + dlen (d_front rt) + dlen (d_back rt) + rlen (r_tail rt).
Fixpoint rpl (k:nat) (s:FastState) : bool * N * FastState :=
  match k with
  | O => match stepFast s with Some s' => (true, 1%N, s') | None => (false, 0%N, s) end
  | S k' => match rpl k' s with
            | (true, n1, s1) => match rpl k' s1 with (b, n2, s2) => (b, (n1+n2)%N, s2) end
            | r => r end
  end.
Definition SH (x : bool * N * FastState) := let '(b,n,s) := x in (b, n, fs_mode s, N.log2 (tlen s)).
Definition init93 : FastState := MkFastState [] (MkRTape [] [] [] []) (RAW B R).
Definition initH : FastState := MkFastState [] (MkRTape [] [] [] []) (RAW C R).
Definition r16 := Eval vm_compute in rpl 16 init93.
Eval vm_compute in SH r16.
Definition r17 := Eval vm_compute in (let '(b,n,s) := r16 in rpl 16 s).
Eval vm_compute in SH r17.
Definition r18 := Eval vm_compute in (let '(b,n,s) := r17 in rpl 17 s).
Eval vm_compute in SH r18.
Definition r19 := Eval vm_compute in (let '(b,n,s) := r18 in rpl 18 s).
Eval vm_compute in SH r19.
Definition r20 := Eval vm_compute in (let '(b,n,s) := r19 in rpl 19 s).
Eval vm_compute in SH r20.
Definition r21 := Eval vm_compute in (let '(b,n,s) := r20 in rpl 20 s).
Eval vm_compute in SH r21.
Definition r22 := Eval vm_compute in (let '(b,n,s) := r21 in rpl 21 s).
Eval vm_compute in SH r22.
Definition r23 := Eval vm_compute in (let '(b,n,s) := r22 in rpl 22 s).
Eval vm_compute in SH r23.
