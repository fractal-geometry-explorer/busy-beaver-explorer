From Coq Require Import Uint63 PArray ZArith.
Open Scope uint63_scope.
Definition P : int := 4179340454199820289. (* 29*2^57+1 *)
Definition mulmod (a b : int) : int := let (h, l) := mulc a b in snd (diveucl_21 h l P).
Definition addm (a b : int) := let s := a + b in if s <? P then s else s - P.
Definition subm (a b : int) := if b <=? a then a - b else a + P - b.
Fixpoint powm (b : int) (e : nat) : int := match e with O => 1 | S e => mulmod b (powm b e) end.
Fixpoint powp (b : int) (e : positive) : int :=
  match e with xH => b | xO e => let r := powp b e in mulmod r r | xI e => let r := powp b e in mulmod b (mulmod r r) end.
(* inner butterflies of one block: j from 0 to half-1 *)
Fixpoint bfly (f : nat) (t : array int) (i j half : int) (w wm : int) : array int :=
  match f with O => t | S f =>
    let u := t.[i + j] in let v := mulmod w t.[i + j + half] in
    let t := t.[i + j <- addm u v] in let t := t.[i + j + half <- subm u v] in
    bfly f t i (j + 1) half (mulmod w wm) wm end.
Fixpoint blocks (f : nat) (fh : nat) (t : array int) (i len half wm : int) : array int :=
  match f with O => t | S f => blocks f fh (bfly fh t i 0 half 1 wm) (i + len) len half wm end.
(* bit-reversal skipped: cost measured on butterflies only *)
Fixpoint stages (s : nat) (lg : nat) (t : array int) (len : int) (n : nat) : array int :=
  match s with O => t | S s =>
    let half := len >> 1 in
    let wm := powp 3 (Z.to_pos (Z.div (to_Z P - 1) (to_Z len))) in
    let nb := Nat.div n (Z.to_nat (to_Z len)) in
    let t := blocks nb (Z.to_nat (to_Z half)) t 0 len half wm in
    stages s lg t (len << 1) n end.
Definition ntt (lg : nat) := let n := Nat.pow 2 lg in
  let t := make (of_Z (Z.of_nat n)) 7 in let t := t.[5 <- 11] in stages lg lg t 2 n.
Time Eval vm_compute in (ntt 20).[12345].
Time Eval vm_compute in (ntt 22).[12345].
