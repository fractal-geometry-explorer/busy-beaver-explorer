From Coq Require Import Uint63 PArray ZArith.
Open Scope uint63_scope.
(* run f 2^k-ish times via positive recursion *)
Fixpoint piter {A} (f : A -> A) (p : positive) (a : A) : A :=
  match p with
  | xH => f a
  | xO q => piter f q (piter f q a)
  | xI q => f (piter f q (piter f q a))
  end.
Definition P : int := 4611686018427387847. (* < 2^62 placeholder modulus *)
Definition mulmod (a b : int) : int :=
  let (h, l) := mulc a b in snd (diveucl_21 h l P).
(* state: array, index, accumulator *)
Definition step (s : array int * int * int) :=
  let '(t, i, x) := s in
  let j := i land 1048575 in
  let y := t.[j] in
  let z := mulmod (x + y) 1234567891011 in
  (t.[j <- z], i + 1, z).
Definition t0 := make 1048576 3.
Definition run (k : positive) := let '(_, i, x) := piter step k (t0, 0, 5) in (i, x).
Time Eval vm_compute in run 10000000%positive.
Time Eval native_compute in run 10000000%positive.
(* plain add-with-carry style limb op *)
Definition step2 (s : array int * int * int) :=
  let '(t, i, c) := s in
  let j := i land 1048575 in
  let (h, l) := mulc t.[j] 6148914691236517205 in
  let l2 := l + c in
  let c2 := if ltb l2 l then h + 1 else h in
  (t.[j <- l2], i + 1, c2).
Definition run2 (k : positive) := let '(_, i, x) := piter step2 k (t0, 0, 5) in (i, x).
Time Eval vm_compute in run2 10000000%positive.
Time Eval native_compute in run2 10000000%positive.
