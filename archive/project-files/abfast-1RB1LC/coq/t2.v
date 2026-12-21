(** Soundness of a block of Check.v. *)
From Coq Require Import ZArith Lia List Uint63 PArray Bool PeanoNat.
Require Import Check Visits Block Tab Arith.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation "'φ' x" := (Uint63.to_Z x) (at level 0).
Lemma chunk_spec Q sh st off E st' off' E' Ai Bi :
  φ sh <= 62 -> φ st = Ai mod 2 + 2 * ((Ai + Bi) mod 2) ->
  chunk TP Q sh st off E = (st', off', E') ->
  let bt := (φ Q / 2 ^ φ sh) mod 4096 in
  exists q ds,
    (let '(A, B) := drun (bits12 bt) (Ai, Bi) in
     B - A = 4096 * (Bi - Ai) - (Ai + Bi) * (2 * bt - 4095) + q /\ A + B = Ai + Bi + ds /\
     φ st' = A mod 2 + 2 * ((A + B) mod 2)) /\
    - 2 ^ 20 < q < 2 ^ 20 /\ 0 <= ds <= 48 /\
    cg φ off' (φ off + ds) /\ cg φ E' (φ E + (φ off * (2 * bt - 4095) - q) * 2 ^ φ sh).
Proof. idtac "in". Admitted.
