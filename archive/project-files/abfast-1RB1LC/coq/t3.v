(** Soundness of a block of Check.v. *)
From Coq Require Import ZArith Lia List Uint63 PArray Bool PeanoNat.
Require Import Check Visits Block Tab Arith.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation "'φ' x" := (Uint63.to_Z x) (at level 0).
Opaque TP.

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
Proof.
  intros Hsh Hst C bt. unfold chunk in C.
  remember (TP.[(st << 12) + (Q >> sh) land 4095]) as v eqn:Hv.
  injection C as <- <- <-.
  assert (Hbt : φ ((Q >> sh) land 4095) = bt) by (rewrite land_4095, lsr_spec; reflexivity).
  assert (Hbt' : 0 <= bt < 4096) by (unfold bt; apply Z.mod_pos_bound; lia).
  set (k := φ st * 4096 + bt).
  assert (Hk : φ ((st << 12) + (Q >> sh) land 4095) = k).
  { rewrite phi_add_small, lsl_spec, Hbt; change φ 12 with 12; change (2 ^ 12) with 4096;
    rewrite ?Z.mod_small; unfold k; change wB with (2 ^ 63); lia. }
  assert (Hk' : 0 <= k < 16384) by (unfold k; lia).
  pose proof (TP_spec k Hk') as T. unfold ent_ok in T.
  replace (k / 4096) with (φ st) in T by (unfold k; lia).
  replace (k mod 4096) with bt in T by (unfold k; lia).
  rewrite <- Hk, of_to_Z in T.
  replace (φ st mod 2) with (Ai mod 2) in T by lia.
  replace (φ st / 2) with ((Ai + Bi) mod 2) in T by lia.
  pose proof (chunk_inv (bits12 bt) Ai Bi) as CI.
  destruct (zfold (bits12 bt) (Ai mod 2) ((Ai + Bi) mod 2)) as [[[q ds] ap] sp].
  repeat (apply andb_prop in T as [T ?]).
Admitted.
