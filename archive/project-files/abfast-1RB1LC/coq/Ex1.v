(** Soundness of one visit of Check.v: [ex1] is [op]. *)
From Coq Require Import ZArith Lia List Uint63 PArray Bool PeanoNat.
Require Import Check Visits Block Tab.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation "'φ' x" := (Uint63.to_Z x) (at level 0).

Definition nat_of (x : int) : nat := Z.to_nat φ x.

Lemma wB_val : wB = 9223372036854775808.
Proof. reflexivity. Qed.

(** Replace φ of closed ints by their values. *)
Ltac phi_const := repeat match goal with
  | |- context [φ ?c] => let v := eval vm_compute in (φ c) in
       lazymatch v with Z0 => change (φ c) with v | Zpos _ => change (φ c) with v end
  | H : context [φ ?c] |- _ => let v := eval vm_compute in (φ c) in
       lazymatch v with Z0 => change (φ c) with v in H | Zpos _ => change (φ c) with v in H end
  end.

Ltac phi_rw := rewrite ?add_spec, ?sub_spec, ?mul_spec, ?lsl_spec, ?lsr_spec in *.

(** int comparisons as Z comparisons *)
Lemma eqb_Z x y : (x =? y)%uint63 = (φ x =? φ y).
Proof.
  destruct (x =? y)%uint63 eqn:E; symmetry.
  - apply Uint63.eqb_spec in E. subst. apply Z.eqb_refl.
  - apply Z.eqb_neq. intro H. apply to_Z_inj in H. subst. rewrite (proj2 (Uint63.eqb_spec y y) eq_refl) in E. discriminate.
Qed.
Lemma ltb_Z x y : (x <? y)%uint63 = (φ x <? φ y).
Proof. destruct (x <? y)%uint63 eqn:E; symmetry; [apply Z.ltb_lt, ltb_spec, E|apply Z.ltb_ge; rewrite <- Z.nlt_ge, <- ltb_spec, E; discriminate]. Qed.
Lemma leb_Z x y : (x <=? y)%uint63 = (φ x <=? φ y).
Proof. destruct (x <=? y)%uint63 eqn:E; symmetry; [apply Z.leb_le, leb_spec, E|apply Z.leb_gt; rewrite <- Z.nle_gt, <- leb_spec, E; discriminate]. Qed.

Ltac ztests := repeat match goal with
  | |- context [(?x =? ?y)%Z] => destruct (Z.eqb_spec x y)
  | |- context [(?x <? ?y)%Z] => destruct (Z.ltb_spec x y)
  | |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y)
  | |- context [(?x =? ?y)%nat] => destruct (Nat.eqb_spec x y)
  | |- context [(?x <=? ?y)%nat] => destruct (Nat.leb_spec x y)
  end.

Lemma ex1_ok a b : φ a < 2 ^ 58 -> φ b < 2 ^ 58 -> φ b <> 3 ->
  op (nat_of a, nat_of b) = Some (nat_of (fst (ex1 a b)), nat_of (snd (ex1 a b))) /\
  φ (fst (ex1 a b)) + φ (snd (ex1 a b)) <= φ a + φ b + 7.
Proof.
  intros Ha Hb H3. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
  unfold ex1, op, nat_of.
  pose proof (is_even_spec a) as Ev. destruct (is_even a); destruct (Nat.even (Z.to_nat φ a)) eqn:Nv;
  try (apply Nat.even_spec in Nv as [m Hm]);
  try (assert (Nv' : Nat.odd (Z.to_nat φ a) = true) by (rewrite <- Nat.negb_even, Nv; reflexivity);
       apply Nat.odd_spec in Nv' as [m Hm]);
  rewrite ?eqb_Z, ?ltb_Z, ?leb_Z; phi_rw; phi_const; rewrite ?wB_val in *;
  ztests; cbn [fst snd]; phi_rw; phi_const; rewrite ?wB_val in *;
  try (exfalso; lia); split; try (f_equal; f_equal); lia.
Qed.
