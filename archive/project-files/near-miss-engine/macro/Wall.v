From BusyCoq Require Import Individual62.
Require Import List PeanoNat NArith PArith ZifyNat Lia String.
Import ListNotations.
Open Scope list_scope.
Open Scope sym_scope.

Definition tm : TM := TM_from_str "1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF".

Module HU.

Local Infix "/" := Nat.div : nat_scope.
Local Infix "mod" := Nat.modulo (at level 40, no associativity) : nat_scope.

Definition src_tm : TM := Eval compute in (TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB0LF").
Local Notation "c -->* c'" := (c -[ src_tm ]->* c') (at level 40).

Definition ut : TM := Eval compute in (TM_from_str "1RB1RA_1LC0RD_1LD1LB_1LF0LE_0LB0LE_0RA---").
(* src_tm (W) is ut with F merged into E, and with D0 = 1RA where ut has the detour D0 1LF, F0 0RA, A1 1RA. *)
Definition pS (q : Q) : Q := match q with F => E | q => q end.
Definition pSc (c : Q * tape) : Q * tape := let '(q, t) := c in (pS q, t).
Definition HaltsU (c : Q * tape) : Prop := halts ut (pSc c).

Definition permU (q : Q) : Q := match q with E => F | F => E | q => q end.
Lemma perm_U : Perm ut tm permU.
Proof.
  split.
  - intros q s H. destruct q, s; cbv in H |- *; try discriminate; reflexivity.
  - intros q s s' d q' H. destruct q, s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.
Lemma haltsU_iso : halts ut (A;; tape0) -> halts tm c0.
Proof. intros H. exact (perm_halts _ _ _ _ _ perm_U H). Qed.

Lemma u_halts_step c c' : c -[ ut ]-> c' -> halts ut c' -> halts ut c.
Proof.
  intros H [n [ch [Hm Hh]]]. exists (S n), ch. split; [econstructor; eauto | exact Hh].
Qed.
Lemma u_halted_halts c : halted ut c -> halts ut c.
Proof. intros H. exists 0%nat, c. split; [constructor | exact H]. Qed.

Lemma det_step c c' : c -[ src_tm ]-> c' -> HaltsU c' -> HaltsU c.
Proof.
  unfold HaltsU. intros Hs IH.
  inversion Hs as [q0 q1 s0 s1 l0 r0 Ht | q0 q1 s0 s1 l0 r0 Ht]; subst;
  destruct q0, s0; cbv in Ht; inversion Ht; subst; cbn [pSc pS] in IH |- *;
  try (eapply u_halts_step; [ solve [ constructor; reflexivity ] | exact IH ]).
  (* D reading 0 *)
  destruct l0 as [x l'].
  destruct x.
  + eapply u_halts_step; [ eapply step_left; reflexivity |].
    eapply u_halts_step; [ eapply step_right; reflexivity |].
    eapply u_halts_step; [ eapply step_right; reflexivity |].
    exact IH.
  + eapply u_halts_step; [ eapply step_left; reflexivity |].
    apply u_halted_halts. reflexivity.
Qed.

Lemma ev_trans c1 c2 c3 : c1 -->* c2 -> c2 -->* c3 -> c1 -->* c3.
Proof.
  induction 1; eauto.
Qed.

Lemma evstep_halts c c' : c -->* c' -> HaltsU c' -> HaltsU c.
Proof.
  induction 1 as [c | c c1 c2 H1 _ IH]; [auto |].
  intros H2. exact (det_step _ _ H1 (IH H2)).
Qed.

Lemma src_total q s : src_tm (q, s) = None -> False.
Proof. destruct q, s; cbv; discriminate. Qed.

Lemma haltsU_D0 l r : HaltsU (D;; (1 >> l) {{0}} r).
Proof.
  unfold HaltsU; cbn [pSc pS].
  eapply u_halts_step; [ eapply step_left; reflexivity |].
  apply u_halted_halts. reflexivity.
Qed.

(* ========================================================================== *)
(* Section 1: Words, Configurations, and 21 Macro Rules                       *)
(* ========================================================================== *)

Definition D_word (n : nat) : list Sym := [1] ++ [1; 1]^^n ++ [0; 0].
Definition S_word (n : nat) : list Sym := [1] ++ [0; 1]^^(1 + n).
Definition PL_word (n : nat) : list Sym :=
  [1; 0]^^(n + 4) ++ [1; 1]^^n ++ S_word 0 ++ S_word 0.

Definition CfgR (l r : side) := l {{A}}> [0; 1; 0; 0] *> r.
Definition CfgL (l r : side) := l <{{B}} [1] *> r.
Definition CfgJ (l r : side) := l <{{C}} [1; 0; 0] *> r.

Ltac norm_cb :=
  unfold CfgR, CfgL, CfgJ, D_word, S_word, PL_word;
  repeat (rewrite lpow_add || rewrite lpow_mul || rewrite Str_app_assoc);
  simpl_tape; simpl_rotate.
Tactic Notation "nsteps" int_or_var(k) := norm_cb; do k step; norm_cb.
Ltac ffollow H := norm_cb; follow H; norm_cb.
Ltac fsteps := norm_cb; repeat ((try solve [finish]); step); try (simpl_rotate; finish).

Lemma scanR l r n :
  l {{A}}> [0; 1] *> [1; 1]^^n *> r -->*
  l <* [1; 0]^^n {{A}}> [0; 1] *> r.
Proof.
  gen l. induction n; intros l; [finish|]. simpl_tape.
  do 6 step. follow IHn. simpl_rotate. finish.
Qed.

Lemma scanR1 l r n :
  l {{A}}> [0; 1; 1] *> [1; 1]^^n *> r -->*
  l <* [1; 0]^^n {{A}}> [0; 1; 1] *> r.
Proof. cbn. rewrite lpow_shift21e. exact (scanR l (1 >> r) n). Qed.

Lemma scanB l r n :
  l <* [0; 1]^^n <{{B}} r -->* l <{{B}} [1; 1]^^n *> r.
Proof. shift_rule; steps. Qed.

Lemma scanB0 r n :
  (0 >> [1; 0]^^n *> 0inf) <{{B}} r -->* 0inf <{{B}} [1; 1]^^n *> r.
Proof.
  gen r. induction n; intros r; [finish|]. simpl_tape.
  do 2 step. follow IHn. simpl_rotate. finish.
Qed.

Ltac fscanB := norm_cb; (follow scanB || follow scanB0); norm_cb.

Lemma scanC l r n :
  l <* [1; 0]^^n <{{C}} r -->* l <{{C}} [1; 1]^^n *> r.
Proof. shift_rule; steps. Qed.

Lemma scanPair l r n :
  l {{A}}> [0; 1] *> [0; 1; 0; 1]^^n *> r -->*
  l <* [1; 1; 0; 1]^^n {{A}}> [0; 1] *> r.
Proof.
  gen l. induction n; intros l; [finish|]. simpl_tape.
  do 4 step. follow IHn. simpl_rotate. finish.
Qed.

Lemma ones l r n : l {{A}}> [1]^^n *> r -->* l <* [1]^^n {{A}}> r.
Proof. shift_rule; steps. Qed.

Lemma ones2 l r n : l {{A}}> [1; 1]^^n *> r -->* l <* [1; 1]^^n {{A}}> r.
Proof. shift_rule; steps. Qed.

Lemma ones2_1 l r n : l {{A}}> 1 >> [1; 1]^^n *> r -->* l <* [1; 1]^^n {{A}}> 1 >> r.
Proof.
  gen l. induction n; intros l; [finish|]. simpl_tape.
  do 2 step. follow IHn. simpl_rotate. finish.
Qed.

Ltac fones2 := norm_cb; (follow ones2_1 || follow ones2); norm_cb.

Lemma rule_right l r n : CfgR l (D_word n *> r) -->* CfgR (l <* S_word n) r.
Proof. nsteps 3; ffollow scanR; finish. Qed.

Lemma rule_left l r n : CfgL (l <* S_word n) r -->* CfgL l (D_word n *> r).
Proof. nsteps 5; fscanB; finish. Qed.

Lemma rule_blank l r : CfgR l ([0; 0; 0] *> r) -->* CfgL l (D_word 0 *> D_word 0 *> r).
Proof. norm_cb; steps. Qed.

Lemma rule_even l r n : CfgR l ([1; 1]^^(1 + n) *> [0; 0] *> r) -->*
  CfgL l (D_word (1 + n) *> [1; 0] *> r).
Proof. nsteps 3; ffollow scanR1; nsteps 16; fscanB; finish. Qed.

Lemma rule_restart l r b : CfgL (l <* [1; 1; 1] <* [1; 0]^^(1 + b)) r -->*
  CfgR (l <* [1; 0]^^(1 + b)) r.
Proof.
  replace (l <* [1; 1; 1] <* [1; 0]^^(1 + b)) with (l <* [1; 1] <* S_word b)
    by (unfold S_word; simpl_rotate; reflexivity).
  follow rule_left. nsteps 5; ffollow scanR; finish.
Qed.

Lemma rule_overflow2 r b : CfgL (0inf <* [1; 1] <* [1; 0]^^(1 + b)) r -->*
  CfgR (0inf <* [1; 1]^^(1 + b) <* [1; 0]^^2) ([1] *> r).
Proof.
  nsteps 5; fscanB; nsteps 16; ffollow scanR1;
  nsteps 16; fscanB; nsteps 9; fones2; fsteps.
Qed.

Lemma rule_overflow1 r b n : CfgL (0inf <* [1] <* [1; 0]^^(1 + b)) (D_word n *> r) -->*
  CfgR (0inf <* [1; 1]^^b <* [1; 0]^^(n + 2)) ([1; 0] *> r).
Proof.
  nsteps 5; fscanB; nsteps 7; fones2;
  nsteps 8; ffollow scanR1; nsteps 16; fscanB;
  nsteps 11; ffollow scanR; finish.
Qed.

Lemma rule_collision l r : CfgL (l <* [0; 0; 1; 1; 0; 1]) r -->* CfgJ l ([1; 1; 1; 1] *> r).
Proof. norm_cb; steps. Qed.

Lemma rule_leftJ l r n : CfgJ (l <* S_word n) r -->* CfgL l (D_word (1 + n) *> r).
Proof. nsteps 3; fscanB; finish. Qed.

Lemma rule_turnB l r n : CfgL (l <* [1; 1]) (D_word n *> r) -->*
  CfgR (l <* [1; 0]^^(1 + n)) r.
Proof. nsteps 5; ffollow scanR; finish. Qed.

Lemma rule_turnJ l r b : CfgJ (l <* [1; 1; 1] <* [1; 0]^^b) r -->*
  CfgR (l <* [1; 0]^^(1 + b)) r.
Proof. nsteps 1; fscanB; nsteps 5; ffollow scanR; finish. Qed.

Lemma rule_finishP l r b : CfgL (l <* S_word 0 <* [0; 1] <* [1; 0]^^(1 + b)) r -->*
  CfgJ l (D_word (1 + b) *> r).
Proof. nsteps 4; ffollow scanC; fsteps. Qed.

Lemma rule_defect0 l r m : CfgR l ([1; 0] *> D_word 0 *> [1] *> [1; 1]^^m *> [0] *> r) -->*
  CfgJ l ([1; 1; 1; 1] *> D_word m *> [1] *> r).
Proof. nsteps 15; ffollow scanR1; nsteps 15; ffollow scanC; fsteps. Qed.

Lemma rule_defect1 l r m : CfgR l ([1; 0] *> D_word 1 *> [1] *> [1; 1]^^m *> [0] *> r) -->*
  CfgL l (D_word 0 *> D_word 0 *> D_word (1 + m) *> [1] *> r).
Proof. nsteps 17; ffollow scanR1; nsteps 16; fscanB; fsteps. Qed.

Lemma rule_defect2 l r n m : CfgR l ([1; 0] *> D_word (2 + n) *> [1] *> [1; 1]^^m *> [0] *> r) -->*
  CfgR (l <* S_word 0 <* S_word 0 <* [1; 1]^^n <* [1; 0]^^(2 + m)) ([1] *> r).
Proof.
  nsteps 11; fones2; nsteps 8; ffollow scanR1;
  nsteps 16; fscanB; nsteps 11; ffollow scanR; finish.
Qed.

Lemma rule_defect_blank0 l r : CfgR l ([1; 0] *> D_word 0 *> [0; 0] *> r) -->*
  CfgR (l <* S_word 0 <* [1; 0; 0; 1]) r.
Proof. norm_cb; steps. Qed.

Lemma rule_defect_blankS l r n : CfgR l ([1; 0] *> D_word (1 + n) *> [0; 0] *> r) -->*
  CfgR (l <* S_word 0 <* S_word 0 <* [1] <* [1; 1]^^n <* [1; 0]) r.
Proof. nsteps 9; fones2; fsteps. Qed.

Lemma rule_paired l r k n : CfgR l ([1; 0]^^(k * 2) *> D_word n *> r) -->*
  CfgR (l <* S_word 0 <* [1; 1; 0; 1]^^k <* [1; 0]^^n) r.
Proof. nsteps 3; ffollow scanPair; ffollow scanR; finish. Qed.

Lemma rule_emptyR l : CfgR l 0inf -->* CfgL l (D_word 0 *> D_word 0 *> 0inf).
Proof. norm_cb; steps. Qed.

Lemma rule_collide l r : CfgR l ([1; 0] *> D_word 0 *> D_word 0 *> r) -->*
  CfgJ l (D_word 2 *> [1; 0] *> r).
Proof. norm_cb; steps. Qed.

Lemma rule_pairR l r n : CfgR l ([1; 0] *> D_word (2 + n) *> D_word (2 + n) *> r) -->*
  CfgR (l <* PL_word n) ([1; 0] *> r).
Proof.
  nsteps 11; fones2; nsteps 20; ffollow scanR1;
  nsteps 20; fscanB; nsteps 23; ffollow scanR; finish.
Qed.


Ltac auto_rule := repeat (norm_cb; first [ solve [finish] | follow scanR | follow scanR1 | follow scanB | follow scanB0 | follow scanC | follow ones2_1 | follow ones2 | follow scanPair | step ]).

Lemma rule_wall1 r a : CfgL (0inf <* [1]) (D_word a *> r) -->*
  CfgL (0inf <* [1; 0]^^(a + 3)) ([1; 0] *> r).
Proof. auto_rule. Qed.

Lemma rule_wall0 r a b : CfgL 0inf (D_word a *> [1] *> [1; 1]^^b *> [0] *> r) -->*
  CfgL (0inf <* [1; 0] <* [1; 1]^^(a + 1) <* [1; 0]^^(b + 2)) ([1] *> r).
Proof. auto_rule. Qed.
End HU.
