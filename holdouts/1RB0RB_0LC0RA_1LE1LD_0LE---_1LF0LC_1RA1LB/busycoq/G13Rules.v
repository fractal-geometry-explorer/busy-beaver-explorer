(* G13 neighbour 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB.  Builds on busycoq BB6
   (ES_v3, ES_v2, Individual62).  Check with check.sh.  Lists after <* are nearest-to-the-head first.

   1. The whole machine in two phases.  Every time the machine is in state C, the cell to its right
      is 0 (C is entered only by B0 and E1, which write 0 and move left): an Arr configuration.
      - A phase (a_01, a_11, a_00, a_10): A/B move right two cells at a time, 01 -> 10 and 11 -> 00,
        until the second cell of a pair is 0; then the machine is in an Arr configuration.
      - C phase, the carry automaton: read leftwards from the head, the left word matches exactly one of
        000, 1100, 11001 (back to the A phase), 10, 0001, 101, 0100, 01001 (Arr again, further left),
        or 11 (c_11: the machine halts).  So the machine halts iff a carry meets 11.
   2. The counter.  At a bounce the tape is top 100, digits, the sea (10)^x, head in A, the marker 00,
      then R.  A digit (k,v) is (10)^k then 1000 / 1100 / 0100 (v = 0/1/2).  In [lc ds] the head of
      the list is the least significant digit.  Kg L x R = L <* (10)^x {A}> 00 R.
      sweep_g  : Kg ds (1+x) R          ->+  Kg (inc ds) x (10 R)
      pop_g    : Kg ((1+k,0)::ds) 0 R   ->+  Kg (inc ds) k (101010 R)
      low2b    : Kg ((2+k,2)::ds) 0 R   ->+  Kg (inc (inc ds)) k (10111010 R)
      transfer : Kg (L <* 1100) 0 ((10)^(1+y) 0inf) ->+ L <* 100 <* (10)^(1+y) {A}> 001 0inf      *)
From BusyCoq Require Import Individual62 ES_v3 ES_v2.
Require Import List String PeanoNat Lia.
Import ListNotations.
Open Scope string.
Definition tm := Eval compute in (TM_from_str "1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB").
Close Scope string.
Open Scope list.
Open Scope sym.

Definition Arr (L R:side) := L <{{C}} 0 >> R.

Lemma right_pass n L R : L {{A}}> [0;1]^^n *> R -[tm]->* L <* [0;1]^^n {{A}}> R.
Proof. es' n & L R. Qed.

Lemma pass_left k L R : Arr (L <* [0;1]^^k) R -[tm]->* Arr L ([1;0]^^k *> R).
Proof.
  unfold Arr. revert R; induction k; intros R; [finish|].
  cbn[lpow]. rewrite Str_app_assoc.
  do 2 step1. follow IHk.
  change (1 >> 0 >> R) with ([1;0] *> R). rewrite <-Str_app_assoc, lpow_shift. finish.
Qed.

Lemma bounce L R : L <* [0;1] {{A}}> [0;0] *> R -[tm]->+ Arr L ([0;1;0] *> R).
Proof. unfold Arr. es. Qed.
Lemma mark L R : Arr (L <* [0;0;1;0]) R -[tm]->+ Arr L ([1;1;1;0] *> R).
Proof. unfold Arr. es. Qed.
Lemma inc0 L R : Arr (L <* [0;0;0;1]) R -[tm]->+ L <* [0;0;1;1] {{A}}> 0 >> R.
Proof. unfold Arr. es. Qed.
Lemma inc1 L R : Arr (L <* [0;0;1;1]) R -[tm]->+ L <* [0;0;1;0] {{A}}> 0 >> R.
Proof. unfold Arr. es. Qed.
Lemma unmark L R : L {{A}}> [0;1;1;1] *> 0 >> R -[tm]->+ L <* [0;0;0;1] {{A}}> 0 >> R.
Proof. es. Qed.
Lemma roll R : Arr (0inf <* [0;0;1]) R -[tm]->+ 0inf <* [0;0;1] {{A}}> [0;1;1;1] *> 0 >> R.
Proof. unfold Arr. es. Qed.

Definition tail (v:nat) : list sym :=
  match v with O => [0;0;0;1] | S O => [0;0;1;1] | _ => [0;0;1;0] end.
(* the counter, low digit first; digit (k,v) is (10)^k followed by 1000, 1100 or 0100 *)
Fixpoint lc (ds:list (nat*nat)) : side :=
  match ds with
  | [] => 0inf <* [0;0;1]
  | (k,v)::r => lc r <* [0;1]^^k <* tail v
  end.
Fixpoint inc (ds:list (nat*nat)) : list (nat*nat) :=
  match ds with
  | [] => [(O,O)]
  | (k,O)::r => (k,S O)::r
  | (k,S O)::r => (k,S (S O))::r
  | (k,_)::r => (k,O)::inc r
  end.

Lemma rot01 k (X:side) : 0 >> [1;0]^^k *> X = [0;1]^^k *> 0 >> X.
Proof.
  induction k; [reflexivity|]. cbn [lpow]. rewrite !Str_app_assoc.
  cbn. rewrite IHk. reflexivity.
Qed.

Lemma carry ds R : Arr (lc ds) R -[tm]->+ lc (inc ds) {{A}}> 0 >> R.
Proof.
  revert R; induction ds as [|[k v] ds IH]; intros R.
  - cbn [lc inc]. eapply progress_trans; [apply roll|]. apply unmark.
  - destruct v as [|[|v]]; cbn [lc inc tail].
    + apply inc0.
    + apply inc1.
    + eapply progress_evstep_trans; [apply mark|].
      eapply evstep_trans; [apply pass_left|].
      eapply evstep_trans; [apply progress_evstep, IH|].
      rewrite rot01.
      eapply evstep_trans; [apply right_pass|].
      apply progress_evstep, unmark.
Qed.

(* the head at the marker: counter, sea (10)^x, marker 00, sea (10)^y, blank *)
Definition K (L:side) x y := L <* [0;1]^^x {{A}}> [0;0] *> [1;0]^^y *> 0inf.

Theorem sweep ds x y : K (lc ds) (1+x) y -[tm]->+ K (lc (inc ds)) x (1+y).
Proof.
  unfold K. cbn [lpow].
  eapply progress_evstep_trans; [apply bounce|].
  eapply evstep_trans; [apply pass_left|].
  eapply evstep_trans; [apply progress_evstep, carry|].
  rewrite rot01.
  eapply evstep_trans; [apply right_pass|].
  finish.
Qed.

Lemma pop_l L R : L <* [0;1] <* [0;0;0;1] {{A}}> [0;0] *> R -[tm]->+ Arr L (0 >> [1;0;1;0;1;0] *> R).
Proof. unfold Arr. es. Qed.

Theorem pop ds k y : K (lc ((S k,O)::ds)) 0 y -[tm]->+ K (lc (inc ds)) k (3+y).
Proof.
  unfold K. cbn [lc tail lpow].
  eapply progress_evstep_trans; [apply pop_l|].
  eapply evstep_trans; [apply pass_left|].
  eapply evstep_trans; [apply progress_evstep, carry|].
  rewrite rot01.
  eapply evstep_trans; [apply right_pass|].
  finish.
Qed.

Lemma rot10 n (X:side) : 1 >> [0;1]^^n *> X = [1;0]^^n *> 1 >> X.
Proof.
  induction n; [reflexivity|]. cbn [lpow]. rewrite !Str_app_assoc.
  cbn. rewrite IHn. reflexivity.
Qed.
Lemma xs1 L R : L <* [0;0;1;1] {{A}}> [0;0] *> R -[tm]->+ L <* [0;0;0] {{A}}> [0;1;0] *> R.
Proof. es. Qed.
Lemma xend L : L <* [0;1;0;1] {{A}}> 0inf -[tm]->+ L <* [1] {{C}}> [0;0;0;1] *> 0inf.
Proof. es. Qed.
Lemma cpass n L R : L <* [1;0]^^n {{C}}> 0 >> R -[tm]->* L {{C}}> 0 >> [0;1]^^n *> R.
Proof.
  revert R; induction n; intros R; [finish|].
  cbn[lpow]. rewrite Str_app_assoc.
  do 2 step1. follow IHn.
  change (0 >> 1 >> R) with ([0;1] *> R). rewrite <-Str_app_assoc, lpow_shift. finish.
Qed.
Lemma xturn L R : L <* [0;0] {{C}}> 0 >> 0 >> R -[tm]->+ L <* [0;0;1] {{A}}> 0 >> R.
Proof. es. Qed.

Theorem transfer L y :
  K (L <* [0;0;1;1]) 0 (S y) -[tm]->+ L <* [0;0;1] <* [0;1]^^(S y) {{A}}> [0;0;1] *> 0inf.
Proof.
  unfold K. cbn [lpow].
  eapply progress_evstep_trans; [apply xs1|].
  change ([0;1;0] *> ([1;0] ++ [1;0]^^y) *> 0inf) with (0 >> [1;0]^^(S (S y)) *> 0inf).
  rewrite rot01, <-const_unfold.
  eapply evstep_trans; [apply right_pass|].
  change ([0;1]^^(S (S y)) *> [0;0;0] *> L) with ([0;1;0;1] *> [0;1]^^y *> [0;0;0] *> L).
  eapply evstep_trans; [apply progress_evstep, xend|].
  change ([1] *> [0;1]^^y *> [0;0;0] *> L) with (1 >> [0;1]^^y *> 0 >> [0;0] *> L).
  rewrite rot10.
  change (1 >> 0 >> [0;0] *> L) with ([1;0] *> [0;0] *> L).
  rewrite <-Str_app_assoc, lpow_shift.
  change ([1;0] ++ [1;0]^^y) with ([1;0]^^(S y)).
  change ([0;0;0;1] *> 0inf) with (0 >> [0;0;1] *> 0inf).
  eapply evstep_trans; [apply cpass|].
  change ([0;1]^^(S y)) with ([0;1] ++ [0;1]^^y). rewrite Str_app_assoc.
  eapply evstep_trans; [apply progress_evstep, xturn|].
  change (0 >> 1 >> [0;1]^^y *> [0;0;1] *> 0inf) with ([0;1]^^(S y) *> [0;0;1] *> 0inf).
  eapply evstep_trans; [apply (right_pass (S y))|].
  finish.
Qed.

Definition Kg (L:side) x (R:side) := L <* [0;1]^^x {{A}}> [0;0] *> R.
Lemma low2_0 L R : L <* [0;0;1;0] {{A}}> [0;0] *> R -[tm]->+ Arr L (1 >> [1;0;1;0] *> R).
Proof. unfold Arr. es. Qed.
Lemma low2_l L R : L <* [0;1] <* [0;0;1;0] {{A}}> [0;0] *> R -[tm]->+ L <* [1] {{C}}> 0 >> [0;1;1;0;1;0] *> R.
Proof. es. Qed.
Lemma cend L R : L <* [1] {{C}}> 0 >> R -[tm]->+ Arr L (1 >> R).
Proof. unfold Arr. es. Qed.
Lemma low2_arr L k R : L <* [0;1]^^k <* [0;0;1;0] {{A}}> [0;0] *> R -[tm]->+ Arr L (1 >> [0;1]^^k *> [1;0;1;0] *> R).
Proof.
  destruct k as [|n]. { apply low2_0. }
  cbn [lpow]. rewrite Str_app_assoc.
  eapply progress_evstep_trans; [apply low2_l|].
  change ([1] *> [0;1]^^n *> L) with (1 >> [0;1]^^n *> L). rewrite rot10.
  eapply evstep_trans; [apply cpass|].
  eapply evstep_trans; [apply progress_evstep, cend|].
  change ([0;1;1;0;1;0] *> R) with ([0;1] *> [1;0;1;0] *> R).
  rewrite <-(Str_app_assoc ([0;1]^^n)), lpow_shift. cbn [lpow]. constructor.
Qed.
Theorem low2 ds k R : Kg (lc ((k,2)::ds)) 0 R -[tm]->+ lc (inc ds) <* [0;1]^^(S k) {{A}}> [1;0;1;0] *> R.
Proof.
  unfold Kg. cbn [lc tail lpow inc].
  eapply progress_evstep_trans; [apply low2_arr|].
  eapply evstep_trans; [apply progress_evstep, carry|].
  change (0 >> 1 >> [0;1]^^k *> [1;0;1;0] *> R) with ([0;1]^^(S k) *> [1;0;1;0] *> R).
  apply right_pass.
Qed.

Lemma s2 L R : L <* [0;1;0;1;0;1] {{A}}> [1;0;1;0] *> R -[tm]->+ Arr L ([0;1;0;1;1;1;0;1;0] *> R).
Proof. unfold Arr. es. Qed.
Theorem low2b ds k R :
  Kg (lc ((2+k,2)::ds)) 0 R -[tm]->+ Kg (lc (inc (inc ds))) k ([1;0;1;1;1;0;1;0] *> R).
Proof.
  eapply progress_trans; [apply low2|].
  unfold Kg. cbn [lpow]. rewrite !Str_app_assoc.
  change ([0;1] *> [0;1] *> [0;1] *> ?X) with ([0;1;0;1;0;1] *> X).
  eapply progress_evstep_trans; [apply s2|].
  eapply evstep_trans; [apply pass_left|].
  eapply evstep_trans; [apply progress_evstep, carry|].
  rewrite rot01.
  eapply evstep_trans; [apply right_pass|].
  finish.
Qed.

Theorem sweep_g ds x R : Kg (lc ds) (1+x) R -[tm]->+ Kg (lc (inc ds)) x ([1;0] *> R).
Proof.
  unfold Kg. cbn [lpow].
  eapply progress_evstep_trans; [apply bounce|].
  eapply evstep_trans; [apply pass_left|].
  eapply evstep_trans; [apply progress_evstep, carry|].
  rewrite rot01.
  eapply evstep_trans; [apply right_pass|].
  finish.
Qed.
Theorem pop_g ds k R : Kg (lc ((S k,O)::ds)) 0 R -[tm]->+ Kg (lc (inc ds)) k ([1;0;1;0;1;0] *> R).
Proof.
  unfold Kg. cbn [lc tail lpow].
  eapply progress_evstep_trans; [apply pop_l|].
  eapply evstep_trans; [apply pass_left|].
  eapply evstep_trans; [apply progress_evstep, carry|].
  rewrite rot01.
  eapply evstep_trans; [apply right_pass|].
  finish.
Qed.

(* The carry automaton on raw cells: every Arr configuration matches exactly one of these. *)
Lemma c_000 L R : Arr (L <* [0;0;0]) R -[tm]->+ L <* [0;0;1] {{A}}> 0 >> R.
Proof. unfold Arr. es. Qed.
Lemma c_1100 L R : Arr (L <* [0;0;1;1]) R -[tm]->+ L <* [0;0;1;0] {{A}}> 0 >> R.
Proof. unfold Arr. es. Qed.
Lemma c_11001 L R : Arr (L <* [1;0;0;1;1]) R -[tm]->+ L <* [0;1;0;0;0] {{A}}> 0 >> R.
Proof. unfold Arr. es. Qed.
Lemma c_10 L R : Arr (L <* [0;1]) R -[tm]->+ Arr L ([1;0] *> R).
Proof. unfold Arr. es. Qed.
Lemma c_0001 L R : Arr (L <* [1;0;0;0]) R -[tm]->+ Arr (L <* [0;1]) ([1;0] *> R).
Proof. unfold Arr. es. Qed.
Lemma c_101 L R : Arr (L <* [1;0;1]) R -[tm]->+ Arr L ([0;1;0] *> R).
Proof. unfold Arr. es. Qed.
Lemma c_0100 L R : Arr (L <* [0;0;1;0]) R -[tm]->+ Arr L ([1;1;1;0] *> R).
Proof. unfold Arr. es. Qed.
Lemma c_01001 L R : Arr (L <* [1;0;0;1;0]) R -[tm]->+ Arr L ([1;1;0;1;0] *> R).
Proof. unfold Arr. es. Qed.
Lemma c_11 L R : Arr (L <* [1;1]) R -[tm]-> L {{D}}> [1;1;0] *> R /\ halted tm (L {{D}}> [1;1;0] *> R).
Proof. split; [unfold Arr; cbn [Str_app]; apply step_c_spec; reflexivity | reflexivity]. Qed.

(* The A phase: A and B move right two cells at a time, turning 01 into 10 and 11 into 00, until the
   second cell of a pair is 0; then the head turns into the carry automaton (state C, an Arr configuration). *)
Lemma a_01 L R : L {{A}}> [0;1] *> R -[tm]->+ L <* [0;1] {{A}}> R.
Proof. es. Qed.
Lemma a_11 L R : L {{A}}> [1;1] *> R -[tm]->+ L <* [0;0] {{A}}> R.
Proof. es. Qed.
Lemma a_00 L R : L {{A}}> [0;0] *> R -[tm]->+ Arr (L <* [1]) R.
Proof. unfold Arr. es. Qed.
Lemma a_10 L R : L {{A}}> [1;0] *> R -[tm]->+ Arr (L <* [0]) R.
Proof. unfold Arr. es. Qed.

Print Assumptions sweep_g.
Print Assumptions pop_g.
Print Assumptions low2b.
Print Assumptions transfer.
Print Assumptions c_01001.
Print Assumptions c_11.
