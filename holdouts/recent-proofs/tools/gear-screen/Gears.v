(* Gears: digit-like words under repeated side calls (segRLs), shared from SOC_Long49b.v.
   A gear has n phase words w 0 .. w (n-1); one u-call moves it one phase,
   and a full turn passes b v-calls on to the right. *)
From BusyCoq Require Import Individual62 Longitudinal.
Require Import List PeanoNat Lia.
Local Open Scope list.
Local Open Scope nat.

Definition pair_digit n (w z:nat -> list Sym) i := w (i mod n) ++ z (i/n).

Section Gears.
Context {tm:TM}.

Definition gear u v n b (w:nat -> list Sym) :=
  forall i p q j, i<n -> j<n -> i+p=j+q*n ->
    segRLs tm (u^^p) (v^^(q*b)) (w i) (w j).

Lemma gear_one u v n b w :
  (forall i, i<n -> if Nat.eqb (S i) n then segRLs tm u (v^^b) (w i) (w 0)
                     else segRLs tm u [] (w i) (w (S i))) ->
  gear u v n b w.
Proof.
  intros step i p. revert i. induction p; intros i q j H K E.
  - destruct q; [replace i with j by lia; constructor|nia].
  - specialize (step i H). destruct (Nat.eqb_spec (S i) n).
    + destruct q; [nia|]. rewrite Nat.mul_succ_l, Nat.add_comm, lpow_add.
      eapply segRLs_trans; [exact step|]. apply IHp; nia.
    + apply (segRLs_trans step). apply IHp; lia.
Qed.

(* A digit (b=1) in front of a gear makes a mixed-radix gear. *)
Lemma gear_pair u v r n m b w z :
  gear u v n 1 w -> gear v r m b z ->
  gear u r (n*m) b (pair_digit n w z).
Proof.
  intros W Z i p q j H K E.
  assert (n<>0) by nia.
  pose proof (Nat.div_mod i n ltac:(lia)). pose proof (Nat.div_mod j n ltac:(lia)).
  pose proof (Nat.mod_upper_bound i n ltac:(lia)).
  pose proof (Nat.mod_upper_bound j n ltac:(lia)).
  assert (T:i/n<=j/n+q*m).
  { rewrite <- Nat.div_add by lia. apply Nat.Div0.div_le_mono; nia. }
  eapply segRLs_concat.
  - eapply W with (q:=j/n+q*m-i/n); nia.
  - rewrite Nat.mul_1_r. apply Z; nia.
Qed.

Lemma turns u v n b w i p : gear u v n b w -> i<n ->
  segRLs tm (u^^p) (v^^((i+p)/n*b)) (w i) (w ((i+p) mod n)).
Proof.
  intros G H. apply G; [lia|apply Nat.mod_upper_bound; lia|].
  pose proof (Nat.div_mod (i+p) n ltac:(lia)). lia.
Qed.

(* One-phase gears: a letter that passes b calls for each call (b=2: a doubler). *)
Lemma fixed u v b x k : gear u v 1 b (fun _ => x) -> segRLs tm (u^^k) (v^^(k*b)) x x.
Proof. intros G. apply (G 0 k k 0); lia. Qed.

(* k calls on a digit in phase 0 pass k/n calls. *)
Lemma digit u v n w k : gear u v n 1 w -> 0<n ->
  segRLs tm (u^^k) (v^^(k/n)) (w 0) (w (k mod n)).
Proof. intros G H. pose proof (turns _ _ _ _ _ 0 k G H) as L. rewrite Nat.mul_1_r in L. exact L. Qed.
End Gears.

Ltac gear_small := apply BoundedConfig.segRLs_c_spec with (T:=100); vm_compute; reflexivity.
(* Check every phase step of a gear by bounded simulation. *)
Ltac check_gear :=
  apply gear_one; intros i H;
  repeat (destruct i as [|i]; [first [lia|gear_small]|]; try lia).
