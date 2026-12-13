(* Letter laws of 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE.
   Hub: a call enters a right half-tape in A (nothing fixed on its left)
   and returns in C one cell further left.  Letters: binary digit
   000 (0) / 010 (1), doubler 1110, transparent 01110.
   Gear machinery copied from SOC_Long49b.v (module SOC20). *)
From BusyCoq Require Import Individual62 Longitudinal.
Require Import String List PeanoNat Lia.
Open Scope list.

Module BinDbl.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE").
Notation hR := (A,@nil Sym).
Notation hL := (C,@nil Sym).
Notation h := [(hR,hL)].
Notation seg k j := (segRLs tm (h^^k) (h^^j)).
Notation b0 := [0;0;0].
Notation b1 := [0;1;0].
Notation dbl := [1;1;1;0].
Notation tr := [0;1;1;1;0].
Notation z2 := [0;0].
Notation e2 := [0;1].
Open Scope nat.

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

Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=100); vm_compute; reflexivity.
Ltac check_gear :=
  apply gear_one; intros i H;
  repeat (destruct i as [|i]; [first [lia|small]|]; try lia).

Definition bit i := match i with 0 => b0 | _ => b1 end.
Lemma gB : gear h h 2 1 bit. Proof. check_gear. Qed.
Lemma gD : gear h h 1 2 (fun _ => dbl). Proof. check_gear. Qed.
Lemma gR : gear h h 1 1 (fun _ => tr). Proof. check_gear. Qed.

Lemma digit k : seg k (k/2) b0 (bit (k mod 2)).
Proof. pose proof (gB 0 k (k/2) (k mod 2)) as L. rewrite Nat.mul_1_r in L.
  apply L; [lia|apply Nat.mod_upper_bound; lia|]. pose proof (Nat.div_mod k 2). lia. Qed.
Lemma twice k : seg k (k*2) dbl dbl.
Proof. apply (gD 0 k k 0); lia. Qed.
Lemma pass k : seg k k tr tr.
Proof. pose proof (gR 0 k k 0) as L. rewrite Nat.mul_1_r in L. apply L; lia. Qed.
Lemma blank_end : seg 1 0 z2 e2.
Proof. small. Qed.
End BinDbl.
