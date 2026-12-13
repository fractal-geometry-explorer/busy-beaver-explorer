(* Letter laws of one BB(6) table started from three states:
     1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC   (start A)
     1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD   (= this table from E, renamed)
     1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE   (= this table from D, renamed)
   Hub: a call enters a right half-tape in A with 1 on its left and
   returns in B, leaving 0 there.  The right half-tape is a word over
   a transparent letter 1100, a doubler 110110, a ternary digit
   (0110, 0010, 1110) and a two-phase letter (00110, 11110).
   Gear machinery copied from SOC_Long49b.v (module SOC20). *)
From BusyCoq Require Import Individual62 Longitudinal.
Require Import String List PeanoNat Lia.
Open Scope list.

Module Tern.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC").
Notation hR := (A,<[1]).
Notation hL := (B,[0]).
Notation h := [(hR,hL)].
Notation seg k j := (segRLs tm (h^^k) (h^^j)).
Notation t0 := [0;1;1;0]. Notation t1 := [0;0;1;0]. Notation t2 := [1;1;1;0].
Notation p0 := [0;0;1;1;0]. Notation p1 := [1;1;1;1;0].
Notation dbl := [1;1;0;1;1;0].
Notation tr := [1;1;0;0].
Notation z2 := [0;0].
Notation o2 := [1;1].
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

Lemma turns u v n b w i p : gear u v n b w -> i<n ->
  segRLs tm (u^^p) (v^^((i+p)/n*b)) (w i) (w ((i+p) mod n)).
Proof.
  intros G H. apply G; [lia|apply Nat.mod_upper_bound; lia|].
  pose proof (Nat.div_mod (i+p) n ltac:(lia)). lia.
Qed.

Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=100); vm_compute; reflexivity.
Ltac check_gear :=
  apply gear_one; intros i H;
  repeat (destruct i as [|i]; [first [lia|small]|]; try lia).

(* the ternary digit: value 0 = 0110, 1 = 0010, 2 = 1110; the carry passes one call *)
Definition tern i := match i with 0 => t0 | 1 => t1 | _ => t2 end.
(* the two-phase letter: 00110 -> 11110 -> 00110, passing two calls at the wrap *)
Definition pair2 i := match i with 0 => p0 | _ => p1 end.

Lemma gT : gear h h 3 1 tern. Proof. check_gear. Qed.
Lemma gP : gear h h 2 2 pair2. Proof. check_gear. Qed.
Lemma gD : gear h h 1 2 (fun _ => dbl). Proof. check_gear. Qed.
Lemma gR : gear h h 1 1 (fun _ => tr). Proof. check_gear. Qed.

(* Laws for k calls. *)
Lemma digit3 i k : i<3 -> seg k ((i+k)/3) (tern i) (tern ((i+k) mod 3)).
Proof. intros H. pose proof (turns _ _ _ _ _ i k gT H) as L. rewrite Nat.mul_1_r in L. exact L. Qed.
Lemma twice k : seg k (k*2) dbl dbl.
Proof. apply (gD 0 k k 0); lia. Qed.
Lemma pass k : seg k k tr tr.
Proof. pose proof (gR 0 k k 0) as L. rewrite Nat.mul_1_r in L. apply L; lia. Qed.
Lemma half k : seg k (k/2*2) (pair2 0) (pair2 (k mod 2)).
Proof. exact (turns _ _ _ _ _ 0 k gP ltac:(lia)). Qed.

(* The right end: a call on blank tape writes 11 and passes nothing. *)
Lemma blank_end : seg 1 0 z2 o2.
Proof. small. Qed.
End Tern.
