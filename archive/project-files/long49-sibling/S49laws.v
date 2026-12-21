From BusyCoq Require Import Individual62 Longitudinal DivModCases.
Require Import String List PeanoNat Lia.
Open Scope list.
Module S49.
Definition tm := Eval compute in (TM_from_str "1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---").
Notation hR := (B,<[0;1]).
Notation hL := (C,[1;0]).
Notation h := [(hR,hL)].
Notation bp := [1;0].
Notation bq := [0;1;0].
Notation t := [1;0;1;0].
Notation a0 := [0;1;0;0;1;0;1;0].
Notation run k := (sideRLs tm (h^^k)).
Notation seg k j := (segRLs tm (h^^k) (h^^j)).
Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=200); vm_compute; reflexivity.
Lemma flows a b k i j p q u v :
  p=k*a+i -> q=k*b+j -> seg i j u v -> seg a b v v -> seg p q u v.
Proof. intros -> ->. apply segRLs_addmul_v2. Qed.
Ltac flow a b k i j := eapply (flows a b k i j); [lia|lia|small|small].
Notation lift := segRLs_sideRLs_concat.

(* The quaternary letter E_b = b 1 0 0 c 1 0 1 0, b + 2c in 0..3. *)
Local Close Scope nat_scope.
Definition quad n := [if Nat.even n then 0 else 1; 1;0;0;
  if Nat.even (n/2) then 0 else 1; 1;0;1;0].
Notation E0 := [0;1;0;0;0;1;0;1;0].
Open Scope nat.
Lemma quad4 : seg 4 1 E0 E0. Proof. small. Qed.
Lemma quad_r0 k : seg (k*4) k E0 E0. Proof. flow 4 1 k 0 0. Qed.
Lemma quad_r1 k : seg (1+k*4) k E0 (quad 1). Proof. eapply (flows 4 1 k 1 0); [lia|lia|small|small]. Qed.

Local Close Scope nat_scope.
(* Nested: the second call wraps the two-bit letter instead of nesting. *)
Lemma nested_S x y : run 1 x y ->
  run 2 ([0;1;0;0;1;0;0] *> x) ([0;1;0;0;0;1;0] *> y).
Proof.
  intros H. eapply sideRLseq_S with (r2:=[1;1;0;0;1;0;0] *> x).
  - intro l. esx.
  - econstructor; [|constructor]. intro l.
    eapply evstep_progress_trans; [|eapply progress_trans;
      [exact (sideRLs_1 _ _ _ _ _ H (l <* <[0;1;1;0;1;1;1]))|]].
    + esx.
    + esx.
Qed.
End S49.
