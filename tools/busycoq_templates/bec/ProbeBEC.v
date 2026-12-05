From BusyCoq Require Import Individual62.
From BusyCoq Require Import BECv1.
Require Import ZArith.
Require Import String.
Set Default Goal Selector "!".
Definition tm100684 := Eval compute in (TM_from_str "1LB0LE_1RC1LD_1RD0RD_0LE0RC_1LA1LF_0LA---").
Goal ~halts tm100684 c0.
Proof.
  match constr:(Build_BEC_cert_v1 E C B C [0] [1] [1] [] [] [0;1] [0;1] [0] [] [] [0;1;0;0] [1;1;0;1] [1;1;0;1;0;1;0;1] [0;1;0;1;0;0] 1 0 0) with (Build_BEC_cert_v1 ?QL ?QR ?QL' ?QR' ?d0 ?d1 ?d1' ?d ?d' ?w0 ?w0' ?w1 ?w ?w' ?m0 ?m1 ?m2 ?m3 ?a ?k0 ?k1) =>
  apply (nonhalt tm100684 QL QR QL' QR' d0 d1 d1' d d' w0 w0' w1 w w' m0 m1 m2 m3 a k0 k1) end.
  1: first [ timeout 120 solve [ simpl_tape; steps ]; idtac "100684 HL0 proved" | idtac "100684 HL0 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HL1 proved" | idtac "100684 HL1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HL2 proved" | idtac "100684 HL2 OPEN"; admit ].
  1: first [ timeout 120 solve [ execute ]; idtac "100684 HL3 proved" | idtac "100684 HL3 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HL4 proved" | idtac "100684 HL4 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HL5 proved" | idtac "100684 HL5 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HR1 proved" | idtac "100684 HR1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HR2 proved" | idtac "100684 HR2 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HR3 proved" | idtac "100684 HR3 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HE0 proved" | idtac "100684 HE0 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HE1 proved" | idtac "100684 HE1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HE2 proved" | idtac "100684 HE2 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "100684 HE3 proved" | idtac "100684 HE3 OPEN"; admit ].
  1: idtac "100684 init skipped (concrete run from blank tape)"; admit.
  1: first [ reflexivity; idtac "100684 H_a_k0_k1 proved" | idtac "100684 H_a_k0_k1 OPEN"; admit ].
Admitted.
Definition tm75094 := Eval compute in (TM_from_str "1LB1LF_1LC0LA_1RD1LE_1RE0RE_0LA0RD_0LB---").
Goal ~halts tm75094 c0.
Proof.
  match constr:(Build_BEC_cert_v1 A D C D [0] [1] [1] [] [] [0;1] [0;1] [0] [] [] [0;1;0;0] [1;1;0;1] [1;1;0;1;0;1;0;1] [0;1;0;1;0;0] 1 0 0) with (Build_BEC_cert_v1 ?QL ?QR ?QL' ?QR' ?d0 ?d1 ?d1' ?d ?d' ?w0 ?w0' ?w1 ?w ?w' ?m0 ?m1 ?m2 ?m3 ?a ?k0 ?k1) =>
  apply (nonhalt tm75094 QL QR QL' QR' d0 d1 d1' d d' w0 w0' w1 w w' m0 m1 m2 m3 a k0 k1) end.
  1: first [ timeout 120 solve [ simpl_tape; steps ]; idtac "75094 HL0 proved" | idtac "75094 HL0 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HL1 proved" | idtac "75094 HL1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HL2 proved" | idtac "75094 HL2 OPEN"; admit ].
  1: first [ timeout 120 solve [ execute ]; idtac "75094 HL3 proved" | idtac "75094 HL3 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HL4 proved" | idtac "75094 HL4 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HL5 proved" | idtac "75094 HL5 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HR1 proved" | idtac "75094 HR1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HR2 proved" | idtac "75094 HR2 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HR3 proved" | idtac "75094 HR3 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HE0 proved" | idtac "75094 HE0 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HE1 proved" | idtac "75094 HE1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HE2 proved" | idtac "75094 HE2 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "75094 HE3 proved" | idtac "75094 HE3 OPEN"; admit ].
  1: idtac "75094 init skipped (concrete run from blank tape)"; admit.
  1: first [ reflexivity; idtac "75094 H_a_k0_k1 proved" | idtac "75094 H_a_k0_k1 OPEN"; admit ].
Admitted.
Definition tm164326 := Eval compute in (TM_from_str "1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB").
Goal ~halts tm164326 c0.
Proof.
  match constr:(Build_BEC_cert_v1 C A F A [0] [1] [1] [] [] [0;1] [0;1] [0] [] [] [0;1;0;0] [1;1;0;1] [1;1;0;1;0;1;0;1] [0;1;0;1;0;0] 1 0 0) with (Build_BEC_cert_v1 ?QL ?QR ?QL' ?QR' ?d0 ?d1 ?d1' ?d ?d' ?w0 ?w0' ?w1 ?w ?w' ?m0 ?m1 ?m2 ?m3 ?a ?k0 ?k1) =>
  apply (nonhalt tm164326 QL QR QL' QR' d0 d1 d1' d d' w0 w0' w1 w w' m0 m1 m2 m3 a k0 k1) end.
  1: first [ timeout 120 solve [ simpl_tape; steps ]; idtac "164326 HL0 proved" | idtac "164326 HL0 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HL1 proved" | idtac "164326 HL1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HL2 proved" | idtac "164326 HL2 OPEN"; admit ].
  1: first [ timeout 120 solve [ execute ]; idtac "164326 HL3 proved" | idtac "164326 HL3 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HL4 proved" | idtac "164326 HL4 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HL5 proved" | idtac "164326 HL5 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HR1 proved" | idtac "164326 HR1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HR2 proved" | idtac "164326 HR2 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HR3 proved" | idtac "164326 HR3 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HE0 proved" | idtac "164326 HE0 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HE1 proved" | idtac "164326 HE1 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HE2 proved" | idtac "164326 HE2 OPEN"; admit ].
  1: first [ timeout 120 solve [ steps ]; idtac "164326 HE3 proved" | idtac "164326 HE3 OPEN"; admit ].
  1: idtac "164326 init skipped (concrete run from blank tape)"; admit.
  1: first [ reflexivity; idtac "164326 H_a_k0_k1 proved" | idtac "164326 H_a_k0_k1 OPEN"; admit ].
Admitted.
