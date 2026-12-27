import Source
import blocks.B0
import blocks.B1
import blocks.B2
import blocks.B3
import blocks.B4
import blocks.B5
import blocks.B6
import blocks.B7

/-!
# The machine halts

The word `w0` that the right part sends to the left passes through 109 blank blocks and makes the machine halt in the next one.
Written by `py/gen_blocks.py`.
-/

namespace H69753.Cascade

/-- The blank left side can take what is sent on before the halt. -/
theorem takes110 : Takes w110 :=
  .step c110 <| .step c111 <| .step c112 <| takes_nil

/-- The word `w0` makes the machine halt in block 109. -/
theorem stops0 : Stops w0 :=
  .step c0 <| .step c1 <| .step c2 <| .step c3 <| .step c4 <| .step c5 <| .step c6 <|
  .step c7 <| .step c8 <| .step c9 <| .step c10 <| .step c11 <| .step c12 <| .step c13 <|
  .step c14 <| .step c15 <| .step c16 <| .step c17 <| .step c18 <| .step c19 <| .step c20 <|
  .step c21 <| .step c22 <| .step c23 <| .step c24 <| .step c25 <| .step c26 <| .step c27 <|
  .step c28 <| .step c29 <| .step c30 <| .step c31 <| .step c32 <| .step c33 <| .step c34 <|
  .step c35 <| .step c36 <| .step c37 <| .step c38 <| .step c39 <| .step c40 <| .step c41 <|
  .step c42 <| .step c43 <| .step c44 <| .step c45 <| .step c46 <| .step c47 <| .step c48 <|
  .step c49 <| .step c50 <| .step c51 <| .step c52 <| .step c53 <| .step c54 <| .step c55 <|
  .step c56 <| .step c57 <| .step c58 <| .step c59 <| .step c60 <| .step c61 <| .step c62 <|
  .step c63 <| .step c64 <| .step c65 <| .step c66 <| .step c67 <| .step c68 <| .step c69 <|
  .step c70 <| .step c71 <| .step c72 <| .step c73 <| .step c74 <| .step c75 <| .step c76 <|
  .step c77 <| .step c78 <| .step c79 <| .step c80 <| .step c81 <| .step c82 <| .step c83 <|
  .step c84 <| .step c85 <| .step c86 <| .step c87 <| .step c88 <| .step c89 <| .step c90 <|
  .step c91 <| .step c92 <| .step c93 <| .step c94 <| .step c95 <| .step c96 <| .step c97 <|
  .step c98 <| .step c99 <| .step c100 <| .step c101 <| .step c102 <| .step c103 <| .step c104 <|
  .step c105 <| .step c106 <| .step c107 <| .step c108 <| .here c109 takes110

/-- The right part of the tape sends the word `w0` to the left. -/
theorem source : src 1000000 (den w0) [] [] .A = true := by native_decide

/-- **The machine halts from the blank tape.** -/
theorem halts : HaltsFromBlank := halts_of_src source stops0

end H69753.Cascade

#print axioms H69753.Cascade.halts
