import Part1
import Part2
import Part3
import Part4
import Part5
import Part6
import Part7
import Part8
import Part9
import Part10

/-!
# 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB--- halts from blank tape

The ten parts are evaluated by compiled code (`long.sh`), each from one saved word to the next; everything else is checked by the kernel.
-/

open TM H103399 H103399.Fast

theorem halts_from_blank : HaltsFromBlank :=
  blank_halts <| part1.halts <| part2.halts <| part3.halts <| part4.halts <| part5.halts <| part6.halts <| part7.halts <| part8.halts <| part9.halts part10

#print axioms halts_from_blank
