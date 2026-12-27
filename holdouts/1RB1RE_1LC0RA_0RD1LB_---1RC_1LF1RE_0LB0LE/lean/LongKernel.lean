import Machine
import TM.RuleTable

/-!
# 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE: no halt in the first 10^510 steps, by Lean's kernel alone

A table of 75 rules, each for a whole family of tapes, is checked by the kernel (`u3`), and then the kernel runs the table for
39,936 uses of rules from the blank tape (`TM/RuleTable.lean`).

Written by `tools/py/ruletable/ruletable.py --lean whole 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE 1000 40000 10`; do not edit by hand.
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace H107208.LongKernel

open TM TM.KRun TM.RT

/-! The words. -/
def w0 : List Bool := [true, true, true, true, false, false, true, false, true, false, true, false, true]
def w1 : List Bool := [true]
def w2 : List Bool := [false, true, false, true, false, false, true]
def w3 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true]
def w4 : List Bool := [false, true]
def w5 : List Bool := [false]
def w6 : List Bool := [false, true, false, true, false, true, false]
def w7 : List Bool := [true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true]
def w8 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true]
def w9 : List Bool := [false, false, true, false, true, false, true, false, true]
def w10 : List Bool := [true, false, true, false, false, true, false, true, false, true]
def w11 : List Bool := [true, false, true, false, true, false, true, false, false, true, false, true]
def w12 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, false, true]
def w13 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true]
def w14 : List Bool := [true, true, true, true, true, true]
def w15 : List Bool := [true, true, true, true, true]
def w16 : List Bool := [false, true, false, true, false]
def w17 : List Bool := [true, false, true, false, true, false, true, false]
def w18 : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true, false]
def w19 : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]
def w20 : List Bool := [true, false, true, false]
def w21 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false]
def w22 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]
def w23 : List Bool := [false, false, true, false, true, false, true, false, true, false, true, false, true]
def w24 : List Bool := [true, false, true, false, false, true, false, true, false, true, false, true, false, true]
def w25 : List Bool := [true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true]
def w26 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true]
def w27 : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true]
def w28 : List Bool := [false, false, true]
def w29 : List Bool := [true, false, true]
def w30 : List Bool := [false, true, false, true, false, true, false, true]
def w31 : List Bool := [false, true, false, true, false, true, false, true, false]
def w32 : List Bool := [false, true, false, true]
def w33 : List Bool := [true, false, true, false, false, true]
def w34 : List Bool := [true, true, true, true, true, false, false, true]
def w35 : List Bool := [true, true, true, true, false, true, false, true]
def w36 : List Bool := [true, true, true, false, false, true, false, true, false, true, false, true]
def w37 : List Bool := [true, true, false, true, false, true, false, false, true, false, true, false, true]
def w38 : List Bool := [true, false, true, false, true, false, true, false, true, false, false, true, false, true]
def w39 : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true, false, false, true]
def w40 : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true]
def w41 : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true]
def w42 : List Bool := [true, false]
def w43 : List Bool := [true, true, true, true, true, false]
def w44 : List Bool := [true, true, true, true, false, true, false, true, false]
def w45 : List Bool := [true, true, true, false, true, false, true, false, true, false, true, false]
def w46 : List Bool := [true, true, false, true, false, true, false, true, false, true, false, true, false, true, false]
def w47 : List Bool := []

/-! The rules. -/
def r0 : Entry := ⟨0, true, true, [], 1, [], [120], [], .base [.fetchR, .plain 2, .fetchL, .plain 118]⟩
def r1 : Entry := ⟨1, true, true, [], 2, [[16]], [304], [], .base [.fetchR, .fetchL, .plain 127, .fetchL, .plain 177]⟩
def r2 : Entry := ⟨2, true, true, [(3, 1)], 3, [[1, 1]], [55, 7], [], .base [.fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 15, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 12, .fetchL, .plain 17]⟩
def r3 : Entry := ⟨3, true, true, [(8, 1)], 4, [[14], [1, 1]], [354, 28], [], .base [.fetchR, .fetchL, .plain 3, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 11, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 19, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 27, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 35, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 43, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 51, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 28, .fetchL, .plain 33]⟩
def r4 : Entry := ⟨4, true, true, [(14, 0), (7, 0)], 5, [[15], [14], [9]], [2241], [], .base [.fetchR, .fetchL, .plain 3, .sweep 1, .fetchR, .fetchL, .plain 1, .fetchL, .plain 3, .fetchL, .plain 3, .fetchL, .plain 3, .fetchL, .plain 3, .fetchL, .plain 3, .fetchL, .plain 4, .fetchL, .plain 34, .fetchL, .plain 38, .fetchL, .plain 42, .fetchL, .plain 46, .fetchL, .plain 50, .fetchL, .plain 54, .fetchL, .plain 32, .fetchR, .plain 30, .fetchL, .plain 250, .fetchL, .plain 130, .fetchL, .plain 134, .fetchL, .plain 138, .fetchL, .plain 142, .fetchL, .plain 146, .fetchL, .plain 54, .fetchR, .plain 96, .fetchL, .plain 796]⟩
def r5 : Entry := ⟨5, true, true, [(3, 1), (0, 1), (2, 1)], 6, [[0, 0, 0, 1], [1, 0, 1], [1, 1]], [35, 7, 6], [], .base [.fetchR, .fetchL, .plain 1, .sweep 0, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 6, .sweep 3, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 4, .sweep 4, .fetchL, .plain 4, .fetchL, .plain 9]⟩
def r6 : Entry := ⟨6, true, true, [(7, 0), (1, 1), (2, 1)], 7, [[1, 0, 1], [1, 0, 0, 1]], [29, 0, 4, 4], [], .base [.sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 7, .fetchL, .plain 12]⟩
def r7 : Entry := ⟨7, true, true, [(1, 1), (2, 1)], 8, [[1, 1], [1, 0, 1]], [38, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 26]⟩
def r8 : Entry := ⟨8, true, true, [(1, 1), (2, 1)], 9, [[8], [1, 1], [1, 0, 1]], [46, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 34]⟩
def r9 : Entry := ⟨9, true, true, [(1, 1), (1, 1), (2, 1)], 10, [[2, 1, 1], [2, 0, 0, 1]], [22, 2, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 2, .fetchL, .plain 7]⟩
def r10 : Entry := ⟨10, true, true, [(1, 1), (3, 1)], 11, [[2, 1], [1, 0, 1]], [30, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 14]⟩
def r11 : Entry := ⟨11, true, true, [(1, 1), (2, 1)], 12, [[1, 1], [1, 0, 1]], [34, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 22]⟩
def r12 : Entry := ⟨12, true, true, [(1, 1), (7, 0)], 13, [[1, 1]], [62, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .fetchL, .plain 3, .fetchL, .plain 3, .fetchL, .plain 3, .fetchL, .plain 3, .fetchL, .plain 3, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 30]⟩
def r13 : Entry := ⟨13, true, true, [(1, 1)], 14, [[10], [1, 1]], [68, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 6, .fetchR, .plain 16, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 15, .fetchL, .plain 25]⟩
def r14 : Entry := ⟨14, true, true, [(10, 0), (24, 0)], 15, [[81], [15]], [6796], [], .base [.fetchR, .plain 1, .sweep 6, .fetchR, .fetchL, .plain 7, .fetchR, .plain 15, .fetchL, .plain 26, .fetchL, .plain 30, .fetchL, .plain 34, .fetchL, .plain 38, .fetchL, .plain 138, .fetchL, .plain 27, .fetchR, .plain 67, .fetchL, .plain 98, .fetchL, .plain 102, .fetchL, .plain 106, .fetchL, .plain 110, .fetchL, .plain 114, .fetchL, .plain 118, .fetchL, .plain 122, .fetchL, .plain 51, .fetchR, .plain 75, .fetchL, .plain 130, .fetchL, .plain 134, .fetchL, .plain 138, .fetchL, .plain 142, .fetchL, .plain 146, .fetchL, .plain 150, .fetchL, .plain 154, .fetchL, .plain 75, .fetchR, .plain 83, .fetchL, .plain 162, .fetchL, .plain 165, .fetchL, .plain 170, .fetchL, .plain 174, .fetchL, .plain 182, .fetchL, .plain 460, .fetchR, .plain 270, .fetchL, .plain 370, .fetchL, .plain 374, .fetchL, .plain 378, .fetchL, .plain 382, .fetchL, .plain 386, .fetchL, .plain 390, .fetchL, .plain 454]⟩
def r15 : Entry := ⟨15, true, true, [(1, 1), (1, 1)], 16, [[0, 0, 1], [1, 1]], [16, 3], [], .base [.fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .fetchL, .plain 10]⟩
def r16 : Entry := ⟨16, true, true, [(1, 1), (3, 1)], 17, [[0, 1], [1, 0, 1]], [31, 0, 4], [], .base [.fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 4, .fetchL, .plain 8, .fetchL, .plain 15]⟩
def r17 : Entry := ⟨17, true, true, [(1, 1), (2, 1)], 18, [[0, 1], [1, 0, 1]], [38, 0, 4], [], .base [.fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .fetchL, .plain 13, .fetchL, .plain 19]⟩
def r18 : Entry := ⟨18, true, true, [(1, 1), (2, 1)], 19, [[10], [0, 1], [1, 0, 1]], [46, 0, 4], [], .base [.fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .fetchL, .plain 17, .fetchL, .plain 23]⟩
def r19 : Entry := ⟨19, true, true, [(1, 1), (1, 1), (2, 1)], 20, [[0, 0, 1], [1, 1], [1, 0, 0, 1]], [15, 2, 0, 4], [], .base [.fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 6]⟩
def r20 : Entry := ⟨20, true, true, [(1, 1), (1, 1), (2, 1)], 21, [[0, 1], [1, 0, 1], [1, 0, 0, 1]], [26, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 4, .fetchL, .plain 10]⟩
def r21 : Entry := ⟨21, true, true, [(1, 1), (1, 1), (2, 1)], 22, [[0, 1], [1, 0, 1], [1, 0, 0, 1]], [34, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 8, .fetchL, .plain 14]⟩
def r22 : Entry := ⟨22, true, true, [(1, 1), (1, 1), (2, 1)], 23, [[0, 1], [1, 0, 1], [1, 0, 0, 1]], [42, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 12, .fetchL, .plain 18]⟩
def r23 : Entry := ⟨23, true, true, [(7, 0), (1, 1), (2, 1)], 24, [[9], [1, 0, 1], [1, 0, 0, 1]], [50, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 16, .fetchL, .plain 22]⟩
def r24 : Entry := ⟨24, true, true, [(1, 1), (1, 1), (2, 1)], 25, [[2, 1, 1], [2, 0, 0, 1]], [22, 2, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 2, .fetchL, .plain 7]⟩
def r25 : Entry := ⟨25, true, true, [(1, 1), (3, 1)], 26, [[2, 1], [1, 0, 1]], [30, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 14]⟩
def r26 : Entry := ⟨26, true, true, [(1, 1), (2, 1)], 27, [[1, 1], [1, 0, 1]], [34, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 22]⟩
def r27 : Entry := ⟨27, true, true, [(1, 1), (2, 1)], 28, [[1, 1], [1, 0, 1]], [42, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 30]⟩
def r28 : Entry := ⟨28, true, true, [(1, 1), (2, 1)], 29, [[9], [1, 1], [1, 0, 1]], [50, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 38]⟩
def r29 : Entry := ⟨29, true, true, [(1, 1), (1, 1), (2, 1)], 30, [[2, 1, 1], [2, 0, 0, 1]], [22, 2, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 2, .fetchL, .plain 7]⟩
def r30 : Entry := ⟨30, true, true, [(1, 1), (3, 1)], 31, [[2, 1], [1, 0, 1]], [32, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 3, .fetchL, .plain 13]⟩
def r31 : Entry := ⟨31, true, true, [(3, 1), (2, 1)], 32, [[6, 1], [1, 0, 1]], [23, 2, 4], [], .base [.fetchR, .plain 1, .sweep 6, .fetchR, .fetchL, .plain 3, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .fetchL, .plain 6]⟩
def r32 : Entry := ⟨32, true, true, [(1, 1), (2, 1)], 33, [[0, 1], [1, 0, 1]], [22, 0, 4], [], .base [.fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .fetchL, .plain 5, .fetchL, .plain 11]⟩
def r33 : Entry := ⟨33, true, true, [(1, 1), (2, 1)], 17, [[0, 1], [1, 0, 1]], [30, 0, 4], [], .base [.fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .fetchL, .plain 9, .fetchL, .plain 15]⟩
def r34 : Entry := ⟨23, true, true, [(1, 1), (1, 1), (2, 1)], 34, [[9], [0, 1], [1, 0, 1], [1, 0, 0, 1]], [50, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 16, .fetchL, .plain 22]⟩
def r35 : Entry := ⟨34, true, true, [(1, 1), (1, 1), (1, 1), (2, 1)], 35, [[0, 0, 1], [2, 1, 0, 1], [2, 0, 0, 0, 1]], [22, 2, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 6]⟩
def r36 : Entry := ⟨35, true, true, [(1, 1), (1, 1), (3, 1)], 21, [[0, 1], [2, 0, 1], [1, 0, 0, 1]], [30, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 4, .fetchL, .plain 10]⟩
def r37 : Entry := ⟨23, true, true, [(0, 0), (1, 1), (2, 1)], 36, [[10], [1, 0, 1], [1, 0, 0, 1]], [52, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 16, .fetchL, .fetchL, .plain 24]⟩
def r38 : Entry := ⟨36, true, true, [(0, 1), (8, 1), (7, 1)], 19, [[12], [2, 1, 1], [1, 0, 0, 1]], [283, 0, 2, 24], [], .base [.fetchR, .plain 1, .sweep 6, .fetchR, .fetchL, .plain 3, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .fetchL, .plain 6, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 9, .fetchL, .plain 10, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 13, .fetchL, .plain 14, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 17, .fetchL, .plain 18, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 21, .fetchL, .plain 22, .fetchR, .plain 1, .sweep 1, .fetchR, .plain 2, .sweep 0, .fetchL, .plain 25, .fetchL, .plain 26]⟩
def r39 : Entry := ⟨22, true, true, [(1, 1), (1, 1), (1, 0)], 37, [[0, 1], [1, 0, 1]], [38, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 12, .fetchL, .plain 18]⟩
def r40 : Entry := ⟨37, true, true, [(1, 1), (0, 1)], 38, [[17], [1, 1], [1, 0, 2]], [42, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 2, .sweep 7, .fetchL, .plain 1, .fetchL, .plain 16, .fetchL, .plain 22]⟩
def r41 : Entry := ⟨38, true, true, [(0, 1), (1, 1), (1, 1)], 39, [[0, 0, 1], [1, 1, 0, 1]], [9, 3, 0, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .sweep 0, .fetchL, .plain 1, .fetchL, .plain 6]⟩
def r42 : Entry := ⟨39, true, true, [(1, 1), (3, 1)], 33, [[0, 1], [1, 0, 1]], [23, 0, 4], [], .base [.fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 4, .fetchL, .plain 4, .fetchL, .plain 11]⟩
def r43 : Entry := ⟨21, true, true, [(5, 1), (1, 1), (6, 1)], 21, [[0, 1], [11, 0, 1], [1, 0, 0, 1]], [270, 0, 20, 20], [(0, 5), (10, 0), (0, 5)], .chain [(21, none), (22, none), (34, none), (35, none), (36, none)]⟩
def r44 : Entry := ⟨34, true, true, [(1, 1), (0, 0), (1, 1), (2, 1)], 40, [[2, 1, 0, 1], [2, 0, 0, 0, 1]], [24, 2, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .fetchL, .plain 8]⟩
def r45 : Entry := ⟨40, true, true, [(2, 1), (3, 1)], 32, [[4, 1], [1, 0, 1]], [23, 2, 4], [], .base [.fetchR, .plain 1, .sweep 6, .fetchR, .plain 1, .fetchR, .plain 1, .fetchR, .plain 3, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .fetchL, .plain 6]⟩
def r46 : Entry := ⟨34, true, true, [(1, 1), (2, 0), (1, 1), (1, 0)], 41, [[3, 1, 0, 1]], [18, 2, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 6]⟩
def r47 : Entry := ⟨41, true, true, [(0, 1)], 42, [[1, 2]], [18, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 2, .sweep 7, .fetchL, .plain 1, .fetchL, .plain 14]⟩
def r48 : Entry := ⟨42, true, true, [(1, 1)], 43, [[1, 1]], [29, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 27]⟩
def r49 : Entry := ⟨43, true, true, [(1, 1)], 44, [[1, 1]], [37, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 16, .fetchL, .plain 19]⟩
def r50 : Entry := ⟨44, true, true, [(1, 1)], 45, [[1, 1]], [21, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 19]⟩
def r51 : Entry := ⟨45, true, true, [(1, 1)], 46, [[1, 1]], [25, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 23]⟩
def r52 : Entry := ⟨46, true, true, [(1, 1)], 47, [[1, 1]], [29, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 27]⟩
def r53 : Entry := ⟨47, true, true, [(2, 1)], 48, [[1, 1]], [38, 4], [], .base [.fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .fetchL, .plain 32]⟩
def r54 : Entry := ⟨48, true, true, [(2, 1)], 4, [[10], [1, 1]], [48, 4], [], .base [.fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .fetchL, .plain 16, .fetchL, .plain 26]⟩
def r55 : Entry := ⟨4, true, true, [(1, 1), (2, 1)], 32, [[0, 1], [1, 0, 1]], [16, 0, 4], [], .base [.fetchR, .fetchL, .plain 3, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 4, .fetchL, .plain 7]⟩
def r56 : Entry := ⟨21, true, true, [(0, 0), (1, 1), (2, 1)], 49, [[1, 0, 1], [1, 0, 0, 1]], [36, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 8, .fetchL, .fetchL, .plain 16]⟩
def r57 : Entry := ⟨49, true, true, [(3, 1), (2, 1)], 32, [[8, 1], [1, 0, 1]], [23, 2, 4], [], .base [.fetchR, .plain 1, .sweep 6, .fetchR, .fetchL, .plain 3, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .fetchL, .plain 6]⟩
def r58 : Entry := ⟨35, true, true, [(0, 0), (1, 1), (3, 1)], 31, [[2, 0, 1], [1, 0, 0, 1]], [32, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 4, .fetchL, .fetchL, .plain 12]⟩
def r59 : Entry := ⟨35, true, true, [(1, 1), (1, 1), (2, 0)], 50, [[0, 1], [2, 0, 1]], [26, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .fetchR, .plain 1, .fetchR, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 4, .fetchL, .plain 10]⟩
def r60 : Entry := ⟨50, true, true, [(1, 1), (0, 1)], 38, [[9], [1, 1], [1, 0, 2]], [26, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 2, .sweep 7, .fetchL, .plain 1, .fetchL, .plain 8, .fetchL, .plain 14]⟩
def r61 : Entry := ⟨21, true, true, [(1, 1), (1, 1), (1, 0)], 51, [[0, 1], [1, 0, 1]], [30, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 8, .fetchL, .plain 14]⟩
def r62 : Entry := ⟨51, true, true, [(1, 1), (0, 1)], 38, [[13], [1, 1], [1, 0, 2]], [34, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 2, .sweep 7, .fetchL, .plain 1, .fetchL, .plain 12, .fetchL, .plain 18]⟩
def r63 : Entry := ⟨23, true, true, [(1, 1), (1, 1), (1, 0)], 52, [[9], [0, 1], [1, 0, 1]], [46, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 16, .fetchL, .plain 22]⟩
def r64 : Entry := ⟨52, true, true, [(0, 1), (1, 1), (0, 1)], 53, [[1, 0, 1], [3, 2, 0, 2]], [12, 2, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 2, .sweep 7, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 7, .fetchL, .plain 1, .fetchL, .plain 6]⟩
def r65 : Entry := ⟨53, true, true, [(1, 1), (1, 1)], 32, [[0, 1], [1, 0, 1]], [13, 0, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 4, .fetchL, .plain 7]⟩
def r66 : Entry := ⟨22, true, true, [(0, 0), (1, 1), (2, 1)], 54, [[1, 0, 1], [1, 0, 0, 1]], [44, 0, 4, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 12, .fetchL, .fetchL, .plain 20]⟩
def r67 : Entry := ⟨54, true, true, [(3, 1), (2, 1)], 32, [[10, 1], [1, 0, 1]], [23, 2, 4], [], .base [.fetchR, .plain 1, .sweep 6, .fetchR, .fetchL, .plain 3, .sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 5, .fetchL, .plain 6]⟩
def r68 : Entry := ⟨34, true, true, [(1, 1), (1, 1), (1, 1), (1, 0)], 55, [[0, 0, 1], [3, 1, 0, 1]], [18, 2, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 1, .fetchR, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 6]⟩
def r69 : Entry := ⟨55, true, true, [(1, 1), (0, 1)], 56, [[1, 1], [1, 0, 2]], [18, 0, 4], [], .base [.fetchR, .plain 1, .sweep 5, .fetchR, .plain 2, .sweep 7, .fetchL, .plain 1, .fetchL, .plain 4, .fetchL, .plain 10]⟩
def r70 : Entry := ⟨56, true, true, [(1, 1), (1, 1)], 57, [[0, 1], [1, 0, 1]], [29, 0, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 16, .fetchL, .plain 11]⟩
def r71 : Entry := ⟨57, true, true, [(1, 1), (1, 1)], 58, [[0, 1], [1, 0, 1]], [33, 0, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 17, .fetchL, .plain 14]⟩
def r72 : Entry := ⟨58, true, true, [(1, 1), (1, 1)], 59, [[0, 1], [1, 0, 1]], [37, 0, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 18, .fetchL, .plain 17]⟩
def r73 : Entry := ⟨59, true, true, [(1, 1), (1, 1)], 60, [[8], [0, 1], [1, 0, 1]], [41, 0, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 19, .fetchL, .plain 20]⟩
def r74 : Entry := ⟨60, true, true, [(1, 1), (1, 1), (1, 1)], 20, [[0, 0, 1], [1, 1], [1, 0, 0, 1]], [14, 2, 0, 4], [], .base [.sweep 1, .fetchR, .fetchL, .plain 1, .sweep 0, .fetchL, .plain 3, .sweep 2, .fetchL, .plain 1, .fetchL, .plain 6]⟩

/-- The table. -/
def tab : Tab St where
  sw := [⟨false, .F, w1, w1, 1, w1, 1, 3⟩, ⟨true, .E, w1, w47, 1, w1, 1, 1⟩, ⟨false, .F, w4, w1, 1, w42, 1, 2⟩, ⟨true, .B, w42, w47, 1, w42, 1, 2⟩, ⟨false, .E, w42, w5, 1, w4, 1, 2⟩, ⟨true, .A, w4, w47, 1, w4, 1, 2⟩, ⟨true, .C, w4, w47, 1, w42, 1, 2⟩, ⟨false, .C, w4, w1, 1, w1, 2, 2⟩]
  shp := (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf ⟨.A, [], []⟩) (.node 2 (.leaf ⟨.E, [(w0, false)], []⟩) (.leaf ⟨.E, [(w1, true), (w2, false)], []⟩))) (.node 5 (.node 4 (.leaf ⟨.C, [(w3, false)], [(w1, true)]⟩) (.leaf ⟨.C, [(w1, false), (w4, true)], [(w1, true)]⟩)) (.node 6 (.leaf ⟨.E, [(w1, true), (w4, true), (w5, false), (w4, true)], []⟩) (.leaf ⟨.A, [(w6, false), (w4, true)], [(w4, true), (w1, true)]⟩)))) (.node 11 (.node 9 (.node 8 (.leaf ⟨.B, [(w7, false)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w8, false)], [(w1, false), (w4, true), (w1, true)]⟩)) (.node 10 (.leaf ⟨.B, [(w1, false), (w4, true), (w9, false)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w10, false)], [(w1, false), (w4, true), (w5, false), (w1, true)]⟩))) (.node 13 (.node 12 (.leaf ⟨.B, [(w11, false)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w12, false)], [(w1, false), (w4, true), (w1, true)]⟩)) (.node 14 (.leaf ⟨.B, [(w13, false)], [(w1, false), (w4, true), (w14, false)]⟩) (.leaf ⟨.D, [(w4, true)], [(w1, false), (w4, true), (w15, false)]⟩))))) (.node 22 (.node 18 (.node 16 (.leaf ⟨.E, [(w1, true), (w16, false), (w4, true)], []⟩) (.node 17 (.leaf ⟨.B, [(w17, false), (w4, true)], [(w1, true)]⟩) (.leaf ⟨.A, [(w18, false), (w4, true)], [(w1, true)]⟩))) (.node 20 (.node 19 (.leaf ⟨.A, [(w19, false), (w4, true)], [(w1, true)]⟩) (.leaf ⟨.A, [(w4, true), (w5, false), (w4, true)], [(w1, true)]⟩)) (.node 21 (.leaf ⟨.B, [(w20, false), (w4, true)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w17, false), (w4, true)], [(w1, false), (w4, true), (w1, true)]⟩)))) (.node 26 (.node 24 (.node 23 (.leaf ⟨.B, [(w21, false), (w4, true)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w22, false), (w4, true)], [(w1, false), (w4, true), (w1, true)]⟩)) (.node 25 (.leaf ⟨.B, [(w1, false), (w4, true), (w23, false)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w24, false)], [(w1, false), (w4, true), (w5, false), (w1, true)]⟩))) (.node 28 (.node 27 (.leaf ⟨.B, [(w25, false)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w26, false)], [(w1, false), (w4, true), (w1, true)]⟩)) (.node 29 (.leaf ⟨.B, [(w27, false)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w1, false), (w4, true), (w28, false)], [(w1, false), (w4, true), (w1, true)]⟩)))))) (.node 45 (.node 37 (.node 33 (.node 31 (.leaf ⟨.B, [(w29, false)], [(w1, false), (w4, true), (w5, false), (w1, true)]⟩) (.node 32 (.leaf ⟨.D, [(w30, false)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.A, [(w16, false), (w4, true)], [(w1, true)]⟩))) (.node 35 (.node 34 (.leaf ⟨.A, [(w31, false), (w4, true)], [(w1, true)]⟩) (.leaf ⟨.B, [(w1, false), (w4, true), (w5, false), (w4, true)], [(w1, false), (w4, true), (w1, true)]⟩)) (.node 36 (.leaf ⟨.B, [(w20, false), (w4, true)], [(w1, false), (w4, true), (w5, false), (w1, true)]⟩) (.leaf ⟨.D, [(w4, true)], [(w1, false), (w4, true), (w1, true)]⟩)))) (.node 41 (.node 39 (.node 38 (.leaf ⟨.B, [(w22, false), (w4, true)], [(w1, false), (w4, true)]⟩) (.leaf ⟨.E, [(w1, true), (w5, false), (w4, true)], [(w1, true)]⟩)) (.node 40 (.leaf ⟨.B, [(w20, false), (w4, true)], [(w1, true)]⟩) (.leaf ⟨.D, [(w32, false)], [(w1, false), (w4, true), (w5, false), (w1, true)]⟩))) (.node 43 (.node 42 (.leaf ⟨.B, [(w33, false)], [(w1, false), (w4, true)]⟩) (.leaf ⟨.E, [(w34, false)], [(w1, true)]⟩)) (.node 44 (.leaf ⟨.E, [(w35, false)], [(w1, true)]⟩) (.leaf ⟨.E, [(w36, false)], [(w1, true)]⟩))))) (.node 53 (.node 49 (.node 47 (.node 46 (.leaf ⟨.E, [(w37, false)], [(w1, true)]⟩) (.leaf ⟨.E, [(w38, false)], [(w1, true)]⟩)) (.node 48 (.leaf ⟨.A, [(w39, false)], [(w1, true)]⟩) (.leaf ⟨.A, [(w40, false)], [(w1, true)]⟩))) (.node 51 (.node 50 (.leaf ⟨.D, [(w41, false)], [(w1, false), (w4, true), (w1, true)]⟩) (.leaf ⟨.B, [(w17, false), (w4, true)], [(w1, false), (w4, true)]⟩)) (.node 52 (.leaf ⟨.B, [(w21, false), (w4, true)], [(w1, false), (w4, true)]⟩) (.leaf ⟨.B, [(w1, false), (w4, true), (w5, false), (w4, true)], [(w1, false), (w4, true)]⟩)))) (.node 57 (.node 55 (.node 54 (.leaf ⟨.E, [(w42, false), (w4, true)], [(w1, true)]⟩) (.leaf ⟨.D, [(w40, false)], [(w1, false), (w4, true), (w1, true)]⟩)) (.node 56 (.leaf ⟨.B, [(w20, false), (w4, true)], [(w1, false), (w4, true)]⟩) (.leaf ⟨.E, [(w43, false), (w4, true)], [(w1, true)]⟩))) (.node 59 (.node 58 (.leaf ⟨.E, [(w44, false), (w4, true)], [(w1, true)]⟩) (.leaf ⟨.E, [(w45, false), (w4, true)], [(w1, true)]⟩)) (.node 60 (.leaf ⟨.E, [(w46, false), (w4, true)], [(w1, true)]⟩) (.leaf ⟨.E, [(w1, false), (w4, true), (w5, false), (w4, true)], [(w1, true)]⟩)))))))
  tbl := (.node 37 (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf r0) (.leaf r1)) (.node 3 (.leaf r2) (.leaf r3))) (.node 6 (.node 5 (.leaf r4) (.leaf r5)) (.node 7 (.leaf r6) (.node 8 (.leaf r7) (.leaf r8))))) (.node 13 (.node 11 (.node 10 (.leaf r9) (.leaf r10)) (.node 12 (.leaf r11) (.leaf r12))) (.node 15 (.node 14 (.leaf r13) (.leaf r14)) (.node 16 (.leaf r15) (.node 17 (.leaf r16) (.leaf r17)))))) (.node 27 (.node 22 (.node 20 (.node 19 (.leaf r18) (.leaf r19)) (.node 21 (.leaf r20) (.leaf r21))) (.node 24 (.node 23 (.leaf r22) (.leaf r23)) (.node 25 (.leaf r24) (.node 26 (.leaf r25) (.leaf r26))))) (.node 32 (.node 29 (.node 28 (.leaf r27) (.leaf r28)) (.node 30 (.leaf r29) (.node 31 (.leaf r30) (.leaf r31)))) (.node 34 (.node 33 (.leaf r32) (.leaf r33)) (.node 35 (.leaf r34) (.node 36 (.leaf r35) (.leaf r36))))))) (.node 56 (.node 46 (.node 41 (.node 39 (.node 38 (.leaf r37) (.leaf r38)) (.node 40 (.leaf r39) (.leaf r40))) (.node 43 (.node 42 (.leaf r41) (.leaf r42)) (.node 44 (.leaf r43) (.node 45 (.leaf r44) (.leaf r45))))) (.node 51 (.node 48 (.node 47 (.leaf r46) (.leaf r47)) (.node 49 (.leaf r48) (.node 50 (.leaf r49) (.leaf r50)))) (.node 53 (.node 52 (.leaf r51) (.leaf r52)) (.node 54 (.leaf r53) (.node 55 (.leaf r54) (.leaf r55)))))) (.node 65 (.node 60 (.node 58 (.node 57 (.leaf r56) (.leaf r57)) (.node 59 (.leaf r58) (.leaf r59))) (.node 62 (.node 61 (.leaf r60) (.leaf r61)) (.node 63 (.leaf r62) (.node 64 (.leaf r63) (.leaf r64))))) (.node 70 (.node 67 (.node 66 (.leaf r65) (.leaf r66)) (.node 68 (.leaf r67) (.node 69 (.leaf r68) (.leaf r69)))) (.node 72 (.node 71 (.leaf r70) (.leaf r71)) (.node 73 (.leaf r72) (.node 74 (.leaf r73) (.leaf r74))))))))
  cand := (.node 38 (.node 19 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf [1]) (.leaf [2])) (.node 3 (.leaf [3]) (.leaf [4, 55]))) (.node 6 (.node 5 (.leaf [5]) (.leaf [6])) (.node 7 (.leaf [7]) (.node 8 (.leaf [8]) (.leaf [9]))))) (.node 14 (.node 11 (.node 10 (.leaf [10]) (.leaf [11])) (.node 12 (.leaf [12]) (.node 13 (.leaf [13]) (.leaf [14])))) (.node 16 (.node 15 (.leaf [15]) (.leaf [16])) (.node 17 (.leaf [17]) (.node 18 (.leaf [18]) (.leaf [19])))))) (.node 28 (.node 23 (.node 21 (.node 20 (.leaf [20]) (.leaf [43, 21, 56, 61])) (.node 22 (.leaf [22, 39, 66]) (.leaf [23, 34, 37, 63]))) (.node 25 (.node 24 (.leaf [24]) (.leaf [25])) (.node 26 (.leaf [26]) (.node 27 (.leaf [27]) (.leaf [28]))))) (.node 33 (.node 30 (.node 29 (.leaf [29]) (.leaf [30])) (.node 31 (.leaf [31]) (.node 32 (.leaf [32]) (.leaf [33])))) (.node 35 (.node 34 (.leaf [17]) (.leaf [35, 44, 46, 68])) (.node 36 (.leaf [36, 58, 59]) (.node 37 (.leaf [43, 21, 56, 61]) (.leaf [38]))))))) (.node 57 (.node 47 (.node 42 (.node 40 (.node 39 (.leaf [19]) (.leaf [40])) (.node 41 (.leaf [41]) (.leaf [42]))) (.node 44 (.node 43 (.leaf [33]) (.leaf [43, 21, 56, 61])) (.node 45 (.leaf [45]) (.node 46 (.leaf [32]) (.leaf [47]))))) (.node 52 (.node 49 (.node 48 (.leaf [48]) (.leaf [49])) (.node 50 (.leaf [50]) (.node 51 (.leaf [51]) (.leaf [52])))) (.node 54 (.node 53 (.leaf [53]) (.leaf [54])) (.node 55 (.leaf [4, 55]) (.node 56 (.leaf [32]) (.leaf [57])))))) (.node 66 (.node 61 (.node 59 (.node 58 (.leaf [32]) (.leaf [31])) (.node 60 (.leaf [60]) (.leaf [41]))) (.node 63 (.node 62 (.leaf [62]) (.leaf [41])) (.node 64 (.leaf [64]) (.node 65 (.leaf [65]) (.leaf [32]))))) (.node 71 (.node 68 (.node 67 (.leaf [67]) (.leaf [32])) (.node 69 (.leaf [69]) (.node 70 (.leaf [70]) (.leaf [71])))) (.node 73 (.node 72 (.leaf [72]) (.leaf [73])) (.node 74 (.leaf [74]) (.node 75 (.leaf [20]) (.leaf [0]))))))))
  N := 75

theorem sw_ok : tab.sw.all (Sweep.ok trans) = true := by decide +kernel

/-! Every rule holds. -/
theorem u0 : tab.Upto trans 0 := Tab.upto_zero
theorem u1 : tab.Upto trans 25 := .next (lo := 0) (n := 25) u0 sw_ok (by decide +kernel) rfl
theorem u2 : tab.Upto trans 50 := .next (lo := 25) (n := 25) u1 sw_ok (by decide +kernel) rfl
theorem u3 : tab.Upto trans 75 := .next (lo := 50) (n := 25) u2 sw_ok (by decide +kernel) rfl

/-! The run, 1024 uses of rules at a time. -/
def s0 : RT.St := tab.start
theorem h0 : tab.Reached trans .A s0 := Tab.reached_start (by decide +kernel)
def s1 : RT.St := after% tab.stage 10 s0
theorem h1 : tab.Reached trans .A s1 := h0.stage u3 10 (by decide +kernel)
def s2 : RT.St := after% tab.stage 10 s1
theorem h2 : tab.Reached trans .A s2 := h1.stage u3 10 (by decide +kernel)
def s3 : RT.St := after% tab.stage 10 s2
theorem h3 : tab.Reached trans .A s3 := h2.stage u3 10 (by decide +kernel)
def s4 : RT.St := after% tab.stage 10 s3
theorem h4 : tab.Reached trans .A s4 := h3.stage u3 10 (by decide +kernel)
def s5 : RT.St := after% tab.stage 10 s4
theorem h5 : tab.Reached trans .A s5 := h4.stage u3 10 (by decide +kernel)
def s6 : RT.St := after% tab.stage 10 s5
theorem h6 : tab.Reached trans .A s6 := h5.stage u3 10 (by decide +kernel)
def s7 : RT.St := after% tab.stage 10 s6
theorem h7 : tab.Reached trans .A s7 := h6.stage u3 10 (by decide +kernel)
def s8 : RT.St := after% tab.stage 10 s7
theorem h8 : tab.Reached trans .A s8 := h7.stage u3 10 (by decide +kernel)
def s9 : RT.St := after% tab.stage 10 s8
theorem h9 : tab.Reached trans .A s9 := h8.stage u3 10 (by decide +kernel)
def s10 : RT.St := after% tab.stage 10 s9
theorem h10 : tab.Reached trans .A s10 := h9.stage u3 10 (by decide +kernel)
def s11 : RT.St := after% tab.stage 10 s10
theorem h11 : tab.Reached trans .A s11 := h10.stage u3 10 (by decide +kernel)
def s12 : RT.St := after% tab.stage 10 s11
theorem h12 : tab.Reached trans .A s12 := h11.stage u3 10 (by decide +kernel)
def s13 : RT.St := after% tab.stage 10 s12
theorem h13 : tab.Reached trans .A s13 := h12.stage u3 10 (by decide +kernel)
def s14 : RT.St := after% tab.stage 10 s13
theorem h14 : tab.Reached trans .A s14 := h13.stage u3 10 (by decide +kernel)
def s15 : RT.St := after% tab.stage 10 s14
theorem h15 : tab.Reached trans .A s15 := h14.stage u3 10 (by decide +kernel)
def s16 : RT.St := after% tab.stage 10 s15
theorem h16 : tab.Reached trans .A s16 := h15.stage u3 10 (by decide +kernel)
def s17 : RT.St := after% tab.stage 10 s16
theorem h17 : tab.Reached trans .A s17 := h16.stage u3 10 (by decide +kernel)
def s18 : RT.St := after% tab.stage 10 s17
theorem h18 : tab.Reached trans .A s18 := h17.stage u3 10 (by decide +kernel)
def s19 : RT.St := after% tab.stage 10 s18
theorem h19 : tab.Reached trans .A s19 := h18.stage u3 10 (by decide +kernel)
def s20 : RT.St := after% tab.stage 10 s19
theorem h20 : tab.Reached trans .A s20 := h19.stage u3 10 (by decide +kernel)
def s21 : RT.St := after% tab.stage 10 s20
theorem h21 : tab.Reached trans .A s21 := h20.stage u3 10 (by decide +kernel)
def s22 : RT.St := after% tab.stage 10 s21
theorem h22 : tab.Reached trans .A s22 := h21.stage u3 10 (by decide +kernel)
def s23 : RT.St := after% tab.stage 10 s22
theorem h23 : tab.Reached trans .A s23 := h22.stage u3 10 (by decide +kernel)
def s24 : RT.St := after% tab.stage 10 s23
theorem h24 : tab.Reached trans .A s24 := h23.stage u3 10 (by decide +kernel)
def s25 : RT.St := after% tab.stage 10 s24
theorem h25 : tab.Reached trans .A s25 := h24.stage u3 10 (by decide +kernel)
def s26 : RT.St := after% tab.stage 10 s25
theorem h26 : tab.Reached trans .A s26 := h25.stage u3 10 (by decide +kernel)
def s27 : RT.St := after% tab.stage 10 s26
theorem h27 : tab.Reached trans .A s27 := h26.stage u3 10 (by decide +kernel)
def s28 : RT.St := after% tab.stage 10 s27
theorem h28 : tab.Reached trans .A s28 := h27.stage u3 10 (by decide +kernel)
def s29 : RT.St := after% tab.stage 10 s28
theorem h29 : tab.Reached trans .A s29 := h28.stage u3 10 (by decide +kernel)
def s30 : RT.St := after% tab.stage 10 s29
theorem h30 : tab.Reached trans .A s30 := h29.stage u3 10 (by decide +kernel)
def s31 : RT.St := after% tab.stage 10 s30
theorem h31 : tab.Reached trans .A s31 := h30.stage u3 10 (by decide +kernel)
def s32 : RT.St := after% tab.stage 10 s31
theorem h32 : tab.Reached trans .A s32 := h31.stage u3 10 (by decide +kernel)
def s33 : RT.St := after% tab.stage 10 s32
theorem h33 : tab.Reached trans .A s33 := h32.stage u3 10 (by decide +kernel)
def s34 : RT.St := after% tab.stage 10 s33
theorem h34 : tab.Reached trans .A s34 := h33.stage u3 10 (by decide +kernel)
def s35 : RT.St := after% tab.stage 10 s34
theorem h35 : tab.Reached trans .A s35 := h34.stage u3 10 (by decide +kernel)
def s36 : RT.St := after% tab.stage 10 s35
theorem h36 : tab.Reached trans .A s36 := h35.stage u3 10 (by decide +kernel)
def s37 : RT.St := after% tab.stage 10 s36
theorem h37 : tab.Reached trans .A s37 := h36.stage u3 10 (by decide +kernel)
def s38 : RT.St := after% tab.stage 10 s37
theorem h38 : tab.Reached trans .A s38 := h37.stage u3 10 (by decide +kernel)
def s39 : RT.St := after% tab.stage 10 s38
theorem h39 : tab.Reached trans .A s39 := h38.stage u3 10 (by decide +kernel)

/-- **The machine does not halt in its first 10^510 steps** (kernel). -/
theorem long_run : ∃ c, steps (10 ^ 510) init = some c := h39.runs _ (by decide +kernel)

end H107208.LongKernel
