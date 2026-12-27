import Machine
import TM.RuleTable

/-!
# 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE: no halt in the first 10^970 steps, by Lean's kernel alone

A table of 108 rules, each for a whole family of tapes, is checked by the kernel (`u5`), and then the kernel runs the table for
27,648 uses of rules from the blank tape (`TM/RuleTable.lean`).

Written by `tools/py/ruletable/ruletable.py --lean whole 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE 1000 28471 10`; do not edit by hand.
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace H20053.LongKernel

open TM TM.KRun TM.RT

/-! The words. -/
def w0 : List Bool := [true, false, true, true, false]
def w1 : List Bool := [true]
def w2 : List Bool := [false, true, true]
def w3 : List Bool := [true, false, true, true, true, true, true, true]
def w4 : List Bool := [false, true]
def w5 : List Bool := [true, true, true, false, true, true]
def w6 : List Bool := [true, false]
def w7 : List Bool := [false, true, true, true]
def w8 : List Bool := [false, true, false, true, true, true, true, false, true, true]
def w9 : List Bool := [true, false, true, true, true, true]
def w10 : List Bool := [false, true, false]
def w11 : List Bool := [false, true, true, false, true, true, true]
def w12 : List Bool := [true, false, true, true, true, true, true, true, true, false, true, true]
def w13 : List Bool := [true, false, true, true, true]
def w14 : List Bool := [false, true, false, true, true, true, true, true, true, true]
def w15 : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, false, true, true]
def w16 : List Bool := [true, false, true, true, true, true, true, true, false, true, true, true]
def w17 : List Bool := [false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, true, false, true, true]
def w18 : List Bool := [false, true, false, true, false, true, false, true, false, true, true, true, true, false, true, true]
def w19 : List Bool := [true, false, true]
def w20 : List Bool := [true, false, true, true, true, false, true, true]
def w21 : List Bool := [true, false, true, true, true, true, true]
def w22 : List Bool := [false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, true, false, true, true]
def w23 : List Bool := [false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, false, true, true]
def w24 : List Bool := [false, true, false, true, false, true, true, true, true, false, true, true]
def w25 : List Bool := [false, true, false, true, true, true, true, false, true, true, true, true, false, true, true]
def w26 : List Bool := [false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true]
def w27 : List Bool := [false, true, true, true, true, false, true, true]
def w28 : List Bool := [true, false, true, true, true, true, true, true, false, true, true]
def w29 : List Bool := [true, true, true, false, true, true, true, true, false, true, true]
def w30 : List Bool := [true, false, true, true, true, false, true, true, true]
def w31 : List Bool := [false, true, false, true, true, true, true]
def w32 : List Bool := [false, true, true, true, true]
def w33 : List Bool := [true, false, true, true, true, true, true, true, true, true]
def w34 : List Bool := [true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true]

/-! The rules. -/
def r0 : Entry := ⟨0, true, true, [], 1, [[10]], [190], [], .base [.fetchR, .plain 2, .fetchL, .plain 130, .fetchL, .plain 58]⟩
def r1 : Entry := ⟨1, true, true, [(2, 2)], 2, [[0, 1]], [54, 2], [], .base [.fetchR, .plain 2, .fetchL, .plain 9, .sweep 0, .fetchL, .plain 3, .fetchR, .plain 4, .fetchL, .plain 34]⟩
def r2 : Entry := ⟨2, true, true, [(4, 0)], 3, [[10]], [120], [], .base [.fetchR, .plain 2, .fetchR, .plain 2, .fetchL, .plain 8, .fetchL, .plain 108]⟩
def r3 : Entry := ⟨3, true, true, [(5, 1)], 4, [[0, 1], [10]], [56, 7], [], .base [.fetchR, .plain 4, .fetchL, .plain 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchR, .plain 1, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r4 : Entry := ⟨4, true, true, [(5, 0), (0, 1)], 5, [[15], [0, 0, 1]], [236], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 15, .fetchL, .plain 196]⟩
def r5 : Entry := ⟨5, true, true, [(1, 2), (0, 2)], 6, [[0, 1, 1]], [39, 2, 12], [], .base [.fetchL, .sweep 2, .fetchR, .plain 3, .fetchR, .plain 11, .sweep 0, .sweep 0, .fetchL, .plain 1, .fetchL, .plain 3, .fetchL, .plain 21]⟩
def r6 : Entry := ⟨6, true, true, [(1, 1)], 7, [[0, 1]], [58], [], .base [.fetchR, .fetchL, .plain 7, .fetchL, .plain 51]⟩
def r7 : Entry := ⟨7, true, true, [(2, 1)], 8, [[16], [0, 1]], [204], [], .base [.fetchR, .plain 2, .fetchR, .plain 2, .fetchL, .plain 46, .fetchL, .plain 154]⟩
def r8 : Entry := ⟨8, true, true, [(5, 1), (2, 1)], 9, [[0, 1], [0, 0, 1]], [50, 7], [], .base [.fetchR, .plain 2, .fetchR, .plain 2, .fetchL, .plain 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchR, .plain 1, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r9 : Entry := ⟨9, true, true, [(2, 1), (7, 0)], 10, [[0, 1], [10]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r10 : Entry := ⟨10, true, true, [(2, 1), (0, 1)], 10, [[0, 1], [3, 0, 1]], [35, 6], [(0, 2), (3, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r11 : Entry := ⟨10, true, true, [(1, 0), (0, 1)], 11, [[0, 0, 1]], [74], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 10, .fetchL, .plain 59]⟩
def r12 : Entry := ⟨11, true, true, [(4, 1)], 12, [[9], [0, 1]], [136, 12], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 35, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 9, .fetchL, .plain 44]⟩
def r13 : Entry := ⟨12, true, true, [(0, 1), (2, 1)], 13, [[0, 1, 1], [10]], [21, 1, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .sweep 1, .fetchL, .plain 3]⟩
def r14 : Entry := ⟨13, true, true, [(3, 1), (0, 1)], 14, [[0, 1], [3, 0, 1]], [24, 6], [], .base [.fetchR, .plain 1, .fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 1, .fetchL, .plain 4]⟩
def r15 : Entry := ⟨14, true, true, [(2, 1), (0, 1)], 14, [[0, 1], [3, 0, 1]], [23, 6], [(0, 2), (3, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 1, .fetchL, .plain 4]⟩
def r16 : Entry := ⟨14, true, true, [(0, 0), (0, 1)], 15, [[0, 0, 1]], [27], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 3, .fetchL, .plain 20]⟩
def r17 : Entry := ⟨15, true, true, [(2, 1)], 16, [[0, 1]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 17]⟩
def r18 : Entry := ⟨16, true, true, [(2, 1)], 17, [[0, 1]], [47, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r19 : Entry := ⟨17, true, true, [(2, 1)], 18, [[0, 1], [10]], [47, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r20 : Entry := ⟨18, true, true, [(2, 1), (0, 1)], 18, [[0, 1], [3, 0, 1]], [47, 6], [(0, 2), (3, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r21 : Entry := ⟨18, true, true, [(0, 0), (0, 1)], 19, [[9], [0, 0, 1]], [95], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 7, .fetchL, .plain 84]⟩
def r22 : Entry := ⟨19, true, true, [(0, 1), (2, 1)], 20, [[0, 1, 1]], [21, 1, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .sweep 1, .fetchL, .plain 3]⟩
def r23 : Entry := ⟨20, true, true, [(3, 1)], 21, [[0, 1]], [36, 6], [], .base [.fetchR, .plain 1, .fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r24 : Entry := ⟨21, true, true, [(2, 1)], 22, [[0, 1], [10]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r25 : Entry := ⟨22, true, true, [(2, 1), (0, 1)], 22, [[0, 1], [3, 0, 1]], [35, 6], [(0, 2), (3, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r26 : Entry := ⟨22, true, true, [(0, 0), (0, 1)], 23, [[0, 0, 1]], [55], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 5, .fetchL, .plain 46]⟩
def r27 : Entry := ⟨23, true, true, [(0, 2)], 24, [[10], [0, 1]], [203, 12], [], .base [.fetchL, .sweep 2, .fetchR, .plain 16, .fetchR, .plain 20, .sweep 0, .fetchL, .plain 13, .fetchL, .plain 154]⟩
def r28 : Entry := ⟨24, true, true, [(5, 1), (2, 1)], 25, [[0, 1], [0, 0, 1]], [56, 7], [], .base [.fetchR, .plain 2, .fetchR, .plain 2, .fetchL, .plain 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchR, .plain 1, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r29 : Entry := ⟨25, true, true, [(5, 0), (0, 1)], 26, [[22], [0, 0, 1]], [271], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 15, .fetchL, .plain 231]⟩
def r30 : Entry := ⟨26, true, true, [(5, 1), (2, 1)], 27, [[0, 1], [0, 0, 1]], [50, 7], [], .base [.fetchR, .plain 2, .fetchR, .plain 2, .fetchL, .plain 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchR, .plain 1, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r31 : Entry := ⟨27, true, true, [(2, 1), (0, 1)], 28, [[0, 1], [10], [0, 0, 1]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r32 : Entry := ⟨28, true, true, [(2, 1), (0, 1), (0, 1)], 28, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [35, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r33 : Entry := ⟨28, true, true, [(1, 0), (0, 1), (0, 1)], 29, [[0, 0, 1], [0, 0, 0, 1]], [74], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 10, .fetchL, .plain 59]⟩
def r34 : Entry := ⟨29, true, true, [(4, 1), (2, 1)], 30, [[9], [0, 1], [0, 0, 1]], [136, 12], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 35, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 9, .fetchL, .plain 44]⟩
def r35 : Entry := ⟨30, true, true, [(0, 1), (2, 1), (0, 1)], 31, [[0, 1, 1], [10], [0, 0, 0, 1]], [21, 1, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .sweep 1, .fetchL, .plain 3]⟩
def r36 : Entry := ⟨31, true, true, [(3, 1), (0, 1), (0, 1)], 32, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [24, 6], [], .base [.fetchR, .plain 1, .fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 1, .fetchL, .plain 4]⟩
def r37 : Entry := ⟨32, true, true, [(2, 1), (0, 1), (0, 1)], 32, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [23, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 1, .fetchL, .plain 4]⟩
def r38 : Entry := ⟨32, true, true, [(1, 0), (0, 1), (0, 1)], 33, [[0, 0, 1], [0, 0, 0, 1]], [40], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 8, .fetchL, .plain 27]⟩
def r39 : Entry := ⟨33, true, true, [(2, 1), (2, 1)], 34, [[0, 1], [0, 0, 1]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 17]⟩
def r40 : Entry := ⟨34, true, true, [(2, 1), (0, 1)], 35, [[0, 1], [0, 0, 1]], [53, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 6, .fetchL, .plain 29]⟩
def r41 : Entry := ⟨35, true, true, [(2, 1), (0, 1)], 36, [[0, 1], [10], [0, 0, 1]], [53, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 6, .fetchL, .plain 29]⟩
def r42 : Entry := ⟨36, true, true, [(2, 1), (0, 1), (0, 1)], 36, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [53, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 6, .fetchL, .plain 29]⟩
def r43 : Entry := ⟨36, true, true, [(0, 0), (0, 1), (0, 1)], 37, [[9], [0, 0, 1], [0, 0, 0, 1]], [115], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 8, .fetchL, .plain 103]⟩
def r44 : Entry := ⟨37, true, true, [(0, 1), (2, 1), (2, 1)], 38, [[0, 1, 1], [0, 0, 0, 1]], [21, 1, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .sweep 1, .fetchL, .plain 3]⟩
def r45 : Entry := ⟨38, true, true, [(3, 1), (0, 1)], 25, [[0, 1], [0, 0, 1]], [42, 6], [], .base [.fetchR, .plain 1, .fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r46 : Entry := ⟨25, true, true, [(2, 1), (0, 1)], 39, [[0, 1], [10], [0, 0, 1]], [41, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r47 : Entry := ⟨39, true, true, [(2, 1), (0, 1), (0, 1)], 39, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [41, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r48 : Entry := ⟨39, true, true, [(0, 0), (0, 1), (0, 1)], 29, [[0, 0, 1], [0, 0, 0, 1]], [69], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 6, .fetchL, .plain 59]⟩
def r49 : Entry := ⟨36, true, true, [(1, 0), (0, 1), (0, 1)], 40, [[12], [0, 0, 1], [0, 0, 0, 1]], [152], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 13, .fetchL, .plain 134]⟩
def r50 : Entry := ⟨40, true, true, [(0, 1), (2, 1), (2, 1)], 41, [[0, 1, 1], [0, 0, 0, 1]], [21, 1, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .sweep 1, .fetchL, .plain 3]⟩
def r51 : Entry := ⟨41, true, true, [(3, 1), (0, 1)], 27, [[0, 1], [0, 0, 1]], [36, 6], [], .base [.fetchR, .plain 1, .fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r52 : Entry := ⟨28, true, true, [(0, 0), (0, 1), (0, 1)], 42, [[0, 0, 1], [0, 0, 0, 1]], [55], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 5, .fetchL, .plain 46]⟩
def r53 : Entry := ⟨42, true, true, [(2, 1), (2, 1)], 43, [[0, 1], [0, 0, 1]], [53, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 35]⟩
def r54 : Entry := ⟨43, true, true, [(2, 1), (0, 1)], 44, [[0, 1], [0, 0, 1]], [65, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 8, .fetchL, .plain 39]⟩
def r55 : Entry := ⟨44, true, true, [(2, 1), (0, 1)], 45, [[0, 1], [10], [0, 0, 1]], [65, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 8, .fetchL, .plain 39]⟩
def r56 : Entry := ⟨45, true, true, [(2, 1), (0, 1), (0, 1)], 45, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [65, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 8, .fetchL, .plain 39]⟩
def r57 : Entry := ⟨45, true, true, [(0, 0), (0, 1), (0, 1)], 37, [[12], [0, 0, 1], [0, 0, 0, 1]], [173], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 10, .fetchL, .plain 159]⟩
def r58 : Entry := ⟨32, true, true, [(0, 0), (0, 1), (0, 1)], 46, [[0, 0, 1], [0, 0, 0, 1]], [27], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 3, .fetchL, .plain 20]⟩
def r59 : Entry := ⟨46, true, true, [(2, 1), (2, 1)], 47, [[0, 1], [0, 0, 1]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 17]⟩
def r60 : Entry := ⟨47, true, true, [(2, 1), (0, 1)], 48, [[0, 1], [0, 0, 1]], [47, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r61 : Entry := ⟨48, true, true, [(2, 1), (0, 1)], 49, [[0, 1], [10], [0, 0, 1]], [47, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r62 : Entry := ⟨49, true, true, [(2, 1), (0, 1), (0, 1)], 49, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [47, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r63 : Entry := ⟨49, true, true, [(1, 0), (0, 1), (0, 1)], 37, [[9], [0, 0, 1], [0, 0, 0, 1]], [120], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 12, .fetchL, .plain 103]⟩
def r64 : Entry := ⟨39, true, true, [(1, 0), (0, 1), (0, 1)], 40, [[9], [0, 0, 1], [0, 0, 0, 1]], [100], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 11, .fetchL, .plain 84]⟩
def r65 : Entry := ⟨45, true, true, [(1, 0), (0, 1), (0, 1)], 40, [[15], [0, 0, 1], [0, 0, 0, 1]], [216], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 15, .fetchL, .plain 196]⟩
def r66 : Entry := ⟨49, true, true, [(0, 0), (0, 1), (0, 1)], 40, [[9], [0, 0, 1], [0, 0, 0, 1]], [95], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 7, .fetchL, .plain 84]⟩
def r67 : Entry := ⟨40, true, true, [(3, 2), (1, 2), (1, 0)], 50, [[1, 1, 1]], [103, 2, 12], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 27, .fetchR, .plain 29, .sweep 0, .fetchL, .plain 1, .sweep 3, .fetchL, .plain 1, .fetchL, .plain 7, .fetchL, .plain 29]⟩
def r68 : Entry := ⟨50, true, true, [(2, 1)], 51, [[10], [0, 1]], [125], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 2, .fetchR, .plain 10, .fetchL, .plain 108]⟩
def r69 : Entry := ⟨51, true, true, [(5, 1), (2, 1)], 52, [[0, 1], [0, 0, 1]], [56, 7], [], .base [.fetchR, .plain 2, .fetchR, .plain 2, .fetchL, .plain 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchR, .plain 1, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r70 : Entry := ⟨52, true, true, [(5, 0), (0, 1)], 53, [[22], [0, 0, 1]], [271], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 5, .fetchR, .plain 15, .fetchL, .plain 231]⟩
def r71 : Entry := ⟨53, true, true, [(5, 1), (2, 1)], 54, [[0, 1], [0, 0, 1]], [50, 7], [], .base [.fetchR, .plain 2, .fetchR, .plain 2, .fetchL, .plain 2, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchR, .plain 1, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r72 : Entry := ⟨54, true, true, [(2, 1), (0, 1)], 55, [[0, 1], [10], [0, 0, 1]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r73 : Entry := ⟨55, true, true, [(2, 1), (0, 1), (0, 1)], 55, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [35, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r74 : Entry := ⟨55, true, true, [(1, 0), (0, 1), (0, 1)], 56, [[0, 0, 1], [0, 0, 0, 1]], [74], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 10, .fetchL, .plain 59]⟩
def r75 : Entry := ⟨56, true, true, [(4, 1), (2, 1)], 57, [[9], [0, 1], [0, 0, 1]], [136, 12], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 35, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 9, .fetchL, .plain 44]⟩
def r76 : Entry := ⟨57, true, true, [(0, 1), (2, 1), (0, 1)], 58, [[0, 1, 1], [10], [0, 0, 0, 1]], [21, 1, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .sweep 1, .fetchL, .plain 3]⟩
def r77 : Entry := ⟨58, true, true, [(3, 1), (0, 1), (0, 1)], 59, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [24, 6], [], .base [.fetchR, .plain 1, .fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 1, .fetchL, .plain 4]⟩
def r78 : Entry := ⟨59, true, true, [(2, 1), (0, 1), (0, 1)], 59, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [23, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 1, .fetchL, .plain 4]⟩
def r79 : Entry := ⟨59, true, true, [(1, 0), (0, 1), (0, 1)], 60, [[0, 0, 1], [0, 0, 0, 1]], [40], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 8, .fetchL, .plain 27]⟩
def r80 : Entry := ⟨60, true, true, [(2, 1), (2, 1)], 61, [[0, 1], [0, 0, 1]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 17]⟩
def r81 : Entry := ⟨61, true, true, [(2, 1), (0, 1)], 62, [[0, 1], [0, 0, 1]], [53, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 6, .fetchL, .plain 29]⟩
def r82 : Entry := ⟨62, true, true, [(2, 1), (0, 1)], 63, [[0, 1], [10], [0, 0, 1]], [53, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 6, .fetchL, .plain 29]⟩
def r83 : Entry := ⟨63, true, true, [(2, 1), (0, 1), (0, 1)], 63, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [53, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 6, .fetchL, .plain 29]⟩
def r84 : Entry := ⟨63, true, true, [(0, 0), (0, 1), (0, 1)], 64, [[9], [0, 0, 1], [0, 0, 0, 1]], [115], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 8, .fetchL, .plain 103]⟩
def r85 : Entry := ⟨64, true, true, [(0, 1), (2, 1), (2, 1)], 65, [[0, 1, 1], [0, 0, 0, 1]], [21, 1, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .sweep 1, .fetchL, .plain 3]⟩
def r86 : Entry := ⟨65, true, true, [(3, 1), (0, 1)], 52, [[0, 1], [0, 0, 1]], [42, 6], [], .base [.fetchR, .plain 1, .fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r87 : Entry := ⟨52, true, true, [(2, 1), (0, 1)], 66, [[0, 1], [10], [0, 0, 1]], [41, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r88 : Entry := ⟨66, true, true, [(2, 1), (0, 1), (0, 1)], 66, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [41, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 4, .fetchL, .plain 19]⟩
def r89 : Entry := ⟨66, true, true, [(0, 0), (0, 1), (0, 1)], 56, [[0, 0, 1], [0, 0, 0, 1]], [69], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 6, .fetchL, .plain 59]⟩
def r90 : Entry := ⟨63, true, true, [(1, 0), (0, 1), (0, 1)], 67, [[12], [0, 0, 1], [0, 0, 0, 1]], [152], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 13, .fetchL, .plain 134]⟩
def r91 : Entry := ⟨67, true, true, [(0, 1), (2, 1), (2, 1)], 68, [[0, 1, 1], [0, 0, 0, 1]], [21, 1, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .sweep 1, .fetchL, .plain 3]⟩
def r92 : Entry := ⟨68, true, true, [(3, 1), (0, 1)], 54, [[0, 1], [0, 0, 1]], [36, 6], [], .base [.fetchR, .plain 1, .fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 3, .fetchL, .plain 14]⟩
def r93 : Entry := ⟨55, true, true, [(0, 0), (0, 1), (0, 1)], 69, [[0, 0, 1], [0, 0, 0, 1]], [55], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 5, .fetchL, .plain 46]⟩
def r94 : Entry := ⟨69, true, true, [(2, 1), (2, 1)], 70, [[0, 1], [0, 0, 1]], [53, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 35]⟩
def r95 : Entry := ⟨70, true, true, [(2, 1), (0, 1)], 71, [[0, 1], [0, 0, 1]], [65, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 8, .fetchL, .plain 39]⟩
def r96 : Entry := ⟨71, true, true, [(2, 1), (0, 1)], 72, [[0, 1], [10], [0, 0, 1]], [65, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 8, .fetchL, .plain 39]⟩
def r97 : Entry := ⟨72, true, true, [(2, 1), (0, 1), (0, 1)], 72, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [65, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 8, .fetchL, .plain 39]⟩
def r98 : Entry := ⟨72, true, true, [(0, 0), (0, 1), (0, 1)], 64, [[12], [0, 0, 1], [0, 0, 0, 1]], [173], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 10, .fetchL, .plain 159]⟩
def r99 : Entry := ⟨59, true, true, [(0, 0), (0, 1), (0, 1)], 73, [[0, 0, 1], [0, 0, 0, 1]], [27], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 3, .fetchL, .plain 20]⟩
def r100 : Entry := ⟨73, true, true, [(2, 1), (2, 1)], 74, [[0, 1], [0, 0, 1]], [35, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 2, .fetchR, .plain 4, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 17]⟩
def r101 : Entry := ⟨74, true, true, [(2, 1), (0, 1)], 75, [[0, 1], [0, 0, 1]], [47, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r102 : Entry := ⟨75, true, true, [(2, 1), (0, 1)], 76, [[0, 1], [10], [0, 0, 1]], [47, 6], [], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r103 : Entry := ⟨76, true, true, [(2, 1), (0, 1), (0, 1)], 76, [[0, 1], [3, 0, 1], [0, 0, 0, 1]], [47, 6], [(0, 2), (3, 0), (0, 0)], .base [.fetchL, .sweep 2, .fetchR, .plain 6, .fetchL, .plain 1, .fetchL, .plain 1, .sweep 1, .fetchL, .plain 5, .fetchL, .plain 24]⟩
def r104 : Entry := ⟨76, true, true, [(1, 0), (0, 1), (0, 1)], 64, [[9], [0, 0, 1], [0, 0, 0, 1]], [120], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 12, .fetchL, .plain 103]⟩
def r105 : Entry := ⟨66, true, true, [(1, 0), (0, 1), (0, 1)], 67, [[9], [0, 0, 1], [0, 0, 0, 1]], [100], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 11, .fetchL, .plain 84]⟩
def r106 : Entry := ⟨72, true, true, [(1, 0), (0, 1), (0, 1)], 67, [[15], [0, 0, 1], [0, 0, 0, 1]], [216], [], .base [.fetchR, .fetchL, .plain 5, .fetchR, .plain 15, .fetchL, .plain 196]⟩
def r107 : Entry := ⟨76, true, true, [(0, 0), (0, 1), (0, 1)], 67, [[9], [0, 0, 1], [0, 0, 0, 1]], [95], [], .base [.fetchR, .fetchR, .plain 4, .fetchL, .plain 7, .fetchL, .plain 84]⟩

/-- The table. -/
def tab : Tab St where
  sw := [⟨false, .C, w1, w1, 2, w4, 1, 2⟩, ⟨false, .E, w1, w1, 1, w1, 1, 1⟩, ⟨true, .E, w1, w6, 1, w1, 1, 5⟩, ⟨false, .A, w1, w1, 2, w6, 1, 2⟩]
  shp := (.node 38 (.node 19 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf ⟨.A, [], []⟩) (.leaf ⟨.E, [(w0, false), (w1, true), (w2, false)], []⟩)) (.node 3 (.leaf ⟨.E, [(w3, false)], [(w4, true), (w5, false)]⟩) (.leaf ⟨.E, [(w6, false), (w1, true), (w7, false)], [(w8, false)]⟩))) (.node 6 (.node 5 (.leaf ⟨.E, [(w9, false)], [(w1, true), (w10, false), (w1, true), (w2, false)]⟩) (.leaf ⟨.E, [(w6, false), (w1, true), (w2, false)], [(w1, true), (w2, false)]⟩)) (.node 7 (.leaf ⟨.D, [(w11, false)], [(w4, true), (w5, false)]⟩) (.node 8 (.leaf ⟨.E, [(w12, false)], [(w4, true), (w5, false)]⟩) (.leaf ⟨.E, [(w6, false), (w1, true), (w2, false)], [(w4, true), (w5, false)]⟩))))) (.node 14 (.node 11 (.node 10 (.leaf ⟨.E, [(w13, false)], [(w1, true), (w14, false), (w4, true), (w5, false)]⟩) (.leaf ⟨.E, [(w13, false)], [(w1, true), (w10, false), (w1, true), (w15, false)]⟩)) (.node 12 (.leaf ⟨.E, [(w16, false)], [(w1, true), (w15, false)]⟩) (.node 13 (.leaf ⟨.E, [(w6, false), (w1, true)], [(w1, true), (w17, false)]⟩) (.leaf ⟨.D, [(w4, false)], [(w1, true), (w10, false), (w1, true), (w18, false)]⟩)))) (.node 16 (.node 15 (.leaf ⟨.E, [(w19, false)], [(w1, true), (w10, false), (w1, true), (w18, false)]⟩) (.leaf ⟨.E, [(w20, false)], [(w1, true), (w18, false)]⟩)) (.node 17 (.leaf ⟨.E, [(w21, false)], [(w1, true), (w22, false)]⟩) (.node 18 (.leaf ⟨.E, [(w21, false)], [(w1, true), (w23, false)]⟩) (.leaf ⟨.E, [(w21, false)], [(w1, true), (w10, false), (w1, true), (w24, false)]⟩)))))) (.node 28 (.node 23 (.node 21 (.node 20 (.leaf ⟨.E, [(w6, false), (w1, true), (w2, false)], [(w1, true), (w24, false)]⟩) (.leaf ⟨.D, [(w7, false)], [(w1, true), (w25, false)]⟩)) (.node 22 (.leaf ⟨.E, [(w13, false)], [(w1, true), (w26, false)]⟩) (.leaf ⟨.E, [(w13, false)], [(w1, true), (w10, false), (w1, true), (w27, false)]⟩))) (.node 25 (.node 24 (.leaf ⟨.E, [(w28, false)], [(w1, true), (w27, false)]⟩) (.leaf ⟨.E, [(w6, false), (w1, true), (w7, false)], [(w4, true), (w29, false)]⟩)) (.node 26 (.leaf ⟨.E, [(w9, false)], [(w1, true), (w14, false), (w4, true), (w29, false)]⟩) (.node 27 (.leaf ⟨.E, [(w6, false), (w1, true), (w2, false)], [(w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w13, false)], [(w1, true), (w14, false), (w4, true), (w29, false)]⟩))))) (.node 33 (.node 30 (.node 29 (.leaf ⟨.E, [(w13, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w16, false)], [(w1, true), (w4, true), (w29, false)]⟩)) (.node 31 (.leaf ⟨.E, [(w6, false), (w1, true)], [(w1, true), (w14, false), (w4, true), (w29, false)]⟩) (.node 32 (.leaf ⟨.D, [(w4, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w19, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w29, false)]⟩)))) (.node 35 (.node 34 (.leaf ⟨.E, [(w30, false)], [(w1, true), (w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w3, false)], [(w1, true), (w31, false), (w4, true), (w29, false)]⟩)) (.node 36 (.leaf ⟨.E, [(w3, false)], [(w1, true), (w14, false), (w4, true), (w29, false)]⟩) (.node 37 (.leaf ⟨.E, [(w3, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w6, false), (w1, true), (w7, false)], [(w1, true), (w4, true), (w29, false)]⟩))))))) (.node 57 (.node 47 (.node 42 (.node 40 (.node 39 (.leaf ⟨.D, [(w32, false)], [(w1, true), (w31, false), (w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w9, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w29, false)]⟩)) (.node 41 (.leaf ⟨.E, [(w6, false), (w1, true), (w2, false)], [(w1, true), (w4, true), (w29, false)]⟩) (.leaf ⟨.D, [(w7, false)], [(w1, true), (w31, false), (w4, true), (w29, false)]⟩))) (.node 44 (.node 43 (.leaf ⟨.E, [(w28, false)], [(w1, true), (w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w33, false)], [(w1, true), (w31, false), (w4, true), (w29, false)]⟩)) (.node 45 (.leaf ⟨.E, [(w33, false)], [(w1, true), (w14, false), (w4, true), (w29, false)]⟩) (.node 46 (.leaf ⟨.E, [(w33, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w20, false)], [(w1, true), (w4, true), (w29, false)]⟩))))) (.node 52 (.node 49 (.node 48 (.leaf ⟨.E, [(w21, false)], [(w1, true), (w31, false), (w4, true), (w29, false)]⟩) (.leaf ⟨.E, [(w21, false)], [(w1, true), (w14, false), (w4, true), (w29, false)]⟩)) (.node 50 (.leaf ⟨.E, [(w21, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w29, false)]⟩) (.node 51 (.leaf ⟨.E, [(w21, false)], [(w1, false), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w6, false), (w1, true), (w7, false)], [(w4, true), (w34, false)]⟩)))) (.node 54 (.node 53 (.leaf ⟨.E, [(w9, false)], [(w1, true), (w14, false), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w6, false), (w1, true), (w2, false)], [(w4, true), (w34, false)]⟩)) (.node 55 (.leaf ⟨.E, [(w13, false)], [(w1, true), (w14, false), (w4, true), (w34, false)]⟩) (.node 56 (.leaf ⟨.E, [(w13, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w16, false)], [(w1, true), (w4, true), (w34, false)]⟩)))))) (.node 67 (.node 62 (.node 59 (.node 58 (.leaf ⟨.E, [(w6, false), (w1, true)], [(w1, true), (w14, false), (w4, true), (w34, false)]⟩) (.leaf ⟨.D, [(w4, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w34, false)]⟩)) (.node 60 (.leaf ⟨.E, [(w19, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w34, false)]⟩) (.node 61 (.leaf ⟨.E, [(w30, false)], [(w1, true), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w3, false)], [(w1, true), (w31, false), (w4, true), (w34, false)]⟩)))) (.node 64 (.node 63 (.leaf ⟨.E, [(w3, false)], [(w1, true), (w14, false), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w3, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w34, false)]⟩)) (.node 65 (.leaf ⟨.E, [(w6, false), (w1, true), (w7, false)], [(w1, true), (w4, true), (w34, false)]⟩) (.node 66 (.leaf ⟨.D, [(w32, false)], [(w1, true), (w31, false), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w9, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w34, false)]⟩))))) (.node 72 (.node 69 (.node 68 (.leaf ⟨.E, [(w6, false), (w1, true), (w2, false)], [(w1, true), (w4, true), (w34, false)]⟩) (.leaf ⟨.D, [(w7, false)], [(w1, true), (w31, false), (w4, true), (w34, false)]⟩)) (.node 70 (.leaf ⟨.E, [(w28, false)], [(w1, true), (w4, true), (w34, false)]⟩) (.node 71 (.leaf ⟨.E, [(w33, false)], [(w1, true), (w31, false), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w33, false)], [(w1, true), (w14, false), (w4, true), (w34, false)]⟩)))) (.node 74 (.node 73 (.leaf ⟨.E, [(w33, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w20, false)], [(w1, true), (w4, true), (w34, false)]⟩)) (.node 75 (.leaf ⟨.E, [(w21, false)], [(w1, true), (w31, false), (w4, true), (w34, false)]⟩) (.node 76 (.leaf ⟨.E, [(w21, false)], [(w1, true), (w14, false), (w4, true), (w34, false)]⟩) (.leaf ⟨.E, [(w21, false)], [(w1, true), (w10, false), (w1, true), (w4, true), (w34, false)]⟩))))))))
  tbl := (.node 54 (.node 27 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf r0) (.node 2 (.leaf r1) (.leaf r2))) (.node 4 (.leaf r3) (.node 5 (.leaf r4) (.leaf r5)))) (.node 9 (.node 7 (.leaf r6) (.node 8 (.leaf r7) (.leaf r8))) (.node 11 (.node 10 (.leaf r9) (.leaf r10)) (.node 12 (.leaf r11) (.leaf r12))))) (.node 20 (.node 16 (.node 14 (.leaf r13) (.node 15 (.leaf r14) (.leaf r15))) (.node 18 (.node 17 (.leaf r16) (.leaf r17)) (.node 19 (.leaf r18) (.leaf r19)))) (.node 23 (.node 21 (.leaf r20) (.node 22 (.leaf r21) (.leaf r22))) (.node 25 (.node 24 (.leaf r23) (.leaf r24)) (.node 26 (.leaf r25) (.leaf r26)))))) (.node 40 (.node 33 (.node 30 (.node 28 (.leaf r27) (.node 29 (.leaf r28) (.leaf r29))) (.node 31 (.leaf r30) (.node 32 (.leaf r31) (.leaf r32)))) (.node 36 (.node 34 (.leaf r33) (.node 35 (.leaf r34) (.leaf r35))) (.node 38 (.node 37 (.leaf r36) (.leaf r37)) (.node 39 (.leaf r38) (.leaf r39))))) (.node 47 (.node 43 (.node 41 (.leaf r40) (.node 42 (.leaf r41) (.leaf r42))) (.node 45 (.node 44 (.leaf r43) (.leaf r44)) (.node 46 (.leaf r45) (.leaf r46)))) (.node 50 (.node 48 (.leaf r47) (.node 49 (.leaf r48) (.leaf r49))) (.node 52 (.node 51 (.leaf r50) (.leaf r51)) (.node 53 (.leaf r52) (.leaf r53))))))) (.node 81 (.node 67 (.node 60 (.node 57 (.node 55 (.leaf r54) (.node 56 (.leaf r55) (.leaf r56))) (.node 58 (.leaf r57) (.node 59 (.leaf r58) (.leaf r59)))) (.node 63 (.node 61 (.leaf r60) (.node 62 (.leaf r61) (.leaf r62))) (.node 65 (.node 64 (.leaf r63) (.leaf r64)) (.node 66 (.leaf r65) (.leaf r66))))) (.node 74 (.node 70 (.node 68 (.leaf r67) (.node 69 (.leaf r68) (.leaf r69))) (.node 72 (.node 71 (.leaf r70) (.leaf r71)) (.node 73 (.leaf r72) (.leaf r73)))) (.node 77 (.node 75 (.leaf r74) (.node 76 (.leaf r75) (.leaf r76))) (.node 79 (.node 78 (.leaf r77) (.leaf r78)) (.node 80 (.leaf r79) (.leaf r80)))))) (.node 94 (.node 87 (.node 84 (.node 82 (.leaf r81) (.node 83 (.leaf r82) (.leaf r83))) (.node 85 (.leaf r84) (.node 86 (.leaf r85) (.leaf r86)))) (.node 90 (.node 88 (.leaf r87) (.node 89 (.leaf r88) (.leaf r89))) (.node 92 (.node 91 (.leaf r90) (.leaf r91)) (.node 93 (.leaf r92) (.leaf r93))))) (.node 101 (.node 97 (.node 95 (.leaf r94) (.node 96 (.leaf r95) (.leaf r96))) (.node 99 (.node 98 (.leaf r97) (.leaf r98)) (.node 100 (.leaf r99) (.leaf r100)))) (.node 104 (.node 102 (.leaf r101) (.node 103 (.leaf r102) (.leaf r103))) (.node 106 (.node 105 (.leaf r104) (.leaf r105)) (.node 107 (.leaf r106) (.leaf r107))))))))
  cand := (.node 54 (.node 27 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf [1]) (.node 2 (.leaf [2]) (.leaf [3]))) (.node 4 (.leaf [4]) (.node 5 (.leaf [5]) (.leaf [6])))) (.node 9 (.node 7 (.leaf [7]) (.node 8 (.leaf [8]) (.leaf [9]))) (.node 11 (.node 10 (.leaf [10, 11]) (.leaf [10, 11])) (.node 12 (.leaf [12]) (.leaf [13]))))) (.node 20 (.node 16 (.node 14 (.leaf [14]) (.node 15 (.leaf [15, 16]) (.leaf [15, 16]))) (.node 18 (.node 17 (.leaf [17]) (.leaf [18])) (.node 19 (.leaf [19]) (.leaf [20, 21])))) (.node 23 (.node 21 (.leaf [20, 21]) (.node 22 (.leaf [22]) (.leaf [23]))) (.node 25 (.node 24 (.leaf [24]) (.leaf [25, 26])) (.node 26 (.leaf [25, 26]) (.leaf [27])))))) (.node 40 (.node 33 (.node 30 (.node 28 (.leaf [28]) (.node 29 (.leaf [29, 46]) (.leaf [30]))) (.node 31 (.leaf [31]) (.node 32 (.leaf [32, 33, 52]) (.leaf [32, 33, 52])))) (.node 36 (.node 34 (.leaf [34]) (.node 35 (.leaf [35]) (.leaf [36]))) (.node 38 (.node 37 (.leaf [37, 38, 58]) (.leaf [37, 38, 58])) (.node 39 (.leaf [39]) (.leaf [40]))))) (.node 47 (.node 43 (.node 41 (.leaf [41]) (.node 42 (.leaf [42, 43, 49]) (.leaf [42, 43, 49]))) (.node 45 (.node 44 (.leaf [44]) (.leaf [45])) (.node 46 (.leaf [29, 46]) (.leaf [47, 48, 64])))) (.node 50 (.node 48 (.leaf [47, 48, 64]) (.node 49 (.leaf [34]) (.leaf [50, 67]))) (.node 52 (.node 51 (.leaf [51]) (.leaf [31])) (.node 53 (.leaf [53]) (.leaf [54]))))))) (.node 81 (.node 67 (.node 60 (.node 57 (.node 55 (.leaf [55]) (.node 56 (.leaf [56, 57, 65]) (.leaf [56, 57, 65]))) (.node 58 (.leaf [44]) (.node 59 (.leaf [59]) (.leaf [60])))) (.node 63 (.node 61 (.leaf [61]) (.node 62 (.leaf [62, 63, 66]) (.leaf [62, 63, 66]))) (.node 65 (.node 64 (.leaf [44]) (.leaf [50, 67])) (.node 66 (.leaf [50, 67]) (.leaf [50, 67]))))) (.node 74 (.node 70 (.node 68 (.leaf [68]) (.node 69 (.leaf [69]) (.leaf [70, 87]))) (.node 72 (.node 71 (.leaf [71]) (.leaf [72])) (.node 73 (.leaf [73, 74, 93]) (.leaf [73, 74, 93])))) (.node 77 (.node 75 (.leaf [75]) (.node 76 (.leaf [76]) (.leaf [77]))) (.node 79 (.node 78 (.leaf [78, 79, 99]) (.leaf [78, 79, 99])) (.node 80 (.leaf [80]) (.leaf [81])))))) (.node 95 (.node 88 (.node 84 (.node 82 (.leaf [82]) (.node 83 (.leaf [83, 84, 90]) (.leaf [83, 84, 90]))) (.node 86 (.node 85 (.leaf [85]) (.leaf [86])) (.node 87 (.leaf [70, 87]) (.leaf [88, 89, 105])))) (.node 91 (.node 89 (.leaf [88, 89, 105]) (.node 90 (.leaf [75]) (.leaf [91]))) (.node 93 (.node 92 (.leaf [92]) (.leaf [72])) (.node 94 (.leaf [94]) (.leaf [95]))))) (.node 102 (.node 98 (.node 96 (.leaf [96]) (.node 97 (.leaf [97, 98, 106]) (.leaf [97, 98, 106]))) (.node 100 (.node 99 (.leaf [85]) (.leaf [100])) (.node 101 (.leaf [101]) (.leaf [102])))) (.node 105 (.node 103 (.leaf [103, 104, 107]) (.node 104 (.leaf [103, 104, 107]) (.leaf [85]))) (.node 107 (.node 106 (.leaf [91]) (.leaf [91])) (.node 108 (.leaf [91]) (.leaf [0]))))))))
  N := 108

theorem sw_ok : tab.sw.all (Sweep.ok trans) = true := by decide +kernel

/-! Every rule holds. -/
theorem u0 : tab.Upto trans 0 := Tab.upto_zero
theorem u1 : tab.Upto trans 25 := .next (lo := 0) (n := 25) u0 sw_ok (by decide +kernel) rfl
theorem u2 : tab.Upto trans 50 := .next (lo := 25) (n := 25) u1 sw_ok (by decide +kernel) rfl
theorem u3 : tab.Upto trans 75 := .next (lo := 50) (n := 25) u2 sw_ok (by decide +kernel) rfl
theorem u4 : tab.Upto trans 100 := .next (lo := 75) (n := 25) u3 sw_ok (by decide +kernel) rfl
theorem u5 : tab.Upto trans 108 := .next (lo := 100) (n := 8) u4 sw_ok (by decide +kernel) rfl

/-! The run, 1024 uses of rules at a time. -/
def s0 : RT.St := tab.start
theorem h0 : tab.Reached trans .A s0 := Tab.reached_start (by decide +kernel)
def s1 : RT.St := after% tab.stage 10 s0
theorem h1 : tab.Reached trans .A s1 := h0.stage u5 10 (by decide +kernel)
def s2 : RT.St := after% tab.stage 10 s1
theorem h2 : tab.Reached trans .A s2 := h1.stage u5 10 (by decide +kernel)
def s3 : RT.St := after% tab.stage 10 s2
theorem h3 : tab.Reached trans .A s3 := h2.stage u5 10 (by decide +kernel)
def s4 : RT.St := after% tab.stage 10 s3
theorem h4 : tab.Reached trans .A s4 := h3.stage u5 10 (by decide +kernel)
def s5 : RT.St := after% tab.stage 10 s4
theorem h5 : tab.Reached trans .A s5 := h4.stage u5 10 (by decide +kernel)
def s6 : RT.St := after% tab.stage 10 s5
theorem h6 : tab.Reached trans .A s6 := h5.stage u5 10 (by decide +kernel)
def s7 : RT.St := after% tab.stage 10 s6
theorem h7 : tab.Reached trans .A s7 := h6.stage u5 10 (by decide +kernel)
def s8 : RT.St := after% tab.stage 10 s7
theorem h8 : tab.Reached trans .A s8 := h7.stage u5 10 (by decide +kernel)
def s9 : RT.St := after% tab.stage 10 s8
theorem h9 : tab.Reached trans .A s9 := h8.stage u5 10 (by decide +kernel)
def s10 : RT.St := after% tab.stage 10 s9
theorem h10 : tab.Reached trans .A s10 := h9.stage u5 10 (by decide +kernel)
def s11 : RT.St := after% tab.stage 10 s10
theorem h11 : tab.Reached trans .A s11 := h10.stage u5 10 (by decide +kernel)
def s12 : RT.St := after% tab.stage 10 s11
theorem h12 : tab.Reached trans .A s12 := h11.stage u5 10 (by decide +kernel)
def s13 : RT.St := after% tab.stage 10 s12
theorem h13 : tab.Reached trans .A s13 := h12.stage u5 10 (by decide +kernel)
def s14 : RT.St := after% tab.stage 10 s13
theorem h14 : tab.Reached trans .A s14 := h13.stage u5 10 (by decide +kernel)
def s15 : RT.St := after% tab.stage 10 s14
theorem h15 : tab.Reached trans .A s15 := h14.stage u5 10 (by decide +kernel)
def s16 : RT.St := after% tab.stage 10 s15
theorem h16 : tab.Reached trans .A s16 := h15.stage u5 10 (by decide +kernel)
def s17 : RT.St := after% tab.stage 10 s16
theorem h17 : tab.Reached trans .A s17 := h16.stage u5 10 (by decide +kernel)
def s18 : RT.St := after% tab.stage 10 s17
theorem h18 : tab.Reached trans .A s18 := h17.stage u5 10 (by decide +kernel)
def s19 : RT.St := after% tab.stage 10 s18
theorem h19 : tab.Reached trans .A s19 := h18.stage u5 10 (by decide +kernel)
def s20 : RT.St := after% tab.stage 10 s19
theorem h20 : tab.Reached trans .A s20 := h19.stage u5 10 (by decide +kernel)
def s21 : RT.St := after% tab.stage 10 s20
theorem h21 : tab.Reached trans .A s21 := h20.stage u5 10 (by decide +kernel)
def s22 : RT.St := after% tab.stage 10 s21
theorem h22 : tab.Reached trans .A s22 := h21.stage u5 10 (by decide +kernel)
def s23 : RT.St := after% tab.stage 10 s22
theorem h23 : tab.Reached trans .A s23 := h22.stage u5 10 (by decide +kernel)
def s24 : RT.St := after% tab.stage 10 s23
theorem h24 : tab.Reached trans .A s24 := h23.stage u5 10 (by decide +kernel)
def s25 : RT.St := after% tab.stage 10 s24
theorem h25 : tab.Reached trans .A s25 := h24.stage u5 10 (by decide +kernel)
def s26 : RT.St := after% tab.stage 10 s25
theorem h26 : tab.Reached trans .A s26 := h25.stage u5 10 (by decide +kernel)
def s27 : RT.St := after% tab.stage 10 s26
theorem h27 : tab.Reached trans .A s27 := h26.stage u5 10 (by decide +kernel)

/-- **The machine does not halt in its first 10^970 steps** (kernel). -/
theorem long_run : ∃ c, steps (10 ^ 970) init = some c := h27.runs _ (by decide +kernel)

end H20053.LongKernel
