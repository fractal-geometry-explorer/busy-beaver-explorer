import GrownRow
import Shield

/-!
# The digits of the new counter: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every step.  The theorems are in GrownRow.lean and GrownCounter.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Strings and programs -/

def mw0 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def mw1 : Mark := ⟨bs 100 0xbfabbfeabfafeababbfeaabaa, bs 104 0xbfabbfeabfafeababbfeaababf, bs 102 0x2feaeffaafebfaaeaeffaafeaa, bs 106 0x2feaeffaafebfaaeaeffaafeabf⟩

def mw2 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def mw3 : Mark := ⟨bs 116 0xbfbfeabfefeaeaeaeffaaffbfabaa, bs 120 0xbfbfeabfefeaeaeaeffaaffbfababf, bs 118 0x2feffaaffbfabababbfeabfefefeaa, bs 122
    0x2feffaaffbfabababbfeabfefefeabf⟩

def mw4 : Mark := ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩

def mw5 : Mark := ⟨bs 56 0xaaffbfbfeaabaa, bs 60 0xaaffbfbfeaababf, bs 58 0x2abfefeffaafeaa, bs 62 0x2abfefeffaafeabf⟩

def mw6 : Mark := ⟨bs 74 0x2feffaaffbfbfeaabaa, bs 78 0x2feffaaffbfbfeaababf, bs 76 0xbfbfeabfefeffaafeaa, bs 80 0xbfbfeabfefeffaafeabf⟩

def mw7 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def iw0 : List Bool := bs 52 0xaaffbfbfaaeff

def iw1 : List Bool := bs 60 0xbfbfaffaaffaaff

def iw2 : List Bool := bs 78 0x2fefebfeabfefeffaaff

def iw3 : List Bool := bs 26 0x2feaeff

def iw4 : List Bool := bs 50 0x2feffaaffaaff

def iw5 : List Bool := bs 34 0x2abfefeff

def iw6 : List Bool := bs 78 0x2abfeabfefeffbfbfaff

def iw7 : List Bool := bs 32 0xaaffaaff

def iw8 : List Bool := bs 18 0x2feff

def iw9 : List Bool := bs 26 0x2abfaff

def iw10 : List Bool := bs 16 0xaaff

def iw11 : List Bool := bs 122 0x2feaeffaafebfaaeaeffbfbfaaeaeff

def iw12 : List Bool := bs 60 0xaaffbfbfaaeaeff

def iw13 : List Bool := bs 32 0xaaaeaeff

def iw14 : List Bool := bs 28 0xbfbfaff

def iw15 : List Bool := bs 34 0x2feffaaff

def iw16 : List Bool := bs 24 0xaaaeff

def iw17 : List Bool := bs 44 0xaafebfefeff

def iw18 : List Bool := bs 86 0x2feffaaffbfbfefeffaaff

def iw19 : List Bool := bs 36 0xbfbfefeff

def iw20 : List Bool := bs 44 0xbfbfefeaeff

def iw21 : List Bool := bs 78 0x2abfefeffbfbfaaeaeff

def rs0 : List Bool :=   bs 76 0xfebfefffbfabfaebaeb

def rs1 : List Bool :=   bs 70 0x1f7df7df7ffff1fc1f

def rs2 : List Bool :=   bs 78 0x2feabbfeaaaaebaebaeb

def rk0 : Kind :=   .third ⟨bs 42 0x2feabbfeaaa, bs 68 0xabbfaaeffbfabfaeb, bs 67 0x3efbeffffe3f83efe⟩ [] 4

def rc0 : Cell :=   ⟨[], 0, (bs 56 0xbfbfebfafeffab), [.go [1, 2] 2, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 46 0x3faffabfeaab) (gs 9) [1] rs0 rs1 1 rs2 rk0⟩

def rs3 : List Bool :=   bs 74 0x3faffabafefefebabab

def rs4 : List Bool :=   bs 66 0x3fabfafebfbfefeab

def rp0 : List Op :=   (List.flatten [gs 4, [.go [] 1, .go [] 0, .go [] 1, .go [] 0, .go [1] 2, .ink 2 iw0, .go [] 0, .go [1] 2, .go [] 0, .go [] 1], gs 3, [.ink 1 iw1],
    gs 5, [.go [1] 2,     .lev 4 mw0, .go [] 0]])

def rk1 : Kind :=   .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [] 0

def rc1 : Cell :=   ⟨[2], 2, rs3, (List.flatten [[.go [1] 3], gs 8]), .turn (bs 58 0x2feffaaffbfabab) rs4 rp0 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs5 : List Bool :=   bs 72 0xfebfeaebfabafeffab

def rs6 : List Bool :=   bs 66 0x3faabfabfaebfebab

def rp1 : List Op :=   (List.flatten [gs 3, [.go [] 1], gs 6, [.go [] 1, .ink 1 iw2], gs 4, [.go [1] 2, .ink 2 iw3, .go [] 0]])

def rc2 : Cell :=   ⟨[2], 2, rs5, [.go [] 0, .go [] 0, .go [1] 3], .turn (bs 32 0xaaffbfab) rs6 rp1 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def ro0 : LOp :=   .far 0 (bs 53 0xf8fe0ffe3f83e) [1] (bs 60 0xbfaaeffbfabbfeb)

def rl0 : List LOp :=   [ro0]

def rk2 : Kind :=   .fast [] rl0 (bs 60 0xbfaaeffbfabbfeb) 0 0 1

def rc3 : Cell :=   ⟨[1], 0, (bs 58 0x2fefffeafebabab), (List.flatten [[.go [2] 2], gs 4]), .turn (bs 40 0xaaffbfabab) (bs 52 0xfebfeaebfbfab) (gs 3) [1] (bs 58
    0x3faffbffefeaeff) (bs 52     0x7c7f07ff1fc1f) 1 (bs 60 0xbfaaeffbfabbfeb) rk2⟩

def rc4 : Cell :=   ⟨[], 0, (bs 38 0x2bfafeffab), [.go [0] 2, .go [] 0, .go [1] 2], .turn (bs 32 0xaaffbfab) (bs 28 0xfffaaab) [.go [] 0] [1] (bs 26 0x3ffeabf) (bs 20
    0x7dfff) 0 (bs 20     0xaaaeb) rk1⟩

def rs7 : List Bool :=   bs 76 0xfffaafefeffaaffaaff

def rs8 : List Bool :=   bs 70 0x1f1fff1fff01ffdfff

def rs9 : List Bool :=   bs 70 0x2aabbfbfeabfeabfeb

def ro1 : LOp :=   .run [.go [] 0, .ink 1 iw4] 12 (bs 10 0x3eb) 13

def ro2 : LOp :=   .run [.go [] 0] 12 (bs 34 0x2feabfaeb) 12

def ro3 : LOp :=   .far 0 (bs 27 0x3efbffe) [0] (bs 26 0x2aabaeb)

def rl1 : List LOp :=   [ro1, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, ro2, ro3]

def rk3 : Kind :=   .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ rl1 1

def rc5 : Cell :=   ⟨[2], 2, (bs 56 0xfebfefefebabab), [.go [1] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0], .turn (bs 40 0xaaffbfabab) (bs 54 0x3faafeabffebab)
    (List.flatten     [[.go [] 0, .go [1] 2], gs 3]) [1] rs7 rs8 0 rs9 rk3⟩

def rs10 : List Bool :=   bs 92 0xfffaafeabfefeffaaffbfab

def rs11 : List Bool :=   bs 87 0x7f07ff1fff01ffc7ffdfff

def rs12 : List Bool :=   bs 80 0xaaaeabfefeffaaffbfab

def rs13 : List Bool :=   bs 66 0x2abfefeffaaffbfab

def rl2 : List LOp :=   [.run [.go [] 0] 12 (bs 10 0x3eb) 13, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, ro2, ro3]

def rk4 : Kind :=   .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ rl2 1

def rc6 : Cell :=   ⟨[2], 2, (bs 54 0x3faffabafeffab), (List.flatten [[.go [] 0, .go [] 0, .go [1] 3], gs 3]), .cross rs10 [1] rs11 (.go 0) rs12 [] 1000 0 rs13 (bs 14
    0x2aab) rk4⟩

def ro4 : LOp :=   .far 0 (bs 27 0x3e3f83e) [1] (bs 34 0x2feabbfeb)

def rl3 : List LOp :=   [ro4]

def rk5 : Kind :=   .fast [] rl3 (bs 34 0x2feabbfeb) 0 0 1

def rc7 : Cell :=   ⟨[1], 0, (bs 40 0xfeafebabab), (List.flatten [[.go [] 1], gs 3, [.go [1] 2]]), .turn (bs 40 0xaaffbfabab) (bs 34 0x3faffbfab) [.go [] 0] [1] (bs 32
    0xfebfefff) (bs 26     0x1f1fc1f) 1 (bs 34 0x2feabbfeb) rk5⟩

def rs14 : List Bool :=   bs 146 0x2abfefeffaebaaffaefeffaaffaebfafeffab

def rs15 : List Bool :=   bs 106 0x2abfefeffaffaaeaeaeaaaefeab

def rp2 : List Op :=   (List.flatten [gs 9, [.ink 2 iw5], gs 5, [.go [1] 0], gs 10, [.lev 9 mw0], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 1 iw6, .go [] 0]])

def rs16 : List Bool :=   bs 72 0xbfaabfebaaabaabfeb

def ro5 : LOp :=   .run [.go [] 0] 12 (bs 76 0xbfaabfebaaabfeabfeb) 12

def ro6 : LOp :=   .run [.go [] 0] 12 (bs 80 0xbfaabfebafeabfeabfeb) 12

def ro7 : LOp :=   .run [.go [] 0, .ink 1 iw7] 12 (bs 46 0x2fffaafffeab) 12

def rl4 : List LOp :=   [ro5, ro6, ro7]

def ro8 : LOp :=   .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12

def ro9 : LOp :=   .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12

def ro10 : LOp :=   .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12

def ro11 : LOp :=   .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12

def ro12 : LOp :=   .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12

def ro13 : LOp :=   .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90 0x2feaafffeabfaeaefeffaeb)

def ro14 : LOp :=   .run [.go [] 0, .ink 2 iw8] 12 (bs 64 0xbfaabfffaafebfeb) 12

def ro15 : LOp :=   .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb)

def ro16 : LOp :=   .run [.go [] 0, .ink 1 iw9] 12 (bs 60 0xbfaabfebaaabfeb) 12

def ro17 : LOp :=   .run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12

def ro18 : LOp :=   .run [.go [] 0, .ink 1 iw10] 12 (bs 46 0x2fffaafffeab) 12

def rl5 : List LOp :=   [ro8, ro9, ro10, ro11, ro12, ro13, ro14, ro15, ro16, ro17, ro18]

def rk6 : Kind :=   .fast rl4 rl5 (bs 46 0x2fffaafffeab) 0 6 2

def rc8 : Cell :=   ⟨[], 0, rs14, [.go [1] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) rs15 rp2 [1] (bs 46 0x3ffeaafffaff) (bs 40 0x7c7fff07c0) 4 rs16 rk6⟩

def rs17 : List Bool :=   bs 134 0x2abfefeffaffaaeaeaeaaaeaefefebabab

def rs18 : List Bool :=   bs 108 0xaaffbfbfebfeababffffeaaaaab

def rp3 : List Op :=   (List.flatten [gs 8, [.lev 5 mw0], gs 5, [.go [1] 0], gs 10, [.lev 9 mw0], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 1 iw6, .go [] 0]])

def rc9 : Cell :=   ⟨[1, 1, 1, 1], 0, rs17, (gs 8), .turn (bs 58 0x2feffaaffbfabab) rs18 rp3 [1] (bs 46 0x3ffeaafffaff) (bs 40 0x7c7fff07c0) 4 rs16 rk6⟩

def rs19 : List Bool :=   bs 132 0xaaffbfbfebfeabababaaabababafeffab

def rs20 : List Bool :=   bs 112 0xaaffbfbfebfeababababfaaaabab

def rp4 : List Op :=   (List.flatten [gs 3, [.ink 1 iw10], gs 7, [.go [1] 0], gs 19, [.go [1] 2, .lev 15 mw1, .go [] 0]])

def rc10 : Cell :=   ⟨[1, 1, 1, 1], 0, rs19, (gs 3), .turn (bs 32 0xaaffbfab) rs20 rp4 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs21 : List Bool :=   bs 148 0xaaffbfbfebaeabfebbfbfeabfebfeafebabab

def rs22 : List Bool :=   bs 112 0xaaffbfbfebfeabababaaababbfab

def rc11 : Cell :=   ⟨[1], 0, rs21, (List.flatten [gs 4, [.go [1, 1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) rs22 (List.flatten [gs 4, [.go [1] 0], gs 4, [.go [1] 2, .ink
    1 iw11, .go [] 0]])     [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs23 : List Bool :=   bs 354 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeaeffaaaeffaefeffbfbfeaababbfebaeabfeabfeabfebfafeffab

def rs24 : List Bool :=   bs 330 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeaeffaaaeffaefeffbfbfeaababbfebaeabfeabfebffeaab

def rp5 : List Op :=   (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 mw0], gs 3, [.go [1] 0], gs 4, [.go [1] 0, .ink 2 iw5], gs 15, [.go [1] 0, .lev 9 mw2], gs 7, [.ink 1
    iw12], gs 6, [.ink 2     iw3], gs 7, [.ink 2 iw13], gs 5, [.go [1] 0], gs 19, [.go [1] 0], gs 28, [.lev 28 mw3], gs 5, [.go [1] 0, .lev 4 mw0, .go [] 0, .go [1] 0,
    .go [] 0, .go [1] 0], gs     20, [.lev 13 mw2], gs 3, [.ink 1 iw14], gs 9, [.go [1, 0] 2, .lev 6 mw0], gs 5, [.go [1] 2, .ink 2 iw8, .go [] 0, .go [] 0, .ink 1 iw10],
    gs 3, [.go [] 1, .go [] 0,     .go [] 0, .ink 2 iw3], gs 5, [.go [1] 2, .lev 4 mw0, .go [] 0]])

def rc12 : Cell :=   ⟨[], 0, rs23, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) rs24 rp5 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs25 : List Bool :=   bs 358 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeaeffaaaeffaefeffbfbfeaababbfebaeabfeabfebfafefefebabab

def rs26 : List Bool :=   bs 328 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebafeafeffbffeaab

def rp6 : List Op :=   (List.flatten [gs 9, [.go [1] 0, .lev 6 mw0], gs 5, [.go [1] 0], gs 3, [.go [1] 0, .lev 6 mw4], gs 9, [.ink 2 iw15, .go [] 0, .go [] 0, .lev 2
    mw0], gs 8, [.lev 5 mw0],     gs 10, [.lev 6 mw0], gs 4, [.ink 2 iw3], gs 6, [.ink 1 iw7], gs 4, [.ink 2 iw3], gs 5, [.go [1] 0, .lev 4 mw0, .lev 1 mw5, .ink 2 iw16,
    .ink 2 iw17]])

def rc13 : Cell :=   ⟨[], 0, rs25, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1] 0], gs 5]), .calm (bs 58 0x2feffaaffbfabab) rs26 rp6⟩

def rs27 : List Bool :=   bs 356 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebaaffaaffafebfabafeffab

def rs28 : List Bool :=   bs 332 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebaaffaffffefeffab

def rp7 : List Op :=   (List.flatten [[.go [] 0, .go [1] 0], gs 14, [.ink 2 iw18, .go [] 0, .go [] 0, .ink 1 iw10], gs 7, [.go [1] 0], gs 36, [.lev 23 mw6], gs 6, [.lev 4
    mw0], gs 4, [.ink 1     iw8], gs 3, [.ink 1 iw10], gs 6, [.ink 1 iw5], gs 8, [.ink 1 iw4], gs 8, [.lev 5 mw0], gs 5, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iw19,
    .go [] 0, .go [] 0, .ink     1 iw10], gs 7, [.ink 1 iw15], gs 4, [.ink 2 iw3], gs 8, [.ink 2 iw5], gs 5, [.go [1, 0] 2, .ink 2 iw3], gs 5, [.go [1] 2, .ink 2 iw8, .go
    [] 0, .go [] 0, .ink 1     iw10], gs 3, [.go [] 1, .go [] 0, .go [] 0, .ink 2 iw3], gs 5, [.go [1] 2, .lev 4 mw0, .go [] 0]])

def rc14 : Cell :=   ⟨[], 0, rs27, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) rs28 rp7 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs29 : List Bool :=   bs 356 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebaaffaaffaafffeafebabab

def rs30 : List Bool :=   bs 336 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebaaffaaffafebfbfab

def rp8 : List Op :=   (List.flatten [gs 3, [.go [1, 1] 0, .ink 1 iw3], gs 3, [.go [1] 0], gs 4, [.go [1] 0, .ink 2 iw5], gs 15, [.go [1] 0, .lev 9 mw2], gs 7, [.ink 1
    iw12], gs 6, [.ink 2     iw3], gs 7, [.ink 2 iw13], gs 5, [.go [1] 0], gs 19, [.go [1] 0], gs 28, [.lev 28 mw3], gs 5, [.go [1] 0, .lev 4 mw0, .go [] 0, .go [1] 0,
    .go [] 0, .go [1] 0], gs     20, [.lev 13 mw2], gs 3, [.ink 1 iw14], gs 9, [.go [1, 0] 2, .lev 6 mw0], gs 5, [.go [1] 2, .ink 2 iw8, .go [] 0, .go [] 0, .ink 1 iw10],
    gs 3, [.go [] 1, .go [] 0,     .go [] 0, .ink 2 iw3], gs 5, [.go [1] 2, .lev 4 mw0, .go [] 0]])

def rc15 : Cell :=   ⟨[1], 0, rs29, (gs 5), .turn (bs 40 0xaaffbfabab) rs30 rp8 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs31 : List Bool :=   bs 154 0x2abfaffaefeffaebaaaeaeffaaffaebfafeffab

def rs32 : List Bool :=   bs 122 0x2abfaffaefeffaebaaaffaeaaaefeab

def rp9 : List Op :=   (List.flatten [gs 8, [.go [1, 1, 1] 0, .ink 2 iw5], gs 24, [.lev 13 mw7, .go [] 0, .go [] 0, .ink 1 iw16], gs 9, [.go [0] 2, .lev 6 mw0], gs 5,
    [.go [1] 2, .ink 2 iw8,     .go [] 0, .ink 1 iw14, .go [] 0]])

def rc16 : Cell :=   ⟨[], 0, rs31, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) rs32 rp9 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs33 : List Bool :=   bs 150 0x2abfaffaefeffaebaaaffaeaaaeaefefebabab

def rs34 : List Bool :=   bs 124 0xaafebfebbfbfebaefeabffffeaaaaab

def rp10 : List Op :=   (List.flatten [gs 7, [.go [1, 1, 1] 0, .lev 5 mw0], gs 24, [.lev 13 mw7, .go [] 0, .go [] 0, .ink 1 iw16], gs 9, [.go [0] 2, .lev 6 mw0], gs 5,
    [.go [1] 2, .ink 2 iw8,     .go [] 0, .ink 1 iw14, .go [] 0]])

def rc17 : Cell :=   ⟨[1, 1], 0, rs33, (gs 8), .turn (bs 58 0x2feffaaffbfabab) rs34 rp10 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs35 : List Bool :=   bs 148 0xaafebfebbfbfebaeaabfebaaabababafeffab

def rs36 : List Bool :=   bs 128 0xaafebfebbfbfebaeaabfebabfaaaabab

def rp11 : List Op :=   (List.flatten [gs 3, [.ink 1 iw10], gs 7, [.go [1, 1, 1] 0], gs 24, [.lev 17 mw5], gs 3, [.go [1] 2, .ink 1 iw7], gs 4, [.go [] 1], gs 5, [.go []
    1, .ink 2 iw20], gs 3,     [.ink 1 iw10], gs 3, [.go [] 1, .ink 2 iw16], gs 4, [.go [1] 2, .ink 2 iw3, .go [] 0]])

def rc18 : Cell :=   ⟨[1, 1], 0, rs35, (gs 3), .turn (bs 32 0xaaffbfab) rs36 rp11 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk1⟩

def rs37 : List Bool :=   bs 156 0xaafebfebbfbfebaeaababbfeabfebfeafebabab

def rs38 : List Bool :=   bs 128 0xaafebfebbfbfebaeaabfebaaababbfab

def rp12 : List Op :=   (List.flatten [gs 4, [.go [1, 1, 1] 0], gs 6, [.ink 1 iw21], gs 3, [.go [1] 2, .ink 1 iw7], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iw20], gs 3,
    [.ink 1 iw10], gs 3,     [.go [] 1, .ink 2 iw16], gs 4, [.go [1] 2, .ink 2 iw3, .go [] 0]])

def rc19 : Cell :=   ⟨[1], 0, rs37, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) rs38 rp12 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb)
    rk1⟩

def step0 : Step := ⟨[], ms1, rc0, rc1, rc2, rc3⟩

def step1 : Step := ⟨[], ms1, rc4, rc5, rc6, rc7⟩

def step2 : Step := ⟨[(is0, 0), (is1, 0), (is2, 1)], ms2, rc8, rc9, rc10, rc11⟩

def step3 : Step := ⟨[(is3, 1), (is4, 0), (is5, 1), (is6, 1)], ms3, rc12, rc13, rc14, rc15⟩

def step4 : Step := ⟨[(is9, 0), (is7, 1), (is8, 0)], ms1, rc16, rc17, rc18, rc19⟩

/-! The checks -/

theorem step0_ok : step0.ok ms0 = true := by decide +kernel

theorem step1_ok : step1.ok ms1 = true := by decide +kernel

theorem step2_ok : step2.ok ms1 = true := by decide +kernel

theorem step3_ok : step3.ok ms2 = true := by decide +kernel

theorem step4_ok : step4.ok ms1 = true := by decide +kernel

end H60438
