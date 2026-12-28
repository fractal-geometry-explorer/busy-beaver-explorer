import GrownRow
import Shield

/-!
# The real counter at a gap: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/gap_tape.py`, `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every step.  The theorems are in GrownRow.lean and GrownCounter.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Strings and programs -/

def mw0 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩

def mw1 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def mw2 : Mark := ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩

def mw3 : Mark := ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩

def mw4 : Mark := ⟨bs 56 0xbfabbfeaababaa, bs 60 0xbfabbfeaabababf, bs 58 0x2feaeffaaaefeaa, bs 62 0x2feaeffaaaefeabf⟩

def mw5 : Mark := ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩

def mw6 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩

def mw7 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩

def mw8 : Mark := ⟨bs 46 0x2abfeaababaa, bs 50 0x2abfeaabababf, bs 48 0xaaffaaaefeaa, bs 52 0xaaffaaaefeabf⟩

def mw9 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def mw10 : Mark := ⟨bs 56 0xaaffbfbfeaabaa, bs 60 0xaaffbfbfeaababf, bs 58 0x2abfefeffaafeaa, bs 62 0x2abfefeffaafeabf⟩

def iw0 : List Bool := bs 50 0x2feffaaffaaff

def iw1 : List Bool := bs 32 0xaaffaaff

def iw2 : List Bool := bs 18 0x2feff

def iw3 : List Bool := bs 26 0x2abfaff

def iw4 : List Bool := bs 16 0xaaff

def iw5 : List Bool := bs 34 0x2abfaaeff

def iw6 : List Bool := bs 36 0xbfbfefeff

def iw7 : List Bool := bs 136 0xaaaeaeaeffbfbfeabfeabfaaefebfefeff

def iw8 : List Bool := bs 120 0xaaffbfbfeabfaffaaffbfababbfaff

def iw9 : List Bool := bs 26 0x2feaeff

def iw10 : List Bool := bs 52 0xaaffbfbfaaeff

def iw11 : List Bool := bs 50 0x2abfefeffaaff

def iw12 : List Bool := bs 44 0xaafebfefeff

def iw13 : List Bool := bs 58 0x2abfefeaeaeaeff

def iw14 : List Bool := bs 46 0x2fefebfefeff

def iw15 : List Bool := bs 34 0x2feffaaff

def iw16 : List Bool := bs 34 0x2abfefeff

def iw17 : List Bool := bs 52 0xbfbfeabfefeff

def iw18 : List Bool := bs 50 0x2feaeffaaaeff

def iw19 : List Bool := bs 78 0x2feaeffaafebfaaeaeff

def iw20 : List Bool := bs 54 0x2feffbfbfefeff

def iw21 : List Bool := bs 60 0xbfbfeaababbfaff

def iw22 : List Bool := bs 28 0xbfbfaff

def iw23 : List Bool := bs 66 0x2abfefeffaaffaaff

def iw24 : List Bool := bs 50 0x2feffaaaeaeff

def iw25 : List Bool := bs 24 0xaaaeff

def iw26 : List Bool := bs 44 0xbfbfefeaeff

def iw27 : List Bool := bs 78 0x2abfefeffbfbfaaeaeff

def iw28 : List Bool := bs 48 0xaaaeaeffaaff

def rk0 : Kind :=   .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [] 0

def rc0 : Cell :=   ⟨[], 0, (bs 38 0x2bfafeffab), [.go [0] 2, .go [] 0, .go [1] 2], .turn (bs 32 0xaaffbfab) (bs 28 0xfffaaab) [.go [] 0] [1] (bs 26 0x3ffeabf) (bs 20
    0x7dfff) 0 (bs 20     0xaaaeb) rk0⟩

def rs0 : List Bool :=   bs 76 0xfffaafefeffaaffaaff

def rs1 : List Bool :=   bs 70 0x1f1fff1fff01ffdfff

def rs2 : List Bool :=   bs 70 0x2aabbfbfeabfeabfeb

def ro0 : LOp :=   .run [.go [] 0, .ink 1 iw0] 12 (bs 10 0x3eb) 13

def ro1 : LOp :=   .run [.go [] 0] 12 (bs 34 0x2feabfaeb) 12

def ro2 : LOp :=   .far 0 (bs 27 0x3efbffe) [0] (bs 26 0x2aabaeb)

def rl0 : List LOp :=   [ro0, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, ro1, ro2]

def rk1 : Kind :=   .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ rl0 1

def rc1 : Cell :=   ⟨[2], 2, (bs 56 0xfebfefefebabab), [.go [1] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0], .turn (bs 40 0xaaffbfabab) (bs 54 0x3faafeabffebab)
    (List.flatten     [[.go [] 0, .go [1] 2], gs 3]) [1] rs0 rs1 0 rs2 rk1⟩

def rs3 : List Bool :=   bs 92 0xfffaafeabfefeffaaffbfab

def rs4 : List Bool :=   bs 87 0x7f07ff1fff01ffc7ffdfff

def rs5 : List Bool :=   bs 80 0xaaaeabfefeffaaffbfab

def rs6 : List Bool :=   bs 66 0x2abfefeffaaffbfab

def rl1 : List LOp :=   [.run [.go [] 0] 12 (bs 10 0x3eb) 13, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, ro1, ro2]

def rk2 : Kind :=   .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ rl1 1

def rc2 : Cell :=   ⟨[2], 2, (bs 54 0x3faffabafeffab), (List.flatten [[.go [] 0, .go [] 0, .go [1] 3], gs 3]), .cross rs3 [1] rs4 (.go 0) rs5 [] 1000 0 rs6 (bs 14 0x2aab)
    rk2⟩

def ro3 : LOp :=   .far 0 (bs 27 0x3e3f83e) [1] (bs 34 0x2feabbfeb)

def rl2 : List LOp :=   [ro3]

def rk3 : Kind :=   .fast [] rl2 (bs 34 0x2feabbfeb) 0 0 1

def rc3 : Cell :=   ⟨[1], 0, (bs 40 0xfeafebabab), (List.flatten [[.go [] 1], gs 3, [.go [1] 2]]), .turn (bs 40 0xaaffbfabab) (bs 34 0x3faffbfab) [.go [] 0] [1] (bs 32
    0xfebfefff) (bs 26     0x1f1fc1f) 1 (bs 34 0x2feabbfeb) rk3⟩

def rs7 : List Bool :=   bs 66 0x2abfebaebfafeffab

def rc4 : Cell :=   ⟨[], 0, rs7, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) (bs 38 0x2bfabfaaab) (List.flatten [gs 9, [.go [1] 2, .lev 6 mw0, .go [] 0]])
    [1] (bs 26     0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk0⟩

def rs8 : List Bool :=   bs 66 0x2bfaabfefefebabab

def rs9 : List Bool :=   bs 78 0x2bffebfafffaffbfabab

def rs10 : List Bool :=   bs 75 0x7f7f07ff01f001f7fff

def rs11 : List Bool :=   bs 68 0xfebfbfeaaffbfabab

def rs12 : List Bool :=   bs 72 0xfebfbfffaaffbfabab

def rs13 : List Bool :=   bs 84 0xbfaabffebabaaffbfabab

def ro4 : LOp :=   .run [.go [] 0] 12 (bs 48 0xbfaabffebfeb) 12

def ro5 : LOp :=   .far 0 (bs 41 0xf8fffe0f80) [4] (bs 72 0xbfaabfebaaabaabfeb)

def ro6 : LOp :=   .run [.go [] 0] 12 (bs 76 0xbfaabfebaaabfeabfeb) 12

def ro7 : LOp :=   .run [.go [] 0] 12 (bs 80 0xbfaabfebafeabfeabfeb) 12

def ro8 : LOp :=   .run [.go [] 0, .ink 1 iw1] 12 (bs 46 0x2fffaafffeab) 12

def rl3 : List LOp :=   [ro4, ro5, ro6, ro7, ro8]

def ro9 : LOp :=   .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12

def ro10 : LOp :=   .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12

def ro11 : LOp :=   .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12

def ro12 : LOp :=   .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12

def ro13 : LOp :=   .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12

def ro14 : LOp :=   .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90 0x2feaafffeabfaeaefeffaeb)

def ro15 : LOp :=   .run [.go [] 0, .ink 2 iw2] 12 (bs 64 0xbfaabfffaafebfeb) 12

def ro16 : LOp :=   .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb)

def ro17 : LOp :=   .run [.go [] 0, .ink 1 iw3] 12 (bs 60 0xbfaabfebaaabfeb) 12

def ro18 : LOp :=   .run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12

def ro19 : LOp :=   .run [.go [] 0, .ink 1 iw4] 12 (bs 46 0x2fffaafffeab) 12

def rl4 : List LOp :=   [ro9, ro10, ro11, ro12, ro13, ro14, ro15, ro16, ro17, ro18, ro19]

def rk4 : Kind :=   .fast rl3 rl4 (bs 46 0x2fffaafffeab) 0 6 2

def rc5 : Cell :=   ⟨[1], 0, rs8, (gs 3), .cross rs9 [0, 3] rs10 (.go 0) rs11 [.q 14 rs12 14, .q 14 rs13 13] 999 0 (bs 40 0xaaffbfabab) (bs 44 0xbfaabffebab) rk4⟩

def rs14 : List Bool :=   bs 64 0xafeaaffabafeffab

def rs15 : List Bool :=   bs 72 0xafeaafffffaaffbfab

def rs16 : List Bool :=   bs 69 0x1fc1ffc7ffc07f7fff

def rs17 : List Bool :=   bs 62 0x2abfaeffaaffbfab

def rs18 : List Bool :=   bs 74 0x3faebfbfeffaaffbfab

def rs19 : List Bool :=   bs 94 0x2feaafffeabafeffaaffbfab

def rs20 : List Bool :=   bs 98 0x2feaafffeabfefeffaaffbfab

def rs21 : List Bool :=   bs 98 0x3f83ff8fff80ffe3ffefe0f80

def rs22 : List Bool :=   bs 122 0x2feaaffaeaaaeaeabfefeffaaffbfab

def ro20 : LOp :=   .run [.go [] 0] 12 (bs 60 0xbfaabfebaaabfeb) 12

def rl5 : List LOp :=   [ro20]

def rl6 : List LOp :=   [ro18, ro19, ro9, ro10, ro11, ro12, ro13, ro14, ro15, ro16, ro17]

def rk5 : Kind :=   .fast rl5 rl6 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def rc6 : Cell :=   ⟨[1], 0, rs14, [.go [] 0, .go [] 0], .cross rs15 [0, 3] rs16 (.go 0) rs17 [.q 14 rs18 13, .q 14 rs19 12, .q 14 rs20 14, .f 0 rs21 4 rs22] 994 1 rs6
    (bs 56     0xbfaabfebaaabab) rk5⟩

def rs23 : List Bool :=   bs 68 0xaaffaebfeafebabab

def rc7 : Cell :=   ⟨[1], 0, rs23, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) (bs 44 0xafeaaffbfab) (List.flatten [gs 3, [.go [1] 2, .ink 1 iw5, .go
    [] 0]]) [1] (bs 26     0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk0⟩

def rs24 : List Bool :=   bs 138 0x2aababababbfeabfefeaefebfebfafeffab

def rs25 : List Bool :=   bs 114 0x2aababababbfeabfefeaeffffeaab

def rp0 : List Op :=   (List.flatten [gs 10, [.lev 6 mw1], gs 9, [.go [1] 0], gs 24, [.lev 18 mw2], gs 3, [.go [1] 0], gs 3, [.ink 1 iw6, .go [] 0, .go [] 1, .lev 2 mw1,
    .go [] 0, .go [] 1],     gs 17])

def rs26 : List Bool :=   bs 124 0xfffbfbffeabfefeafebaebaebaebaeb

def rs27 : List Bool :=   bs 118 0x1f7df7df7df7df7dffffc7ffc007ff

def rs28 : List Bool :=   bs 107 0x3efbefbefbefbefbffff8fff8fe

def rs29 : List Bool :=   bs 106 0x2ffaaffaaaabaebaebaebaebaeb

def rk6 : Kind :=   .third ⟨bs 40 0xbfeabfeaaa, bs 66 0x2aeffaaffbfabfaeb, bs 65 0xfbefbffff8fff8fe⟩ [] 9

def rc8 : Cell :=   ⟨[], 0, rs24, [.go [1] 0, .go [] 0, .go [] 0], .turn2 (bs 32 0xaaffbfab) rs25 ⟨rp0, [1], rs26, rs27, 0, rs28, [0], rs29⟩ rk6⟩

def rs30 : List Bool :=   bs 142 0x2aababababbfeabfefeaefffafefefebabab

def rs31 : List Bool :=   bs 112 0xaaaeaeaffaffafefeaebbfbffeab

def rc9 : Cell :=   ⟨[], 0, rs30, (List.flatten [[.go [1, 1] 0], gs 8]), .calm (bs 58 0x2feffaaffbfabab) rs31 (List.flatten [gs 10, [.go [1, 1] 0, .ink 2 iw7]])⟩

def rs32 : List Bool :=   bs 140 0xaaaeaeaeaeffaaffbfabbffebfabafeffab

def rs33 : List Bool :=   bs 112 0xaaaeaeaffaeaafeabbfffaafebab

def rp1 : List Op :=   (List.flatten [[.go [] 0, .go [] 0, .ink 1 iw3], gs 8, [.go [1] 0], gs 7, [.go [1] 2, .ink 1 iw8, .go [] 0]])

def rc10 : Cell :=   ⟨[], 0, rs32, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) rs33 rp1 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb)
    rk3⟩

def rs34 : List Bool :=   bs 140 0xaaaeaeaeaeffaaffbfabbfafffeafebabab

def rs35 : List Bool :=   bs 120 0xaaaeaeaeaeffaaffbfabbffebfbfab

def rp2 : List Op :=   (List.flatten [gs 4, [.ink 1 iw9], gs 9, [.go [1] 0], gs 24, [.lev 18 mw2], gs 3, [.go [1] 0], gs 3, [.ink 1 iw6, .go [] 0, .go [] 1, .lev 2 mw1,
    .go [] 0, .go [] 1],     gs 17])

def rc11 : Cell :=   ⟨[1], 0, rs34, (gs 5), .turn2 (bs 40 0xaaffbfabab) rs35 ⟨rp2, [1], rs26, rs27, 0, rs28, [0], rs29⟩ rk6⟩

def rs36 : List Bool :=   bs 70 0x2abfaffaebfafeffab

def rs37 : List Bool :=   bs 84 0xfffaafeabfefefeabbfeb

def rs38 : List Bool :=   bs 78 0x1f7c7f07c1ffc7ffdfff

def rs39 : List Bool :=   bs 78 0x2aabaaffbfbfaaeffaeb

def ro21 : LOp :=   .run [.go [] 0, .ink 2 iw10] 12 (bs 10 0x3eb) 13

def rl7 : List LOp :=   [ro21, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, ro1, ro2]

def rk7 : Kind :=   .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ rl7 1

def rc12 : Cell :=   ⟨[], 0, rs36, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) (bs 38 0x2bfbfefeab) (List.flatten [gs 3, [.go [] 1, .go [1] 3], gs 3])
    [1] rs37 rs38 0 rs39     rk7⟩

def rs40 : List Bool :=   bs 66 0x2bfbfeaefefebabab

def rs41 : List Bool :=   bs 92 0xfffabfbfebbfffaffbfabab

def rs42 : List Bool :=   bs 87 0x7f7f07ff01f007f07f07ff

def rs43 : List Bool :=   bs 76 0xfefe0ffe03efef80f80

def rs44 : List Bool :=   bs 100 0xbfaabfebaabfebbfaffbfabab

def rs45 : List Bool :=   bs 104 0xbffebfabfaaababbfaffbfabab

def rs46 : List Bool :=   bs 108 0xbffebfabffeaababbfaffbfabab

def rs47 : List Bool :=   bs 112 0xbffffaabfbfeaababbfaffbfabab

def rs48 : List Bool :=   bs 116 0xbffffabfbfbfeaababbfaffbfabab

def rs49 : List Bool :=   bs 128 0xfebaaaaaaabbfbfeaababbfaffbfabab

def rs50 : List Bool :=   bs 84 0xbfbfeaababbfaffbfabab

def ro22 : LOp :=   .run [.go [] 0] 12 (bs 48 0xfebaaaaaafeb) 12

def ro23 : LOp :=   .run [.go [] 0] 12 (bs 52 0xfebaaabfaaaeb) 12

def ro24 : LOp :=   .run [.go [] 0] 12 (bs 56 0xfebaaabfabfaeb) 12

def ro25 : LOp :=   .run [.go [] 0] 12 (bs 60 0xfebaabfaaaabaeb) 12

def ro26 : LOp :=   .run [.go [] 0] 12 (bs 64 0xfebaabfaaafebaeb) 12

def ro27 : LOp :=   .run [.go [] 0] 12 (bs 68 0xfebaabfbfaaaebaeb) 12

def ro28 : LOp :=   .run [.go [] 0] 12 (bs 72 0xfebaabfbfabfaebaeb) 12

def ro29 : LOp :=   .run [.go [] 0, .lev 5 mw1] 12 (bs 32 0xfebfeaab) 12

def ro30 : LOp :=   .run [.go [] 0] 12 (bs 36 0xfebfeafeb) 12

def ro31 : LOp :=   .run [.go [] 0] 12 (bs 40 0xfffaaaaaeb) 12

def ro32 : LOp :=   .run [.go [] 0] 12 (bs 44 0xfffaaabfaeb) 12

def ro33 : LOp :=   .run [.go [] 0] 12 (bs 48 0xfffafeaabaeb) 12

def ro34 : LOp :=   .run [.go [] 0] 12 (bs 52 0xfffafeafebaeb) 12

def ro35 : LOp :=   .run [.go [] 0] 12 (bs 56 0xffffeaaaaebaeb) 12

def ro36 : LOp :=   .run [.go [] 0] 12 (bs 60 0xffffeaabfaebaeb) 12

def ro37 : LOp :=   .run [.go [] 0] 12 (bs 64 0xffffefeaabaebaeb) 12

def ro38 : LOp :=   .run [.go [] 0] 12 (bs 68 0xffffefeafebaebaeb) 12

def ro39 : LOp :=   .run [.go [] 0] 12 (bs 96 0xfebaaafebbfeaaaaebaebaeb) 9

def ro40 : LOp :=   .run [.go [] 0] 12 (bs 100 0xfebaaafebbfeaabfaebaebaeb) 12

def ro41 : LOp :=   .run [.go [] 0] 12 (bs 104 0xfebaaafebbfefeaabaebaebaeb) 12

def ro42 : LOp :=   .run [.go [] 0] 12 (bs 108 0xfebaaafebbfefeafebaebaebaeb) 12

def ro43 : LOp :=   .run [.go [] 0] 12 (bs 112 0xfebbfafeffbfeaaaaebaebaebaeb) 12

def ro44 : LOp :=   .run [.go [] 0] 12 (bs 116 0xfebbfafeffbfeaabfaebaebaebaeb) 12

def ro45 : LOp :=   .run [.go [] 0] 12 (bs 120 0xfebbfafeffbfefeaabaebaebaebaeb) 12

def ro46 : LOp :=   .run [.go [] 0] 12 (bs 124 0xfebbfafeffbfefeafebaebaebaebaeb) 12

def ro47 : LOp :=   .run [.go [] 0] 12 (bs 152 0xfebaaaababbfaaebfbfeaaaaebaebaebaebaeb) 9

def ro48 : LOp :=   .run [.go [] 0] 12 (bs 156 0xfebaaaababbfaaebfbfeaabfaebaebaebaebaeb) 12

def ro49 : LOp :=   .run [.go [] 0] 12 (bs 160 0xfebaaaababbfaaebfbfefeaabaebaebaebaebaeb) 12

def ro50 : LOp :=   .run [.go [] 0] 12 (bs 164 0xfebaaaababbfaaebfbfefeafebaebaebaebaebaeb) 12

def ro51 : LOp :=   .run [.go [] 0] 12 (bs 168 0xfebaaaababbfaaffbfbfeaaaaebaebaebaebaebaeb) 12

def ro52 : LOp :=   .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaffbfbfeaabfaebaebaebaebaebaeb) 12

def ro53 : LOp :=   .run [.go [] 0] 12 (bs 176 0xfebaaaababbfaaffbfbfefeaabaebaebaebaebaebaeb) 12

def ro54 : LOp :=   .run [.go [] 0] 12 (bs 180 0xfebaaaababbfaaffbfbfefeafebaebaebaebaebaebaeb) 12

def ro55 : LOp :=   .run [.go [] 0, .lev 14 mw3] 12 (bs 52 0xfebafeaababab) 12

def ro56 : LOp :=   .run [.go [] 0] 12 (bs 56 0xfebafeaababfeb) 12

def ro57 : LOp :=   .run [.go [] 0] 12 (bs 60 0xfebafeabfaabfeb) 12

def ro58 : LOp :=   .run [.go [] 0] 12 (bs 64 0xfebafeabffeabfeb) 12

def ro59 : LOp :=   .run [.go [] 0] 12 (bs 84 0xbfaabfffaaebfbfeabfeb) 10

def ro60 : LOp :=   .run [.go [] 0] 12 (bs 88 0xbfaabfffaaffbfbfeabfeb) 12

def ro61 : LOp :=   .far 0 (bs 81 0xf8fff80ffe3ffefe0f80) [4] (bs 112 0xbfaabfebaaababaaffbfbfeabfeb)

def ro62 : LOp :=   .run [.go [] 0, .ink 1 iw11] 12 (bs 60 0xbfaabfebaaabfeb) 12

def rl8 : List LOp :=   [ro22, ro23, ro24, ro25, ro26, ro27, ro28, ro29, ro30, ro31, ro32, ro33, ro34, ro35, ro36, ro37, ro38, ro39, ro40, ro41, ro42, ro43, ro44, ro45,
    ro46, ro47, ro48, ro49,     ro50, ro51, ro52, ro53, ro54, ro55, ro56, ro57, ro58, ro59, ro60, ro61, ro62]

def rk8 : Kind :=   .fast rl8 rl6 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def rc13 : Cell :=   ⟨[1, 1], 0, rs40, [.go [2] 2, .go [] 0, .go [] 0], .cross rs41 [1] rs42 (.turn 0 rs43 4) rs44 [.q 14 rs45 14, .q 14 rs46 14, .q 14 rs47 14, .q 14
    rs48 14, .q 14 rs49     13] 999 0 rs50 (bs 44 0xfebaaaaaaab) rk8⟩

def rs51 : List Bool :=   bs 64 0xafeffababafeffab

def rp3 : List Op :=   (List.flatten [gs 3, [.ink 1 iw4, .go [] 0, .go [2] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 1 iw12], gs 5, [.go [1] 2, .lev 4
    mw1, .go [] 0]])

def rc14 : Cell :=   ⟨[1, 1], 0, rs51, [.go [] 0, .go [] 0, .go [0] 2], .turn (bs 32 0xaaffbfab) (bs 46 0x3faaefeaabab) rp3 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20
    0xaaaeb) rk0⟩

def rs52 : List Bool :=   bs 72 0xaafebfebfeafebabab

def ro63 : LOp :=   .run [.go [] 0] 12 (bs 76 0xfebaaafebabababbfeb) 10

def ro64 : LOp :=   .run [.go [] 0] 12 (bs 80 0xfebbfafeffabababbfeb) 12

def ro65 : LOp :=   .run [.go [] 0] 12 (bs 108 0xfebaaaababbfaaebfabababbfeb) 9

def ro66 : LOp :=   .run [.go [] 0] 12 (bs 112 0xfebaaaababbfaaffbfabababbfeb) 12

def ro67 : LOp :=   .run [.go [] 0, .ink 1 iw13] 12 (bs 52 0xfebafeaababab) 12

def rl9 : List LOp :=   [ro63, ro64, ro65, ro66, ro67, ro56, ro57, ro58, ro59, ro60, ro61, ro62]

def rk9 : Kind :=   .fast rl9 rl6 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def rc15 : Cell :=   ⟨[1], 0, rs52, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) (bs 44 0xafeffabbfab) [.go [] 0, .go [0] 2] [2, 3] (bs 48
    0xfeabafffaeff) (bs 56     0x7c7f07f7f7dfff) 0 (bs 56 0xaaaebfebabbfeb) rk9⟩

def rs53 : List Bool :=   bs 132 0xaafebfeabfefeffaebaaffaebfafeffab

def rs54 : List Bool :=   bs 100 0xaafebfeabfefeffaffaaefeab

def rs55 : List Bool :=   bs 68 0xfebffebaebffebfeb

def rs56 : List Bool :=   bs 70 0x1f7c7fff007fff07ff

def rs57 : List Bool :=   bs 70 0x2fefeaaaeaeaaffaeb

def ro68 : LOp :=   .run [.go [] 0] 12 (bs 74 0x2fefeaaaeaffaaffaeb) 12

def ro69 : LOp :=   .run [.go [] 0] 12 (bs 78 0x2fefeaafeaaffaaffaeb) 12

def ro70 : LOp :=   .run [.go [] 0] 12 (bs 82 0x2fefeaafffaaffaaffaeb) 12

def ro71 : LOp :=   .run [.go [] 0] 12 (bs 86 0x2fefffafeffaaffaaffaeb) 12

def ro72 : LOp :=   .run [.go [] 0] 12 (bs 90 0x2feffffefeffaaffaaffaeb) 12

def ro73 : LOp :=   .run [.go [] 0, .ink 2 iw0] 12 (bs 64 0xfebaaabfaabfebab) 8

def ro74 : LOp :=   .run [.go [] 0] 12 (bs 68 0xfebaaabfaabfebfeb) 12

def ro75 : LOp :=   .run [.go [] 0] 12 (bs 72 0xfebaaabffebfaabfeb) 12

def ro76 : LOp :=   .run [.go [] 0] 12 (bs 76 0xfebaaabffebffeabfeb) 12

def ro77 : LOp :=   .run [.go [] 0] 12 (bs 96 0xbfaabfffafeababfbfeabfeb) 10

def ro78 : LOp :=   .run [.go [] 0] 12 (bs 100 0xbfaabfffafeabbfbfbfeabfeb) 12

def ro79 : LOp :=   .far 0 (bs 93 0xf8fff80ffefe0f83efe0f80) [4] (bs 124 0xbfaabfebaaabbfafeababbfbfeabfeb)

def ro80 : LOp :=   .run [.go [] 0, .ink 1 iw15] 12 (bs 88 0xbfaabfebaaabbfafeabfeb) 12

def ro81 : LOp :=   .run [.go [] 0, .ink 1 iw4] 12 (bs 70 0x2feaaffaffaaaefeab) 12

def ro82 : LOp :=   .run [.go [] 0] 12 (bs 74 0x2feaaffaffaaaefefeb) 12

def ro83 : LOp :=   .run [.go [] 0] 12 (bs 78 0x2feaaffaffabfaefeaeb) 12

def ro84 : LOp :=   .run [.go [] 0] 12 (bs 82 0x2feaaffaffabfaefffaeb) 12

def ro85 : LOp :=   .run [.go [] 0] 12 (bs 86 0x2feaafffeabfbfbfeffaeb) 12

def ro86 : LOp :=   .run [.go [] 0] 12 (bs 90 0x2feaafffebfbfabafeffaeb) 12

def ro87 : LOp :=   .run [.go [] 0] 12 (bs 94 0x2feaafffebfbfabfefeffaeb) 12

def ro88 : LOp :=   .far 0 (bs 87 0x3ef80ffe3ffff83efe0f80) [4] (bs 118 0x2feaaffaeaaaefeabaaabfefeffaeb)

def ro89 : LOp :=   .run [.go [] 0] 12 (bs 122 0x2feaaffaeaaaefeabafeabfefeffaeb) 12

def ro90 : LOp :=   .run [.go [] 0, .ink 2 iw16] 12 (bs 80 0xbfaabfebaaabbfbffeab) 12

def rl10 : List LOp :=   [ro68, ro69, ro70, ro71, ro72, ro73, ro74, ro75, ro76, ro77, ro78, ro79, ro80, ro81, ro82, ro83, ro84, ro85, ro86, ro87, ro88, ro89, ro90]

def ro91 : LOp :=   .run [.go [] 0] 12 (bs 84 0xbfaabfebaaabbfbffefeb) 12

def ro92 : LOp :=   .run [.go [] 0] 12 (bs 88 0xbfaabfebfeaababaafeaeb) 12

def ro93 : LOp :=   .run [.go [] 0] 12 (bs 92 0xbfaabfebfeaababaafffaeb) 12

def ro94 : LOp :=   .run [.go [] 0] 12 (bs 96 0xbfaabfebfeaabfebafeffaeb) 12

def ro95 : LOp :=   .run [.go [] 0] 12 (bs 100 0xbfaabfebfeaabfebfefeffaeb) 12

def ro96 : LOp :=   .run [.go [] 0] 12 (bs 104 0xbfaabfebfefebfaabfefeffaeb) 12

def ro97 : LOp :=   .run [.go [] 0] 12 (bs 108 0xbfaabfebfefebffeabfefeffaeb) 12

def ro98 : LOp :=   .run [.go [] 0] 12 (bs 112 0xbfaabfffafefffbfeabfefeffaeb) 12

def ro99 : LOp :=   .far 0 (bs 105 0xfbe03ff8fff80ffff83efe0f80) [4] (bs 136 0xbfaabfebaaabbfaaeabfbfeabfefeffaeb)

def ro100 : LOp :=   .run [.go [] 0] 12 (bs 140 0xbfaabfebaaabbfaaebfbfbfeabfefeffaeb) 12

def ro101 : LOp :=   .run [.go [] 0, .ink 2 iw17] 12 (bs 80 0xbfaabfebaaabbfbffeab) 12

def rl11 : List LOp :=   [ro91, ro92, ro93, ro94, ro95, ro96, ro97, ro98, ro99, ro100, ro101]

def rk10 : Kind :=   .fast rl10 rl11 (bs 80 0xbfaabfebaaabbfbffeab) 0 3 1

def rc16 : Cell :=   ⟨[], 0, rs53, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) rs54 (List.flatten [gs 3, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iw14,
    .go [] 0, .go [1,     0] 3, .go [] 0]]) [1, 3] rs55 rs56 0 rs57 rk10⟩

def rs58 : List Bool :=   bs 128 0xaafebfeabfefeffaffaaeaefefebabab

def rs59 : List Bool :=   bs 98 0x2abfaffafebfabfebfbfaaaab

def rp4 : List Op :=   (List.flatten [gs 4, [.lev 3 mw1], gs 4, [.go [1, 1] 0, .ink 1 iw18], gs 3, [.go [] 1, .go [1] 3], gs 3])

def rc17 : Cell :=   ⟨[1, 1], 0, rs58, (List.flatten [[.go [1] 0], gs 7]), .turn (bs 58 0x2feffaaffbfabab) rs59 rp4 [1] rs37 rs38 0 rs39 rk7⟩

def rs60 : List Bool :=   bs 126 0x2abfaffaaffbfbfebfeabababafeffab

def rs61 : List Bool :=   bs 106 0x2abfaffaaffbfbfebfffaaaabab

def rp5 : List Op :=   (List.flatten [[.go [] 0, .go [] 0, .go [1] 0, .ink 1 iw4], gs 15, [.go [1, 1] 0, .lev 9 mw4], gs 3, [.go [] 1, .go [1] 3], gs 3])

def rc18 : Cell :=   ⟨[1, 1], 0, rs60, (gs 3), .turn (bs 32 0xaaffbfab) rs61 rp5 [1] rs37 rs38 0 rs39 rk7⟩

def rs62 : List Bool :=   bs 134 0x2abfaffaaffbfbfebaeabfebfeafebabab

def rs63 : List Bool :=   bs 106 0x2abfaffaaffbfbfebfeababbfab

def rp6 : List Op :=   (List.flatten [[.go [] 0, .go [1] 0], gs 4, [.go [1, 1] 0, .ink 1 iw19], gs 3, [.go [] 1, .go [1] 3], gs 3])

def rc19 : Cell :=   ⟨[1], 0, rs62, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) rs63 rp6 [1] rs37 rs38 0 rs39 rk7⟩

def rs64 : List Bool :=   bs 120 0xaaffaaaeffaafebfeabfebfafeffab

def rs65 : List Bool :=   bs 96 0xaaffaaaeffaafebfebffeaab

def rp7 : List Op :=   (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 mw1], gs 10, [.ink 2 iw10], gs 8, [.go [1] 2, .ink 2 iw6, .go [] 0]])

def ro102 : LOp :=   .run [.go [] 0] 12 (bs 54 0x2fffbfebabfaeb) 12

def ro103 : LOp :=   .run [.go [] 0] 12 (bs 58 0x2fffbfffaaabaeb) 12

def ro104 : LOp :=   .run [.go [] 0] 12 (bs 62 0x2fffbfffaafebaeb) 12

def ro105 : LOp :=   .run [.go [] 0] 12 (bs 90 0x2feaaffaeafebabaaaebaeb) 9

def ro106 : LOp :=   .run [.go [] 0] 12 (bs 94 0x2feaaffaeafebababfaebaeb) 12

def ro107 : LOp :=   .run [.go [] 0] 12 (bs 98 0x2feaaffaeafebbfaaabaebaeb) 12

def ro108 : LOp :=   .run [.go [] 0] 12 (bs 102 0x2feaaffaeafebbfaafebaebaeb) 12

def ro109 : LOp :=   .run [.go [] 0] 12 (bs 106 0x2feaafffeafeffabaaaebaebaeb) 12

def ro110 : LOp :=   .run [.go [] 0] 12 (bs 110 0x2feaafffeafeffababfaebaebaeb) 12

def ro111 : LOp :=   .run [.go [] 0] 12 (bs 114 0x2feaafffeafeffbfaaabaebaebaeb) 12

def ro112 : LOp :=   .run [.go [] 0] 12 (bs 118 0x2feaafffeafeffbfaafebaebaebaeb) 12

def ro113 : LOp :=   .run [.go [] 0] 12 (bs 122 0x2feafeaaaaaaebfabaaaebaebaebaeb) 12

def ro114 : LOp :=   .run [.go [] 0] 12 (bs 126 0x2feafeaaaaaaebfababfaebaebaebaeb) 12

def ro115 : LOp :=   .run [.go [] 0] 12 (bs 130 0x2feafeaaaaaaebfbfaaabaebaebaebaeb) 12

def ro116 : LOp :=   .run [.go [] 0] 12 (bs 134 0x2feafeaaaaaaebfbfaafebaebaebaebaeb) 12

def ro117 : LOp :=   .run [.go [] 0] 12 (bs 138 0x2feafeaaaaaaffbfabaaaebaebaebaebaeb) 12

def ro118 : LOp :=   .run [.go [] 0] 12 (bs 142 0x2feafeaaaaaaffbfababfaebaebaebaebaeb) 12

def ro119 : LOp :=   .run [.go [] 0] 12 (bs 146 0x2feafeaaaaaaffbfbfaaabaebaebaebaebaeb) 12

def ro120 : LOp :=   .run [.go [] 0] 12 (bs 150 0x2feafeaaaaaaffbfbfaafebaebaebaebaebaeb) 12

def ro121 : LOp :=   .run [.go [] 0] 12 (bs 154 0x2feafeaaabfaaffbfabaaaebaebaebaebaebaeb) 12

def ro122 : LOp :=   .run [.go [] 0] 12 (bs 158 0x2feafeaaabfaaffbfababfaebaebaebaebaebaeb) 12

def ro123 : LOp :=   .run [.go [] 0] 12 (bs 162 0x2feafeaaabfaaffbfbfaaabaebaebaebaebaebaeb) 12

def ro124 : LOp :=   .run [.go [] 0] 12 (bs 166 0x2feafeaaabfaaffbfbfaafebaebaebaebaebaebaeb) 12

def ro125 : LOp :=   .run [.go [] 0, .lev 14 mw5] 12 (bs 46 0x2feafeafeaab) 12

def ro126 : LOp :=   .run [.go [] 0] 12 (bs 50 0x2feafeafeafeb) 12

def ro127 : LOp :=   .run [.go [] 0] 12 (bs 54 0x2feafefeaaaaeb) 12

def ro128 : LOp :=   .run [.go [] 0] 12 (bs 58 0x2feafefeaabfaeb) 12

def ro129 : LOp :=   .run [.go [] 0] 12 (bs 62 0x2feafefefeaabaeb) 12

def ro130 : LOp :=   .run [.go [] 0] 12 (bs 66 0x2feafefefeafebaeb) 12

def ro131 : LOp :=   .run [.go [] 0, .lev 4 mw1] 12 (bs 32 0xbfbfbfab) 12

def ro132 : LOp :=   .run [.go [] 0] 12 (bs 36 0xbfbfbffeb) 12

def ro133 : LOp :=   .far 0 (bs 29 0xf800ffe) [0, 0] (bs 16 0xbfeb)

def rl12 : List LOp :=   [ro102, ro103, ro104, ro105, ro106, ro107, ro108, ro109, ro110, ro111, ro112, ro113, ro114, ro115, ro116, ro117, ro118, ro119, ro120, ro121,
    ro122, ro123, ro124, ro125,     ro126, ro127, ro128, ro129, ro130, ro131, ro132, ro133]

def rl13 : List LOp :=   [.far 0 (bs 9 0xf8) [1] (bs 16 0xbfeb)]

def rk11 : Kind :=   .fast rl12 rl13 (bs 16 0xbfeb) 2 0 1

def rc20 : Cell :=   ⟨[], 0, rs64, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) rs65 rp7 [1] (bs 48 0xfffafffaeabf) (bs 42 0x1f7ffdf001f) 1 (bs 50
    0x2fffbfebaaaeb) rk11⟩

def rs66 : List Bool :=   bs 124 0xaaffaaaeffaafebfebfafefefebabab

def rs67 : List Bool :=   bs 90 0x2abfeafebaafebabbffeaab

def rp8 : List Op :=   (List.flatten [gs 10, [.lev 6 mw1], gs 12, [.ink 2 iw20, .go [] 0, .go [] 0, .go [] 2], gs 4, [.go [] 1, .ink 1 iw21, .go [] 0, .go [1] 2, .ink 1
    iw22, .go [] 0]])

def rc21 : Cell :=   ⟨[], 0, rs66, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1, 1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) rs67 rp8 [1] (bs 26 0x3ffeabf)
    (bs 20 0x7dfff) 0 (bs     20 0xaaaeb) rk0⟩

def rs68 : List Bool :=   bs 122 0x2abfeaabbfeabfaffafebfabafeffab

def rs69 : List Bool :=   bs 98 0x2abfeaabbfeabfffffefeffab

def rp9 : List Op :=   (List.flatten [[.go [] 0, .go [1, 1] 0], gs 11, [.ink 2 iw23], gs 5, [.go [] 1], gs 18, [.lev 13 mw6, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iw9,
    .go [] 0]])

def rc22 : Cell :=   ⟨[], 0, rs68, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) rs69 rp9 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk0⟩

def rs70 : List Bool :=   bs 122 0x2abfeaabbfeabfaffaafffeafebabab

def rs71 : List Bool :=   bs 102 0x2abfeaabbfeabfaffafebfbfab

def rp10 : List Op :=   (List.flatten [gs 3, [.go [1, 1] 0, .ink 1 iw9], gs 10, [.ink 2 iw10], gs 8, [.go [1] 2, .ink 2 iw6, .go [] 0]])

def rc23 : Cell :=   ⟨[1], 0, rs70, (gs 5), .turn (bs 40 0xaaffbfabab) rs71 rp10 [1] (bs 48 0xfffafffaeabf) (bs 42 0x1f7ffdf001f) 1 (bs 50 0x2fffbfebaaaeb) rk11⟩

def rs72 : List Bool :=   bs 148 0xaafebfebbfbfebaeaababbfeabfebfafeffab

def rs73 : List Bool :=   bs 124 0xaafebfebbfbfebaeaababbfebffeaab

def rp11 : List Op :=   (List.flatten [gs 9, [.go [1] 0, .lev 6 mw1, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iw24], gs 3, [.ink 1 iw4, .go [] 0, .go [1] 2], gs 3, [.ink
    1 iw2], gs 5, [.ink 2     iw25], gs 8, [.lev 5 mw1, .go [] 0, .go [] 1], gs 8, [.lev 6 mw1], gs 5, [.go [1] 2, .lev 4 mw1, .go [] 0]])

def rc24 : Cell :=   ⟨[], 0, rs72, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) rs73 rp11 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk0⟩

def rs74 : List Bool :=   bs 152 0xaafebfebbfbfebaeaababbfebfafefefebabab

def rs75 : List Bool :=   bs 126 0x2abfaffaefeffaebbfafeaaffbffeaab

def rp12 : List Op :=   (List.flatten [gs 9, [.go [1, 1, 1] 0, .lev 6 mw1], gs 14, [.lev 8 mw7], gs 5, [.ink 1 iw2], gs 5, [.ink 2 iw9], gs 3, [.go [1] 2, .go [] 0, .go
    [] 0, .ink 1 iw6, .go     [] 0]])

def ro134 : LOp :=   .run [.go [] 0] 12 (bs 54 0x3faeffafeabfeb) 12

def ro135 : LOp :=   .run [.go [] 0, .ink 1 iw4] 12 (bs 60 0xfebaaaabfebaaab) 9

def ro136 : LOp :=   .run [.go [] 0] 12 (bs 64 0xfebaaaabfebaafeb) 12

def ro137 : LOp :=   .run [.go [] 0] 12 (bs 68 0xfebaafeabfebaaaeb) 12

def ro138 : LOp :=   .run [.go [] 0] 12 (bs 72 0xfebaafeabfebabfaeb) 12

def ro139 : LOp :=   .run [.go [] 0] 12 (bs 76 0xfebaafeabfffaaabaeb) 12

def ro140 : LOp :=   .run [.go [] 0] 12 (bs 80 0xfebaafeabfffaafebaeb) 12

def ro141 : LOp :=   .run [.go [] 0] 12 (bs 100 0xbfaabfebabffeababaaaebaeb) 10

def ro142 : LOp :=   .run [.go [] 0] 12 (bs 104 0xbfaabfebabffeabababfaebaeb) 12

def ro143 : LOp :=   .run [.go [] 0] 12 (bs 108 0xbfaabfebabffeabbfaaabaebaeb) 12

def ro144 : LOp :=   .run [.go [] 0] 12 (bs 112 0xbfaabfebabffeabbfaafebaebaeb) 12

def ro145 : LOp :=   .run [.go [] 0] 12 (bs 116 0xbfabfaaaaaabaaababaaaebaebaeb) 12

def ro146 : LOp :=   .run [.go [] 0] 12 (bs 120 0xbfabfaaaaaabaaabababfaebaebaeb) 12

def ro147 : LOp :=   .run [.go [] 0] 12 (bs 124 0xbfabfaaaaaabaaabbfaaabaebaebaeb) 12

def ro148 : LOp :=   .run [.go [] 0] 12 (bs 128 0xbfabfaaaaaabaaabbfaafebaebaebaeb) 12

def ro149 : LOp :=   .run [.go [] 0] 12 (bs 132 0xbfabfaaaaaabfeaababaaaebaebaebaeb) 12

def ro150 : LOp :=   .run [.go [] 0] 12 (bs 136 0xbfabfaaaaaabfeaabababfaebaebaebaeb) 12

def ro151 : LOp :=   .run [.go [] 0] 12 (bs 140 0xbfabfaaaaaabfeaabbfaaabaebaebaebaeb) 12

def ro152 : LOp :=   .run [.go [] 0] 12 (bs 144 0xbfabfaaaaaabfeaabbfaafebaebaebaebaeb) 12

def ro153 : LOp :=   .run [.go [] 0] 12 (bs 148 0xbfabfaaaafeabfeaababaaaebaebaebaebaeb) 12

def ro154 : LOp :=   .run [.go [] 0] 12 (bs 152 0xbfabfaaaafeabfeaabababfaebaebaebaebaeb) 12

def ro155 : LOp :=   .run [.go [] 0] 12 (bs 156 0xbfabfaaaafeabfeaabbfaaabaebaebaebaebaeb) 12

def ro156 : LOp :=   .run [.go [] 0] 12 (bs 160 0xbfabfaaaafeabfeaabbfaafebaebaebaebaebaeb) 12

def ro157 : LOp :=   .run [.go [] 0, .lev 12 mw8] 12 (bs 46 0x2feafeafeaab) 12

def rl14 : List LOp :=   [ro134, ro135, ro136, ro137, ro138, ro139, ro140, ro141, ro142, ro143, ro144, ro145, ro146, ro147, ro148, ro149, ro150, ro151, ro152, ro153,
    ro154, ro155, ro156, ro157,     ro126, ro127, ro128, ro129, ro130, ro131, ro132, ro133]

def rk12 : Kind :=   .fast rl14 rl13 (bs 16 0xbfeb) 2 0 1

def rc25 : Cell :=   ⟨[], 0, rs74, (List.flatten [[.go [1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) rs75 rp12 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50
    0x3faeffaaabfeb) rk12⟩

def rs76 : List Bool :=   bs 150 0x2abfaffaefeffaebaaaeaeffafebfabafeffab

def rs77 : List Bool :=   bs 126 0x2abfaffaefeffaebaaaffafffefeffab

def rp13 : List Op :=   (List.flatten [gs 8, [.ink 2 iw15], gs 3, [.go [1, 1, 1] 0], gs 8, [.lev 7 mw9], gs 5, [.ink 1 iw2], gs 5, [.ink 2 iw9], gs 3, [.go [1] 2, .go []
    0, .go [] 0, .ink 1     iw6, .go [] 0]])

def rc26 : Cell :=   ⟨[], 0, rs76, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) rs77 rp13 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50
    0x3faeffaaabfeb) rk12⟩

def rs78 : List Bool :=   bs 150 0x2abfaffaefeffaebaaaeaeffaafffeafebabab

def rs79 : List Bool :=   bs 130 0x2abfaffaefeffaebaaaeaeffafebfbfab

def rp14 : List Op :=   (List.flatten [gs 3, [.go [1] 0, .ink 1 iw9, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iw24], gs 3, [.ink 1 iw4, .go [] 0, .go [1] 2], gs 3, [.ink
    1 iw2], gs 5, [.ink 2     iw25], gs 8, [.lev 5 mw1, .go [] 0, .go [] 1], gs 8, [.lev 6 mw1], gs 5, [.go [1] 2, .lev 4 mw1, .go [] 0]])

def rc27 : Cell :=   ⟨[1], 0, rs78, (gs 5), .turn (bs 40 0xaaffbfabab) rs79 rp14 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk0⟩

def rs80 : List Bool :=   bs 154 0x2abfaffaefeffaebaaaeaeffaaffaebfafeffab

def rs81 : List Bool :=   bs 122 0x2abfaffaefeffaebaaaffaeaaaefeab

def rp15 : List Op :=   (List.flatten [gs 8, [.go [1, 1, 1] 0, .ink 2 iw16], gs 24, [.lev 13 mw9, .go [] 0, .go [] 0, .ink 1 iw25], gs 9, [.go [0] 2, .lev 6 mw1], gs 5,
    [.go [1] 2, .ink 2 iw2,     .go [] 0, .ink 1 iw22, .go [] 0]])

def rc28 : Cell :=   ⟨[], 0, rs80, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) rs81 rp15 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk0⟩

def rs82 : List Bool :=   bs 150 0x2abfaffaefeffaebaaaffaeaaaeaefefebabab

def rs83 : List Bool :=   bs 124 0xaafebfebbfbfebaefeabffffeaaaaab

def rp16 : List Op :=   (List.flatten [gs 7, [.go [1, 1, 1] 0, .lev 5 mw1], gs 24, [.lev 13 mw9, .go [] 0, .go [] 0, .ink 1 iw25], gs 9, [.go [0] 2, .lev 6 mw1], gs 5,
    [.go [1] 2, .ink 2 iw2,     .go [] 0, .ink 1 iw22, .go [] 0]])

def rc29 : Cell :=   ⟨[1, 1], 0, rs82, (gs 8), .turn (bs 58 0x2feffaaffbfabab) rs83 rp16 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk0⟩

def rs84 : List Bool :=   bs 148 0xaafebfebbfbfebaeaabfebaaabababafeffab

def rs85 : List Bool :=   bs 128 0xaafebfebbfbfebaeaabfebabfaaaabab

def rp17 : List Op :=   (List.flatten [gs 3, [.ink 1 iw4], gs 7, [.go [1, 1, 1] 0], gs 24, [.lev 17 mw10], gs 3, [.go [1] 2, .ink 1 iw1], gs 4, [.go [] 1], gs 5, [.go []
    1, .ink 2 iw26], gs 3,     [.ink 1 iw4], gs 3, [.go [] 1, .ink 2 iw25], gs 4, [.go [1] 2, .ink 2 iw9, .go [] 0]])

def rc30 : Cell :=   ⟨[1, 1], 0, rs84, (gs 3), .turn (bs 32 0xaaffbfab) rs85 rp17 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) rk0⟩

def rs86 : List Bool :=   bs 156 0xaafebfebbfbfebaeaababbfeabfebfeafebabab

def rs87 : List Bool :=   bs 128 0xaafebfebbfbfebaeaabfebaaababbfab

def rp18 : List Op :=   (List.flatten [gs 4, [.go [1, 1, 1] 0], gs 6, [.ink 1 iw27], gs 3, [.go [1] 2, .ink 1 iw1], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iw26], gs 3,
    [.ink 1 iw4], gs 3,     [.go [] 1, .ink 2 iw25], gs 4, [.go [1] 2, .ink 2 iw9, .go [] 0]])

def rc31 : Cell :=   ⟨[1], 0, rs86, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) rs87 rp18 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb)
    rk0⟩

def gm0 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def gm1 : Mark := ⟨bs 114 0x2aababababbfeabfefeaefebfeaaa, bs 118 0x2aababababbfeabfefeaefebfeaabf, bs 116 0xaaaeaeaeaeffaaffbfabbfaffbfaa, bs 120
    0xaaaeaeaeaeffaaffbfabbfaffbfabf⟩

def gm2 : Mark := ⟨bs 96 0xaaffaaaeffaafebfeabfeaaa, bs 100 0xaaffaaaeffaafebfeabfeaabf, bs 98 0x2abfeaabbfeabfaffaaffbfaa, bs 102 0x2abfeaabbfeabfaffaaffbfabf⟩

def gm3 : Mark := ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩

def gm4 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def gm5 : Mark := ⟨bs 62 0x2abfeabfeabfeaaa, bs 66 0x2abfeabfeabfeaabf, bs 64 0xaaffaaffaaffbfaa, bs 68 0xaaffaaffaaffbfabf⟩

def gm6 : Mark := ⟨bs 214 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfeaaa, bs 218 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfeaabf, bs 216
    0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefeffbfaa, bs 220 0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefeffbfabf⟩

def gi0 : List Bool := bs 16 0xaaff

def gi1 : List Bool := bs 26 0x2abfaff

def gi2 : List Bool := bs 60 0xaafebfeabfefeff

def gi3 : List Bool := bs 18 0x2feff

def gi4 : List Bool := bs 48 0xaaaeaeffaaff

def gi5 : List Bool := bs 34 0x2feffaaff

def gi6 : List Bool := bs 34 0x2abfefeff

def gi7 : List Bool := bs 68 0xbfbfefeffaaaeaeff

def gi8 : List Bool := bs 90 0x2abfefeffaaaeaeffaaaeff

def gi9 : List Bool := bs 24 0xaaaeff

def gi10 : List Bool := bs 44 0xaafebfefeff

/-! The first digits -/

def gs0 : Step := ⟨[], gm0, rc0, rc1, rc2, rc3⟩

def gs1 : Step := ⟨[(gi0, 1)], gm1, rc4, rc5, rc6, rc7⟩

def gs2 : Step := ⟨[], gm0, rc8, rc9, rc10, rc11⟩

def gs3 : Step := ⟨[(gi1, 0)], gm0, rc12, rc13, rc14, rc15⟩

def gs4 : Step := ⟨[(gi0, 0), (gi2, 1)], gm2, rc16, rc17, rc18, rc19⟩

def gs5 : Step := ⟨[], gm0, rc20, rc21, rc22, rc23⟩

def gs6 : Step := ⟨[], gm3, rc0, rc1, rc2, rc3⟩

def gs7 : Step := ⟨[(gi3, 1), (gi1, 0)], gm0, rc24, rc25, rc26, rc27⟩

def gs8 : Step := ⟨[(gi4, 0), (gi3, 1), (gi1, 0)], gm0, rc28, rc29, rc30, rc31⟩

/-! The tape -/

def gapRow : List Step := [gs0, gs1, gs2, gs3, gs4, gs5, gs6, gs7, gs0, gs8, gs0]

/-- The words (less one) and the digits of the row. -/ def gapAt : List (Nat × Nat) := [(97054661640061288726655, 2), (24263665410015322181661, 3),
    (6065916352503830545410, 0), (1516479088125957636351, 2), (379119772031489409079, 3), (94779943007872352265, 0), (23694985751968088065, 0), (5923746437992022008, 0),
    (1480936609498005501, 2), (370234152374501367, 2), (92558538093625340, 1)]

/-- The rest of the counter in front of the stock. -/ def gapRest : List Piece := [.ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 23139634523406327, .lev gm0 1
    5784908630851580, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 1446227157712887, .lev gm0 1 361556789428220, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2
    90389197357047, .lev gm0 1 22597299339260, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 5649324834807, .lev gm0 1 1412331208700, .ink gi4 0, .ink gi3 1, .ink gi1 0,
    .lev gm0 2 353082802167, .lev gm0 1 88270700540, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 22067675127, .lev gm0 1 5516918780, .ink gi4 0, .ink gi3 1, .ink gi1
    0, .lev gm0 2 1379229687, .lev gm0 1 344807420, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 86201847, .lev gm0 1 21550460, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev
    gm0 2 5387607, .lev gm0 1 1346900, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 336717, .lev gm0 0 84178, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 1 21036, .lev
    gm0 0 5258, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 1 1306, .lev gm0 3 325, .ink gi4 0, .ink gi3 1, .ink gi1 0]

/-- The counter behind the stock. -/ def gapDeep : List Piece := [.lev gm4 2 40439442350025536969429, .lev gm0 0 10109860587506384242354, .lev gm0 2
    2527465146876596060588, .ink gi5 0, .ink gi0 0, .ink gi6 1, .lev gm5 1 631866286719149015138, .ink gi7 1, .ink gi8 0, .ink gi9 1, .ink gi10 1, .lev gm6 3
    157966571679787253763, .lev gm3 2 39491642919946813428, .ink gi3 1, .ink gi1 0, .lev gm0 1 9872910729986703348, .lev gm0 0 2468227682496675836, .ink gi4 0, .ink gi3
    1, .ink gi1 0, .lev gm0 2 617056920624168951, .lev gm0 1 154264230156042236, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 38566057539010551, .lev gm0 1
    9641514384752636, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 2410378596188151, .lev gm0 1 602594649047036, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2
    150648662261751, .lev gm0 1 37662165565436, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 9415541391351, .lev gm0 1 2353885347836, .ink gi4 0, .ink gi3 1, .ink gi1
    0, .lev gm0 2 588471336951, .lev gm0 1 147117834236, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 36779458551, .lev gm0 1 9194864636, .ink gi4 0, .ink gi3 1, .ink
    gi1 0, .lev gm0 2 2298716151, .lev gm0 1 574679036, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 143669751, .lev gm0 1 35917436, .ink gi4 0, .ink gi3 1, .ink gi1 0,
    .lev gm0 2 8979351, .lev gm0 1 2244836, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 561201, .lev gm0 2 140299, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 1
    35066, .lev gm0 3 8765, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 2 2183, .lev gm0 1 544, .ink gi4 0, .ink gi3 1, .ink gi1 0, .lev gm0 0 128]

/-- The string right of the stock. -/ def gapC : List Bool := U 74 ++ bs 244 0xbfabfaabfabaeaababbfeabfebbfaaaebaebaebaebaebaebaebaebaebbfaa

def gapL : List LOp := [.run [.go [] 0] 12 (bs 692
    0xbfabfaabfabaeaababbfeabfebbfaaaebaebaebaebaebaebaebaebaebbfabfaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb)
    12, .run [.go [] 0, .lev 75 mw1] 12 (bs 232 0xbfabfaabfabaeaababbfeabfebbfabfaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 19 mw1, .ink 1 iw28] 12 (bs 54
    0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 iw2] 12 (bs 44
    0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run
    [.go [] 0, .ink 1 iw3] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48
    0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
    .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mw1, .lev 1 mw1] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go []
    0] 12 (bs 36 0xbffeabfeb) 12]

/-- The string left of the stock. -/ def gapE : List Bool := bs 246 0x2abfeabfefeffbfabbfebaefeffaebaaffaeabfeabfeabfefeffaeabfefefe

def gapM : Nat := 80878884700051073938702

/-! The checks -/

theorem gs0_ok : gs0.ok gm0 = true := by decide +kernel

theorem gs1_ok : gs1.ok gm0 = true := by decide +kernel

theorem gs2_ok : gs2.ok gm1 = true := by decide +kernel

theorem gs3_ok : gs3.ok gm0 = true := by decide +kernel

theorem gs4_ok : gs4.ok gm0 = true := by decide +kernel

theorem gs5_ok : gs5.ok gm2 = true := by decide +kernel

theorem gs6_ok : gs6.ok gm0 = true := by decide +kernel

theorem gs7_ok : gs7.ok gm3 = true := by decide +kernel

theorem gs8_ok : gs8.ok gm0 = true := by decide +kernel

theorem gapRow_ok : rowOk gm0 gapRow := ⟨gs0_ok, gs1_ok, gs2_ok, gs3_ok, gs4_ok, gs5_ok, gs6_ok, gs7_ok, gs0_ok, gs8_ok, gs0_ok, trivial⟩

end H60438
