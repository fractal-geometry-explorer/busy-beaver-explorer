import Pieces
import RightEnds

/-!
# The programs for the strings made of the machine's own pieces: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by a script (`py/after/piece_runs.py`) from the output of `planOf` and `startP`; Lean checks every program.

`runs` has the 12 strings with the start of a K (4 or 6 cells), at most one piece `x4` or `x6` of a swept digit, and one of the two ends `litP`, `litR`.  With each stands its plan up to the new stock, and the
program from the right end of that stock to one of the two slow rounds.  `runs_life`: each of the 12 strings turns the block behind it into a stock that lasts.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/

def mr0 : Mark := ⟨bs 50 0x2aabbfafeabaa, bs 54 0x2aabbfafeababf, bs 52 0xaaaefebfafeaa, bs 56 0xaaaefebfafeabf⟩
def mr1 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
def mr2 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩
def mr3 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩
def mr4 : Mark := ⟨bs 72 0xbfbfeabfeaabababaa, bs 76 0xbfbfeabfeaababababf, bs 74 0x2feffaaffaaaeaefeaa, bs 78 0x2feffaaffaaaeaefeabf⟩
def mr5 : Mark := ⟨bs 140 0xaaffbfbfeabfefeffaaffaaaefeabababaa, bs 144 0xaaffbfbfeabfefeffaaffaaaefeababababf, bs 142 0x2abfefeffaaffbfbfeabfeaabbfaaeaefeaa, bs 146
    0x2abfefeffaaffbfbfeabfeaabbfaaeaefeabf⟩
def mr6 : Mark := ⟨bs 46 0x2aababbfeaaa, bs 50 0x2aababbfeaabf, bs 48 0xaaaeaeffbfaa, bs 52 0xaaaeaeffbfabf⟩
def mr7 : Mark := ⟨bs 66 0x2abfefefebfeaabaa, bs 70 0x2abfefefebfeaababf, bs 68 0xaaffbfbfaffaafeaa, bs 72 0xaaffbfbfaffaafeabf⟩
def mr8 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩
def mr9 : Mark := ⟨bs 68 0xbfbfefeffbfbfeaaa, bs 72 0xbfbfefeffbfbfeaabf, bs 70 0x2feffbfbfefeffbfaa, bs 74 0x2feffbfbfefeffbfabf⟩
def mr10 : Mark := ⟨bs 64 0xbfbfeabfeaababaa, bs 68 0xbfbfeabfeaabababf, bs 66 0x2feffaaffaaaefeaa, bs 70 0x2feffaaffaaaefeabf⟩
def mr11 : Mark := ⟨bs 140 0xbfbfaffaaffaaaeaeffbfbfeabfeabfeaaa, bs 144 0xbfbfaffaaffaaaeaeffbfbfeabfeabfeaabf, bs 142 0x2fefebfeabfeaababbfefeffaaffaaffbfaa, bs 146
    0x2fefebfeabfeaababbfefeffaaffaaffbfabf⟩
def mr12 : Mark := ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩
def mr13 : Mark := ⟨bs 124 0xaaffbfabababbfeabfefeaefebfeaaa, bs 128 0xaaffbfabababbfeabfefeaefebfeaabf, bs 126 0x2abfefeaeaeaeffaaffbfabbfaffbfaa, bs 130
    0x2abfefeaeaeaeffaaffbfabbfaffbfabf⟩
def mr14 : Mark := ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩
def mr15 : Mark := ⟨bs 114 0x2aababababbfeabfefeaefebfeaaa, bs 118 0x2aababababbfeabfefeaefebfeaabf, bs 116 0xaaaeaeaeaeffaaffbfabbfaffbfaa, bs 120
    0xaaaeaeaeaeffaaffbfabbfaffbfabf⟩
def mr16 : Mark := ⟨bs 96 0xaaffaaaeffaafebfeabfeaaa, bs 100 0xaaffaaaeffaafebfeabfeaabf, bs 98 0x2abfeaabbfeabfaffaaffbfaa, bs 102 0x2abfeaabbfeabfaffaaffbfabf⟩
def mr17 : Mark := ⟨bs 46 0x2abfeabfeaaa, bs 50 0x2abfeabfeaabf, bs 48 0xaaffaaffbfaa, bs 52 0xaaffaaffbfabf⟩
def mr18 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩
def mr19 : Mark := ⟨bs 92 0xbfabbfeabfefeaefebfeaaa, bs 96 0xbfabbfeabfefeaefebfeaabf, bs 94 0x2feaeffaaffbfabbfaffbfaa, bs 98 0x2feaeffaaffbfabbfaffbfabf⟩
def mr20 : Mark := ⟨bs 76 0xbfbfeabfefefeababaa, bs 80 0xbfbfeabfefefeabababf, bs 78 0x2feffaaffbfbfaaefeaa, bs 82 0x2feffaaffbfbfaaefeabf⟩
def ir0 : List Bool := bs 52 0xaaaefebfefeff
def ir1 : List Bool := bs 34 0x2feffaaff
def ir2 : List Bool := bs 16 0xaaff
def ir3 : List Bool := bs 52 0xaaffbfbfefeff
def ir4 : List Bool := bs 18 0x2feff
def ir5 : List Bool := bs 26 0x2abfaff
def ir6 : List Bool := bs 76 0xbfbfeabfefeffaaaeff
def ir7 : List Bool := bs 54 0x2feaeffbfbfaff
def ir8 : List Bool := bs 32 0xaaffaaff
def ir9 : List Bool := bs 24 0xaaaeff
def ir10 : List Bool := bs 36 0xbfbfefeff
def ir11 : List Bool := bs 86 0x2abfefeffbfbfeabfefeff
def ir12 : List Bool := bs 66 0x2abfeaabababbfaff
def ir13 : List Bool := bs 26 0x2feaeff
def ir14 : List Bool := bs 52 0xbfbfefeffaaff
def ir15 : List Bool := bs 28 0xbfbfaff
def ir16 : List Bool := bs 94 0x2feffaaffbfbfefeaeffaaff
def ir17 : List Bool := bs 60 0xaaffbfababbfaff
def ir18 : List Bool := bs 58 0x2feffaaaeffaaff
def ir19 : List Bool := bs 66 0x2abfaffaaffaaaeff
def ir20 : List Bool := bs 62 0x2feffbfbfefeaeff
def ir21 : List Bool := bs 34 0x2abfefeff
def ir22 : List Bool := bs 44 0xbfbfefeaeff
def ir23 : List Bool := bs 50 0x2feffaaffaaff
def ir24 : List Bool := bs 82 0x2feffaaffaaffaaffaaff
def ir25 : List Bool := bs 60 0xaaffbfbfefeaeff
def ir26 : List Bool := bs 68 0xaafebfefeaeaeaeff
def ir27 : List Bool := bs 42 0x2feffaaaeff
def ir28 : List Bool := bs 40 0xaaffaaaeff
def ir29 : List Bool := bs 60 0xaafebfeabfefeff
def ir30 : List Bool := bs 52 0xbfbfeabfefeff
def ir31 : List Bool := bs 114 0x2feffbfbfefeffaaffbfbfefeaeff
def ir32 : List Bool := bs 32 0xaaaeaeff
def ir33 : List Bool := bs 50 0x2aababbfefeff
def ir34 : List Bool := bs 48 0xaaffaaaeaeff
def ir35 : List Bool := bs 60 0xbfbfaffaaffaaff

/-! From the right end of a new stock to the rounds -/

def lr0 : List LOp := [
  .run [.go [] 0, .ink 1 ir0] 12 (bs 72 0xafebfaabfaabfebfeb) 12,
  .run [.go [] 0] 12 (bs 76 0xafebfaabffebfaabfeb) 12,
  .run [.go [] 0] 12 (bs 80 0xafebfaabffebffeabfeb) 12,
  .run [.go [] 0] 12 (bs 116 0xfebaaaabbffeffaaababfbfeabfeb) 8,
  .run [.go [] 0] 12 (bs 120 0xfebaaaabbffeffaaabbfbfbfeabfeb) 12,
  .run [.go [] 0, .ink 1 ir1] 12 (bs 84 0xfebaaaabbffefffeaabab) 12,
  .run [.go [] 0] 12 (bs 88 0xfebaaaabbffefffeaabfeb) 12,
  .run [.go [] 0] 12 (bs 92 0xfebaaaabbffefffefeabfeb) 12,
  .run [.go [] 0, .ink 1 ir2] 12 (bs 74 0x3faebfabfaeffaabfab) 12,
  .run [.go [] 0] 12 (bs 78 0x3faebfabfaeffaabffeb) 12,
  .run [.go [] 0] 12 (bs 82 0x3faebfabfaefffebfbfeb) 12,
  .run [.go [] 0] 12 (bs 86 0x3faebfabfaefffffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 90 0x3ffeaaafebbfbfeffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 94 0x3ffebfafeffabafeffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 98 0x3ffebfafeffabfefeffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 126 0x3faeaaaaefebfaaeaaabfefeffbfbfeb) 9,
  .run [.go [] 0] 12 (bs 130 0x3faeaaaaefebfaaeafeabfefeffbfbfeb) 12,
  .run [.go [] 0, .ink 1 ir3] 12 (bs 76 0xfebaaaabbfafebfaaab) 12,
  .run [.go [] 0] 12 (bs 80 0xfebaaaabbfafebfaafeb) 12,
  .run [.go [] 0] 12 (bs 84 0xfebafeaabbfafeabaaaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xfebafeaabbfafeababfaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xfebafeaabbfafebfaaabaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xfebafeaabbfafebfaafebaeb) 12,
  .run [.go [] 0, .lev 4 mr0] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir4] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ir5] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mr1, .lev 1 mr1] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr1 : List LOp := [
  .run [.go [] 0] 12 (bs 122 0x2fffaeaaffafeaaffbfababaafffaeb) 12,
  .run [.go [] 0] 12 (bs 126 0x2fffaeaaffafeaaffbfabfebafeffaeb) 12,
  .run [.go [] 0] 12 (bs 130 0x2fffaeaaffafeaaffbfabfebfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 134 0x2fffaeaaffafffaaffaabfaabfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 138 0x2fffaeaaffafffaaffaabffeabfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 142 0x2fffaeaaffafffaafffebfbfeabfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 146 0x2fffaeaaffafffaafffffbfbfeabfefeffaeb) 12,
  .far 0 (bs 139 0x3ef80ffe3ffe03ff80fefffe0ffe0f80f80) [4] (bs 170 0x2feaaffaeafeaaaefeaeabfaeffbfbfeabfefeffaeb),
  .run [.go [] 0] 12 (bs 174 0x2feaaffaeafeaaaefffaebfbfeffbfbfeabfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 178 0x2feaaffaeafffabfaefffeabafeffbfbfeabfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeafffabfaefffeabfefeffbfbfeabfefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir11] 12 (bs 88 0xbfaabfebbfbfaaaefeffab) 12,
  .run [.go [] 0] 12 (bs 92 0xbfaabfebbfbfaaaefefffeb) 12,
  .far 0 (bs 85 0xf83fbf80ffffefefe0f80) [4] (bs 116 0xbfaabfebaaabababaabfbfffaeaeb),
  .run [.go [] 0] 12 (bs 120 0xbfaabfebaaabababaabfbfffaffaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xbfaabfebaaabababbfbffebbfaffaeb) 12,
  .run [.go [] 0] 12 (bs 128 0xbfaabfebabfaaabfaabfebabbfaffaeb) 12,
  .run [.go [] 0] 12 (bs 132 0xbfaabfffaabfafeabaaabababbfaffaeb) 12,
  .run [.go [] 0] 12 (bs 136 0xbfaabfffaabfafeabfeaabababbfaffaeb) 12,
  .run [.go [] 0, .ink 2 ir12] 12 (bs 62 0x2feaafffffaafeab) 12,
  .run [.go [] 0] 12 (bs 66 0x2feaafffffaafefeb) 12,
  .run [.go [] 0] 12 (bs 70 0x2feaafffffafefeaeb) 12,
  .run [.go [] 0] 12 (bs 74 0x2feaafffffafefffaeb) 12,
  .run [.go [] 0] 12 (bs 78 0x2feafeaaaaafeaeffaeb) 12,
  .run [.go [] 0] 12 (bs 82 0x2feafeaaaafefeaeffaeb) 12,
  .run [.go [] 0, .ink 2 ir13] 12 (bs 48 0xbfabfaafeaab) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaafeafeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfafeaaaaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfafeaabfaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfafefeaabaeb) 12,
  .run [.go [] 0] 12 (bs 68 0xbfabfafefeafebaeb) 12,
  .run [.go [] 0, .lev 4 mr1] 12 (bs 42 0x3faeaaafeab) 11,
  .run [.go [] 0] 12 (bs 46 0x3faeaaafefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x3faeaafefeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x3faeaafefffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x3faefefeaeffaeb) 12,
  .run [.go [] 0, .ink 2 ir13] 12 (bs 48 0xfebaaaababab) 9,
  .run [.go [] 0] 12 (bs 52 0xfebaaaababfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfebaaabfaabfeb) 12,
  .run [.go [] 0] 12 (bs 60 0xfebaaabffeabfeb) 12,
  .run [.go [] 0] 12 (bs 64 0xfebafebfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 68 0xfebafffbfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfaabffffeffbfbfeabfeb) 10,
  .run [.go [] 0] 12 (bs 92 0xbfabfaaaafeffbfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfabfaaafefeffbfbfeabfeb) 12,
  .run [.go [] 0, .ink 1 ir14] 12 (bs 42 0x2feafefeaab) 12,
  .run [.go [] 0] 12 (bs 46 0x2feafefeafeb) 12,
  .run [.go [] 0, .lev 2 mr1, .lev 1 mr1] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr2 : List LOp := [
  .run [.go [] 0] 12 (bs 128 0xbffebabfaaabfebafeffbfabbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 132 0xbffebabfaaabfebfefeffbfabbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 136 0xbffebabfafebfaabfefeffbfabbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 140 0xbffebabfafebffeabfefeffbfabbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 144 0xbffffaabfafffbfeabfefeffbfabbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 148 0xbffffaabffeabfbfeabfefeffbfabbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 152 0xbffffaabffebfbfbfeabfefeffbfabbfeabfeb) 12,
  .far 0 (bs 145 0xf8fff8fe0ffe03ff8fff80ffefffe0f80000) [4, 5] (bs 204 0xfebaaaababbfeabfebaaabaaabbfbfeabfefeffbfabbfeabfeb),
  .run [.go [] 0, .ink 1 ir16] 12 (bs 108 0xfebaaaababbfeabfebaaabaafeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfebaaaababbfeabfebaafebaaaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeabfebaafebabfaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xfebaaaababbfeabfebaafffaaabaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xfebaaaababbfeabfebaafffaafebaeb) 12,
  .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeabfebafeffaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 132 0xfebafeaababbfeabfebafeffabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xbfaabfffaaeaababbfeabfffaaeaaaabaebaeb) 10,
  .run [.go [] 0] 12 (bs 156 0xbfaabfffaaeaababbfeabfffaaeaaafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 160 0xbfaabfffaaeaababbfeabfffaaebfaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 164 0xbfaabfffaaeaababbfeabfffaaebfabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xbfaabfffaaeaababbfeabfffaaffaaaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 172 0xbfaabfffaaeaababbfeabfffaaffaaafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 176 0xbfaabfffaaeaababbfeabfffaaffbfaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 180 0xbfaabfffaaeaababbfeabfffaaffbfabfaebaebaebaeb) 12,
  .run [.go [] 0, .lev 9 mr3] 12 (bs 100 0xbfabfaabfabaeaabfebaaabab) 12,
  .run [.go [] 0] 12 (bs 104 0xbfabfaabfabaeaabfebaaabfeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbfabfaabfabaeaabfebafeabfeb) 12,
  .run [.go [] 0, .ink 1 ir2] 12 (bs 90 0x2feafeaafeaebbfaafffeab) 12,
  .run [.go [] 0] 12 (bs 94 0x2feafeaafeaebbfaafffefeb) 12,
  .run [.go [] 0] 12 (bs 98 0x2feafeaafeaebbfafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 102 0x2feafeaafeaebbfafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 106 0x2feafeaafeaebbfafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 110 0x2feafeaafeaebbfaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir4] 12 (bs 84 0xbfbfaabfbfeabfaaeffab) 12,
  .run [.go [] 0] 12 (bs 88 0xbfbfaabfbfeabfaaefffeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbfbfabfbfbfebfbfabaeaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfbfabfbfbfebfbfabaffaeb) 12,
  .run [.go [] 0] 12 (bs 100 0xbfbfabfbfbfebfbffffaffaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfbfbfbfabfebfbfebbfaffaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbfbfbfbfbfaabffebabbfaffaeb) 12,
  .far 0 (bs 101 0xfbe03efefe0fe0f800ffe0ffe) [1] (bs 108 0xfebbfabfebaafebababbfaffaeb),
  .run [.go [] 0] 12 (bs 128 0xbfaabfebaaabfebafeffababbfaffaeb) 10,
  .run [.go [] 0] 12 (bs 132 0xbfaabfebafeabfffaaebfababbfaffaeb) 12,
  .run [.go [] 0] 12 (bs 136 0xbfaabfebafeabfffaaffbfababbfaffaeb) 12,
  .run [.go [] 0, .ink 2 ir17] 12 (bs 68 0xbffeabfffbffeabab) 12,
  .run [.go [] 0] 12 (bs 72 0xbffeabfffbffeabfeb) 12,
  .run [.go [] 0] 12 (bs 76 0xbffebffeaabbfeabfeb) 12,
  .far 0 (bs 69 0xf8fff8fefff800f80) [4] (bs 100 0xbfaabfebabfbfeaabbfeabfeb),
  .run [.go [] 0] 12 (bs 104 0xbfaabfebbfbfbfeaabbfeabfeb) 12,
  .far 0 (bs 97 0xf8fff8fefff80ffefefe0f80) [4] (bs 128 0xbfaabfebaaabababbfbfeaabbfeabfeb),
  .run [.go [] 0, .ink 1 ir18] 12 (bs 68 0xbfaabfebaaababfeb) 12,
  .run [.go [] 0] 12 (bs 72 0xbfaabfebaabfaabfeb) 12,
  .run [.go [] 0] 12 (bs 76 0xbfaabfebaabffeabfeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbfaabfebfebfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfaabfebfffbfbfeabfeb) 12,
  .run [.go [] 0, .ink 1 ir1] 12 (bs 48 0xbffffaaaabab) 12,
  .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12,
  .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb),
  .run [.go [] 0, .ink 1 ir2] 12 (bs 62 0x2fffaaffaeaeafeb) 12,
  .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12,
  .run [.go [] 0] 12 (bs 70 0x2fffaaffaefeabfaeb) 12,
  .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb),
  .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12,
  .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaeaaaeaefeaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaeaaaeaefeabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaeaefeaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 130 0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaeaeaeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaeaeaeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffaaaeaefeaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 146 0x3faeabfafeaaffaaaeaefeabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaeaeaeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaeaeaeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffaaaeaefeaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 162 0x3faeabfafffaaffaaaeaefeabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaeaeaeaabaebaebaebaebaeb) 10,
  .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaeaeaeafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffaaaeaefeaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 194 0x2feaaffaeabffeffaaffaaaeaefeabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaeaeaeaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaeaeaeafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffaaaeaefeaaaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 210 0x2feaaffaebfaafeffaaffaaaeaefeabfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaeaeaeaabaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaeaeaeafebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 222 0x2feaaffaebfafefeffaaffaaaeaefeaaaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 226 0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 17 mr4] 12 (bs 56 0xbffeabfffafeab) 12]
def lr3 : List LOp := [
  .run [.go [] 0, .ink 1 ir0, .ink 1 ir15] 12 ([]) 12,
  .run [.go [] 0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr4 : List LOp := [
  .run [.go [] 0] 12 (bs 88 0xfebbfeaabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xfebbfefeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xfebbfefeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xfebaaaababbfeaaaaebaebaebaebaeb) 9,
  .run [.go [] 0] 12 (bs 128 0xfebaaaababbfeaabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 132 0xfebaaaababbfefeaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 136 0xfebaaaababbfefeafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 140 0xfebafeaababbfeaaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 144 0xfebafeaababbfeaabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 148 0xfebafeaababbfefeaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xfebafeaababbfefeafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 14 mr6] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir4] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ir5] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mr1, .lev 1 mr1] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr5 : List LOp := [
  .run [.go [] 0] 12 (bs 48 0xaaafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaebaebaeb) 12,
  .run [.go [] 0, .lev 7 mr1] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr6 : List LOp := [
  .run [.go [] 0, .ink 2 ir13] 12 (bs 60 0xbfabbfebfeabfeb) 12,
  .run [.go [] 0] 12 (bs 72 0xfebbffebaabfeabfeb) 11,
  .run [.go [] 0] 12 (bs 76 0xfebbffebfeabfeabfeb) 12,
  .run [.go [] 0] 12 (bs 104 0xfebaafeabfebaabfeabfeabfeb) 9,
  .run [.go [] 0] 12 (bs 108 0xfebaafeabfebfeabfeabfeabfeb) 12,
  .run [.go [] 0] 12 (bs 128 0xbfaabfebaaaebfaabfeabfeabfeabfeb) 10,
  .run [.go [] 0] 12 (bs 132 0xbfaabfebaaaebffeabfeabfeabfeabfeb) 12,
  .run [.go [] 0] 12 (bs 136 0xbfaabfebabffffbfeabfeabfeabfeabfeb) 12,
  .run [.go [] 0] 12 (bs 140 0xbfaabfebbfaaabfbfeabfeabfeabfeabfeb) 12,
  .run [.go [] 0] 12 (bs 144 0xbfaabfebbfaabfbfbfeabfeabfeabfeabfeb) 12,
  .run [.go [] 0, .ink 1 ir24] 12 (bs 60 0xbfaabfebbffeaab) 12,
  .run [.go [] 0] 12 (bs 64 0xbfaabfebbffeafeb) 12,
  .run [.go [] 0] 12 (bs 68 0xbffeabfebaaaaaaeb) 12,
  .run [.go [] 0] 12 (bs 72 0xbffeabfebaaaabfaeb) 12,
  .run [.go [] 0] 12 (bs 76 0xbffeabfebaafeaabaeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbffeabfebaafeafebaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbffeabfebafeaaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbffeabfebafeaabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbffeabfebafefeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbffeabfebafefeafebaebaeb) 12,
  .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb),
  .run [.go [] 0] 12 (bs 108 0xfebbfeabfffaaeaabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfebbfeabfffaaefeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xfebbfeabfffaaefeafebaebaebaeb) 12,
  .run [.go [] 0, .lev 8 mr1] 12 (bs 58 0x3faeffaafffefeb) 12,
  .run [.go [] 0] 12 (bs 62 0x3faeffafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 66 0x3faeffafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 70 0x3faeffafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 74 0x3faeffaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir4] 12 (bs 72 0xfebaaaabfffaafebab) 9,
  .run [.go [] 0] 12 (bs 76 0xfebaaaabfffaafebfeb) 12,
  .run [.go [] 0, .ink 1 ir5] 12 (bs 64 0xbfaabfebaafeabab) 10,
  .run [.go [] 0] 12 (bs 68 0xbfaabfebaafeabfeb) 12,
  .run [.go [] 0, .ink 1 ir2] 12 (bs 50 0x2fffaaffaeaab) 12,
  .run [.go [] 0] 12 (bs 54 0x2fffaaffaeafeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2fffaafffeaaaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2fffaafffeabfaeb) 12,
  .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb),
  .run [.go [] 0] 12 (bs 98 0x3faeaaaaffaeaaaeaeafebaeb) 12,
  .run [.go [] 0] 12 (bs 102 0x3faeaaaaffaeaaaefeaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaefeabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaffaaaeaeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaffaaaeaeafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaefeaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaefeabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 126 0x3faeabfafeaaffaaaeaeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 130 0x3faeabfafeaaffaaaeaeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaefeaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaefeabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 142 0x3faeabfafffaaffaaaeaeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 146 0x3faeabfafffaaffaaaeaeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaefeaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaefeabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 174 0x2feaaffaeabffeffaaffaaaeaeaabaebaebaebaebaeb) 10,
  .run [.go [] 0] 12 (bs 178 0x2feaaffaeabffeffaaffaaaeaeafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaefeaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaefeabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 190 0x2feaaffaebfaafeffaaffaaaeaeaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 194 0x2feaaffaebfaafeffaaffaaaeaeafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaefeaaaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaefeabfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 206 0x2feaaffaebfafefeffaaffaaaeaeaabaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 210 0x2feaaffaebfafefeffaaffaaaeaeafebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaefeaaaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaefeabfaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 17 mr10] 12 (bs 56 0xbffeabfffafeab) 12]
def lr7 : List LOp := [
  .run [.go [] 0] 12 (bs 76 0xfebbfeaabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfebaaaababbfeaaaaebaebaebaeb) 9,
  .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 132 0xfebafeaababbfeaabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 140 0xfebafeaababbfefeafebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 12 mr6] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir4] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ir5] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mr1, .lev 1 mr1] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr8 : List LOp := [
  .run [.go [] 0] 12 (bs 100 0xaabfaaabfebbffffaffaffaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xbfaabfeabfbfaeabfebbffeaaffaeb) 10,
  .run [.go [] 0] 12 (bs 124 0xbfaabfeabfbfaeabfebbffffaaffaeb) 12,
  .run [.go [] 0, .ink 2 ir2] 12 (bs 100 0xbfabfaabffebfeabfeabfebab) 12,
  .run [.go [] 0] 12 (bs 104 0xbfabfaabffebfeabfeabfebfeb) 12,
  .run [.go [] 0] 12 (bs 116 0xfebfeaabaaabaabfeabfebfaabfeb) 11,
  .run [.go [] 0] 12 (bs 120 0xfebfeaabaaabaabfeabfebffeabfeb) 12,
  .run [.go [] 0] 12 (bs 124 0xfebfeaabaaabfeabfebfabfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 128 0xfebfeaabaaabfeabfebfbfbfbfeabfeb) 12,
  .run [.go [] 0, .ink 1 ir1] 12 (bs 92 0xfebfeaabaaabfeabfffbfab) 12,
  .run [.go [] 0] 12 (bs 96 0xfebfeaabaaabfeabfffbffeb) 12,
  .run [.go [] 0] 12 (bs 100 0xfebfeaabaaabfebffeaabbfeb) 12,
  .run [.go [] 0] 12 (bs 104 0xfebfeaabafebfabfbfeaabbfeb) 12,
  .run [.go [] 0] 12 (bs 108 0xfebfeaabafebfbfbfbfeaabbfeb) 12,
  .run [.go [] 0, .ink 1 ir27] 12 (bs 64 0xfebfeaabafffbfab) 12,
  .run [.go [] 0] 12 (bs 68 0xfebfeaabafffbffeb) 12,
  .run [.go [] 0] 12 (bs 72 0xfebfefeabfeaabbfeb) 12,
  .run [.go [] 0, .ink 1 ir28] 12 (bs 30 0x3ffebfab) 12,
  .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12,
  .run [.go [] 0] 12 (bs 62 0x3faeaaaaefffbfeb) 9,
  .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12,
  .run [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12,
  .run [.go [] 0, .ink 1 ir4] 12 (bs 50 0x3faefeaabfeab) 12,
  .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12,
  .run [.go [] 0] 12 (bs 58 0x3faefeabfafeaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb) 12,
  .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9,
  .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaebfaafeffaeb) 12,
  .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfafefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir4] 12 (bs 72 0xfebaaaababfffafeab) 12,
  .run [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12,
  .run [.go [] 0] 12 (bs 80 0xfebaaaababffffefeaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12,
  .run [.go [] 0, .ink 2 ir9, .lev 1 mr1] 12 (bs 36 0xfebaaafeb) 12,
  .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12,
  .run [.go [] 0] 12 (bs 44 0xfebbfabfaeb) 12,
  .run [.go [] 0, .lev 3 mr1] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr9 : List LOp := [
  .run [.go [] 0] 12 (bs 104 0xfebbfeabfeaabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xfebbfeabfefeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfebbfeabfefeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 140 0xfebaaaababbfeabfeaaaaebaebaebaebaeb) 9,
  .run [.go [] 0] 12 (bs 144 0xfebaaaababbfeabfeaabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 148 0xfebaaaababbfeabfefeaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xfebaaaababbfeabfefeafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 156 0xfebafeaababbfeabfeaaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 160 0xfebafeaababbfeabfeaabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 164 0xfebafeaababbfeabfefeaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xfebafeaababbfeabfefeafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 14 mr14] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir4] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ir5] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mr1, .lev 1 mr1] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr10 : List LOp := [
  .run [.go [] 0] 12 (bs 136 0xbfaaefeaabaabfeaabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 140 0xbfaaefeaabaabfefeaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 144 0xbfaaefeaabaabfefeafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 148 0xbfaaefeaabfeabfeaaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xbfaaefeaabfeabfeaabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 156 0xbfaaefeaabfeabfefeaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 160 0xbfaaefeaabfeabfefeafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 164 0xbfaaefefeabfeabfeaaaaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xbfaaefefeabfeabfeaabfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 172 0xbfaaefefeabfeabfefeaabaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 176 0xbfaaefefeabfeabfefeafebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 16 mr17] 12 (bs 38 0x2fefebbfab) 12,
  .run [.go [] 0] 12 (bs 42 0x2fefebbffeb) 12,
  .run [.go [] 0] 12 (bs 78 0x3faebfaaaeaeaeffbfeb) 8,
  .run [.go [] 0] 12 (bs 82 0x3faebfaaaeaffaebfbfeb) 12,
  .run [.go [] 0] 12 (bs 86 0x3faebfaaaeaffaffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 90 0x3faebfaafeafeaaffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 94 0x3faebfaafeafffaaffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 98 0x3faebfafeaafeffaaffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 102 0x3faebfafeafefeffaaffbfbfeb) 12,
  .run [.go [] 0, .ink 1 ir30] 12 (bs 48 0xfebafffaaaab) 12,
  .run [.go [] 0] 12 (bs 52 0xfebafffaaafeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfebafffbfaaaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xfebafffbfabfaeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbfaabffffeffaaaabaeb) 10,
  .run [.go [] 0] 12 (bs 84 0xbfaabffffeffaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfaabffffeffbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbfaabffffeffbfabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfabfaaaafeffaaaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 100 0xbfabfaaaafeffaaafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfabfaaaafeffbfaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbfabfaaaafeffbfabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xbfabfaaafefeffaaaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xbfabfaaafefeffaaafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xbfabfaaafefeffbfaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xbfabfaaafefeffbfabfaebaebaebaeb) 12,
  .run [.go [] 0, .lev 9 mr18] 12 (bs 42 0x2feafefeaab) 12,
  .run [.go [] 0] 12 (bs 46 0x2feafefeafeb) 12,
  .run [.go [] 0, .lev 2 mr1, .lev 1 mr1] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lr11 : List LOp := [
  .run [.go [] 0] 12 (bs 74 0x3faeaaaaeaeffbfbfeb) 9,
  .run [.go [] 0] 12 (bs 78 0x3faebfaaaeaeffbfbfeb) 12,
  .run [.go [] 0, .ink 1 ir33] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ir4] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ir5] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mr1, .lev 1 mr1] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

/-! The strings -/

def run0 : Run := (wayK4.start ++ litP, ⟨(List.flatten [gs 8, [.go [1] 0], gs 3, [.ink 2 ir6], gs 6, [.ink 1 ir7], gs 5, [.ink 1 ir8], gs 5, [.go [1] 0, .lev 4 mr1, .lev
    1 mr1], gs 3, [.go [1] 0], gs 3, [.ink 2 ir4], gs 6, [.ink 2 ir4, .go [] 0, .go [] 0, .ink 1 ir9], gs 4, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 ir10], gs 3,
    [.ink 1 ir2, .go [] 0, .go [1, 1, 0] 2], gs 4]), .turn [1] (bs 132 0xfffbfabfeababbfbffffaaaefebfefeff) (bs 126 0x1f01ffc07dfdfff007f7f007ffc7ffff) 0 (bs 126
    0x2bfafeaafeaaffaeaeaabbfaffbfbfeb)⟩, lr0)
theorem run0_ok : okRun run0 = true := by decide +kernel
def run1 : Run := (wayK4.start ++ (x4 ++ litP), ⟨(List.flatten [gs 8, [.go [1] 0], gs 3, [.ink 2 ir6], gs 6, [.ink 1 ir7], gs 5, [.ink 1 ir8], gs 5, [.go [1] 0, .lev 4
    mr1, .lev 1 mr1], gs 3, [.go [1, 1] 0], gs 3, [.ink 2 ir4], gs 6, [.ink 2 ir4], gs 3, [.ink 1 ir2], gs 4, [.ink 1 ir4], gs 4, [.ink 1 ir15], gs 9, [.go [1, 1, 1] 0,
    .lev 6 mr1], gs 21, [.go [1, 1, 0, 3] 2], gs 12, [.lev 18 mr2], gs 16, [.lev 9 mr1], gs 4, [.ink 1 ir15, .go [] 0]]), .turn [1] (bs 124
    0xfffabfbffebfeabfebfefeaefefffbf) (bs 118 0x1f07fffdfc1ffc07c7ffc07c7f07ff) 0 (bs 118 0x2fffaeaaffafeaaffbfababaafeaeb)⟩, lr1)
theorem run1_ok : okRun run1 = true := by decide +kernel
def run2 : Run := (wayK4.start ++ (x6 ++ litP), ⟨(List.flatten [gs 8, [.go [1] 0], gs 3, [.ink 2 ir6], gs 6, [.ink 1 ir7], gs 5, [.ink 1 ir8], gs 5, [.go [1] 0, .lev 4
    mr1, .lev 1 mr1], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 ir4], gs 6, [.ink 2 ir4], gs 4, [.ink 1 ir19], gs 5, [.go [1, 1, 1] 0], gs 8, [.lev 8 mr2],
    gs 5]), .turn [1, 1, 0, 3, 3] (bs 128 0xaaffaaffaefffaebfffffefeaeffaaff) (bs 124 0x7c7ffc7f07ff1fc7f7f07c07c7f07ff) 0 (bs 124 0xbffebabfaaababbfeffbfabbfeabfeb)⟩,
    lr2)
theorem run2_ok : okRun run2 = true := by decide +kernel
def run3 : Run := (wayK4.start ++ litR, ⟨(List.flatten [gs 8, [.go [1] 0], gs 3, [.ink 2 ir6], gs 6, [.ink 1 ir7], gs 5, [.ink 1 ir8], gs 5, [.go [1] 0, .lev 4 mr1, .lev
    1 mr1], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 ir4], gs 6, [.ink 2 ir4, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 ir19, .go [] 0, .go [1, 1,
    1, 1] 0], gs 15, [.go [1, 1] 0], gs 32, [.lev 26 mr5], gs 20, [.lev 11 mr3, .go [] 0, .go [] 0, .go [1] 0, .ink 1 ir13], gs 3, [.go [] 1, .go [] 0]]), .turn [1] (bs
    86 0x3faabffffaaaefebfefeff) (bs 80 0x7c07ff01f7f7ffc1fc1f) 1 (bs 88 0xbfbfaeaeaabbfaffbfbfeb)⟩, lr3)
theorem run3_ok : okRun run3 = true := by decide +kernel
def run4 : Run := (wayK4.start ++ (x4 ++ litR), ⟨(List.flatten [gs 8, [.go [1] 0], gs 3, [.ink 2 ir6], gs 6, [.ink 1 ir7], gs 5, [.ink 1 ir8], gs 5, [.go [1] 0, .lev 4
    mr1, .lev 1 mr1], gs 3, [.go [1, 1] 0], gs 3, [.ink 2 ir4], gs 6, [.ink 2 ir4], gs 3, [.ink 1 ir2], gs 4, [.ink 1 ir4], gs 4, [.ink 1 ir15], gs 9, [.go [1, 1, 1] 0,
    .lev 6 mr1], gs 12, [.ink 2 ir20], gs 10, [.lev 6 mr1, .go [] 0, .go [1, 1, 1, 1] 0], gs 32, [.lev 18 mr7], gs 5, [.go [1, 1] 0], gs 18, [.lev 13 mr8], gs 14, [.lev 8
    mr1, .go [] 0, .ink 1 ir5, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 ir21], gs 8, [.ink 2 ir10], gs 5, [.go [] 1, .ink 1 ir10, .lev 1 mr1, .go
    [] 0, .go [1] 2], gs 9]), .turn [1] (bs 74 0x3ffffbfabfaebaebaeb) (bs 68 0x7df7df7df7dffffc0) 2 (bs 84 0xfebbfeaaaaebaebaebaeb)⟩, lr4)
theorem run4_ok : okRun run4 = true := by decide +kernel
def run5 : Run := (wayK4.start ++ (x6 ++ litR), ⟨(List.flatten [gs 8, [.go [1] 0], gs 3, [.ink 2 ir6], gs 6, [.ink 1 ir7], gs 5, [.ink 1 ir8], gs 5, [.go [1] 0, .lev 4
    mr1, .lev 1 mr1], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 ir4], gs 6, [.ink 2 ir4], gs 3, [.go [1] 0, .ink 1 ir19, .go [] 0, .go [] 0, .go [1, 1] 0,
    .ink 1 ir2], gs 20, [.lev 11 mr3], gs 5, [.ink 1 ir4], gs 7, [.ink 2 ir4], gs 5, [.ink 2 ir9], gs 9, [.go [1, 1, 1] 0, .lev 6 mr1], gs 8, [.ink 2 ir22], gs 3, [.ink 1
    ir2], gs 21, [.go [1, 1, 1, 1] 0], gs 24, [.lev 24 mr9], gs 8, [.lev 5 mr1], gs 7, [.ink 1 ir23], gs 3, [.ink 1 ir9, .go [] 0, .go [] 0, .lev 2 mr1, .go [] 0, .go []
    1, .go [] 0, .go [] 1], gs 12, [.lev 9 mr3, .go [] 0, .go [] 1], gs 7, [.go [] 1, .lev 6 mr1], gs 7]), .turn [1] (bs 50 0x3ffefeafebaeb) (bs 44 0x7df7df7ffff) 0 (bs
    44 0xaaaabaebaeb)⟩, lr5)
theorem run5_ok : okRun run5 = true := by decide +kernel
def run6 : Run := (wayK6.start ++ litP, ⟨(List.flatten [gs 12, [.ink 2 ir6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 1 ir7], gs 5, [.ink 1 ir8], gs 6, [.lev 4 mr1,
    .lev 1 mr1], gs 4, [.ink 2 ir2], gs 15, [.go [1, 1, 1] 0], gs 27, [.go [1, 1, 0, 3] 2], gs 20, [.lev 33 mr11], gs 3]), .turn [1] (bs 100 0xfffabfbfabaeabfffabfbffeb)
    (bs 94 0x1f7c7f07ff7f07df7c7f07ff) 0 (bs 94 0x2feaeffaffaaeaefeaeffaeb)⟩, lr6)
theorem run6_ok : okRun run6 = true := by decide +kernel
def run7 : Run := (wayK6.start ++ (x4 ++ litP), ⟨(List.flatten [gs 12, [.ink 2 ir6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 1 ir7], gs 5, [.ink 1 ir8], gs 6, [.lev 4
    mr1, .lev 1 mr1, .go [1] 0], gs 3, [.ink 2 ir2], gs 5, [.ink 2 ir13], gs 7, [.ink 2 ir25], gs 4, [.go [1, 1] 0], gs 8, [.ink 2 ir26], gs 9, [.go [1, 1] 0], gs 3, [.go
    [0] 2], gs 8, [.lev 12 mr12], gs 7, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 ir25], gs 3, [.ink 1 ir13, .go [] 0, .go [] 0, .go [] 1, .ink 1 ir2], gs 3, [.go [] 1, .go
    [] 0, .go [1] 2, .ink 1 ir10], gs 9]), .turn [1] (bs 62 0x3ffffbfabfaebaeb) (bs 56 0x7df7df7dffffc0) 2 (bs 72 0xfebbfeaaaaebaebaeb)⟩, lr7)
theorem run7_ok : okRun run7 = true := by decide +kernel
def run8 : Run := (wayK6.start ++ (x6 ++ litP), ⟨(List.flatten [gs 12, [.ink 2 ir6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 1 ir7], gs 5, [.ink 1 ir8], gs 6, [.lev 4
    mr1, .lev 1 mr1], gs 3, [.go [1] 0, .ink 2 ir2], gs 35, [.go [1, 1, 1] 0], gs 16, [.lev 27 mr13], gs 4, [.go [1, 1, 0] 2, .ink 2 ir13, .go [] 0]]), .turn [1] (bs 102
    0x3ffefeaffaaeaefeabbfebbfff) (bs 96 0x7c01fc01fc1f7f7f07c7ffff) 0 (bs 96 0xaabfaaabfebbffffaffaeaeb)⟩, lr8)
theorem run8_ok : okRun run8 = true := by decide +kernel
def run9 : Run := (wayK6.start ++ litR, ⟨(List.flatten [gs 12, [.ink 2 ir6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 1 ir7], gs 5, [.ink 1 ir8], gs 6, [.lev 4 mr1,
    .lev 1 mr1], gs 3, [.go [1] 0, .ink 2 ir2], gs 5, [.go [1, 1] 0], gs 33, [.go [1, 1, 1, 1] 0, .lev 21 mr15], gs 16, [.lev 9 mr1, .go [] 0, .ink 1 ir5, .go [] 0, .go
    [1, 1] 0, .lev 3 mr1], gs 3, [.ink 1 ir2], gs 7, [.go [1, 1, 1] 0], gs 4, [.ink 2 ir29], gs 7, [.go [] 1], gs 15, [.go [] 1], gs 3, [.go [1] 2], gs 8, [.lev 19 mr16,
    .go [] 0, .go [] 1], gs 8, [.lev 6 mr1, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7]), .turn [1] (bs 90 0x3ffffaaffbfabfaebaebaeb) (bs 84 0x7df7df7df7dffffc7ffc0) 2
    (bs 100 0xfebbfeabfeaaaaebaebaebaeb)⟩, lr9)
theorem run9_ok : okRun run9 = true := by decide +kernel
def run10 : Run := (wayK6.start ++ (x4 ++ litR), ⟨(List.flatten [gs 12, [.ink 2 ir6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 1 ir7], gs 5, [.ink 1 ir8], gs 6, [.lev 4
    mr1, .lev 1 mr1, .go [1] 0], gs 3, [.ink 2 ir2], gs 5, [.ink 2 ir13], gs 3, [.go [1] 0], gs 5, [.go [1, 1] 0], gs 7, [.ink 2 ir31], gs 5, [.ink 2 ir9], gs 3, [.go [1,
    1, 1, 1] 0, .lev 3 mr1], gs 5, [.go [1, 1] 0, .ink 2 ir15], gs 7, [.ink 2 ir32], gs 7, [.ink 2 ir4], gs 4, [.ink 2 ir9], gs 4, [.lev 3 mr1], gs 10, [.lev 6 mr1], gs
    3, [.go [1, 1] 0, .lev 3 mr1], gs 3, [.ink 1 ir5], gs 3, [.go [] 1], gs 13]), .turn [1] (bs 130 0x3ffebfbfeafffaffbfabfaebaebaebaeb) (bs 124
    0x7df7df7df7df7dffffc07c07ffffc1f) 1 (bs 132 0xbfaaefeaabaabfeaaaaebaebaebaebaeb)⟩, lr10)
theorem run10_ok : okRun run10 = true := by decide +kernel
def run11 : Run := (wayK6.start ++ (x6 ++ litR), ⟨(List.flatten [gs 12, [.ink 2 ir6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 1 ir7], gs 5, [.ink 1 ir8], gs 6, [.lev 4
    mr1, .lev 1 mr1], gs 3, [.go [1] 0, .ink 2 ir2], gs 39, [.go [1, 1, 1] 0, .lev 21 mr19], gs 4, [.go [1, 1, 1, 1] 0], gs 6, [.ink 1 ir14], gs 5, [.go [1, 1] 0, .go []
    0, .go [] 0, .ink 2 ir1], gs 5, [.ink 1 ir4], gs 8, [.lev 5 mr1], gs 10, [.lev 6 mr1], gs 5, [.ink 1 ir8], gs 22, [.lev 12 mr18], gs 8, [.go [1, 1, 1] 0, .ink 2
    ir34], gs 9, [.go [] 1], gs 23, [.go [] 1, .lev 18 mr20], gs 3, [.go [] 1], gs 3, [.ink 1 ir35], gs 6, [.go [] 1, .ink 2 ir21], gs 3]), .turn [1] (bs 36 0xffffefeff)
    (bs 30 0x1f01ffc0) 2 (bs 46 0x3faeffbfbfeb)⟩, lr11)
theorem run11_ok : okRun run11 = true := by decide +kernel

def runs : List Run := [run0, run1, run2, run3, run4, run5, run6, run7, run8, run9, run10, run11]

theorem runs_ok : ∀ x ∈ runs, okRun x = true := by
  simp only [runs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨run0_ok, run1_ok, run2_ok, run3_ok, run4_ok, run5_ok, run6_ok, run7_ok, run8_ok, run9_ok, run10_ok, run11_ok⟩

/-- All rows of n pieces. -/
def pieceRows : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (pieceRows n).flatMap fun z => [x4 ++ z, x6 ++ z]

/-- **The list is complete**: every start, every row of at most one piece, both ends. -/
theorem runs_all : ∀ s ∈ [wayK4.start, wayK6.start], ∀ b ∈ [litP, litR], ∀ n ∈ [0, 1], ∀ z ∈ pieceRows n, s ++ z ++ b ∈ runs.map (·.1) := by decide +kernel

/-- **Each of them makes a stock that lasts**: at most 7 words for every new level (`piece_life`). -/
theorem runs_life {s z b : List Bool} (hs : s ∈ [wayK4.start, wayK6.start]) {n : Nat} (hn : n ∈ [0, 1]) (hz : z ∈ pieceRows n) (hb : b ∈ [litP, litR]) :
    ∃ P : Plan, P.ok (s ++ z ++ b) = true ∧ P.endC ≠ [] ∧ ∃ (X : List Bool) (n w v c p q k : Nat), 0 < p ∧ q ≤ 7 * p ∧
      ∀ (r m : Nat) {as : List Nat} {b' : Nat} {l l' : List It} {C e : List Bool} {L B : Tape},
        endP P (q * r + m + n) as b' l = some (C, e, l') → Fars (c + k * r) (app e (encN l' L)) B →
        ∃ t f, 4 ^ (p * r) ≤ 256 * t + 1 ∧ Row (v + p * r) f ∧ Trips t (app (s ++ z ++ b) (encN l L)) (f (app X (rep (m + w) wL B))) := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp (runs_all s hs b hb n hn z hz)
  have ok := runs_ok x hx
  refine ⟨x.2.1, ?_, ?_, ?_⟩
  · rw [← e]; exact (Bool.and_eq_true_iff.mp ok).1
  · exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  · rw [← e]; exact piece_life ok

end H60438

#print axioms H60438.runs_all
#print axioms H60438.runs_life
