import GrownAnswersDefs

/-!
# The checks for GrownAnswers.lean, part 2: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The theorems are in GrownAns.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- What stands behind the levels of bt22, and the cells up to the new counter. -/
def ans12 : List Below × List Bool :=
  ([.str ⟨bs 364 0xbfabbfebaeabfebbfbfefeffbfbfaffaefefebfefeffaebaaffbfbfefffaffaaffaabfaaabaafffaaeaaaeabfab, (List.flatten [gs 3, [.ink 1 ia46], gs 9, [.ink 2 ia40], gs
    4, [.ink 1 ia2], gs 3, [.ink 1 ia5], gs 7, [.go [1, 1] 0, .ink 1 ia12], gs 24, [.lev 13 ma81], gs 6, [.lev 4 ma0], gs 3, [.go [1, 1, 1, 1, 1] 0, .go [] 0, .go [] 0,
    .ink 2 ia6], gs 18, [.lev 10 ma8], gs 3, [.ink 1 ia8, .lev 1 ma13], gs 3, [.ink 1 ia2], gs 6, [.lev 4 ma0, .go [] 0, .go [1] 0], gs 3, [.ink 1 ia2], gs 6, [.ink 2
    ia2], gs 3]), [2, 3, 3], bs 74 0x2ffffffafffbffebfeb, bs 90 0x1f7c07c7f7ffc001fc7ffc0, 7, bs 146 0x2feaafffeabaaaeaeffaaffababfaeaaffaeb, [.run [.go [] 0] 12 (bs 150
    0x2feaafffeabaaaeaeffaaffababfaffaaffaeb) 12, .run [.go [] 0] 12 (bs 154 0x2feaafffeabaaaeaeffaaffbfaabfaffaaffaeb) 12, .run [.go [] 0] 12 (bs 158
    0x2feaafffeabaaaeaeffaaffbffeabfaffaaffaeb) 12, .run [.go [] 0] 12 (bs 162 0x2feaafffefebaaaffaeaafeabbfeabfaffaaffaeb) 12, .run [.go [] 0] 12 (bs 166
    0x2feaafffefebaaaffaffaafeabbfeabfaffaaffaeb) 12, .run [.go [] 0] 12 (bs 170 0x2feaafffefebbfafeaaffaafeabbfeabfaffaaffaeb) 12, .run [.go [] 0] 12 (bs 174
    0x2feaafffefebbfafffaaffaafeabbfeabfaffaaffaeb) 12, .run [.go [] 0] 12 (bs 178 0x2feafffaaaeffbffeffaaffaafeabbfeabfaffaaffaeb) 12, .run [.go [] 0] 12 (bs 190
    0x3faeaafeffaaaeffaafeffaaffaafeabbfeabfaffaaffaeb) 11, .run [.go [] 0] 12 (bs 194 0x3faeaafeffaaaeffafefeffaaffaafeabbfeabfaffaaffaeb) 12, .run [.go [] 0, .ink 2
    ia135] 12 (bs 76 0xfebabfbfbfeafebaaab) 12, .run [.go [] 0] 12 (bs 80 0xfebabfbfbfeafebaafeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfbfabaaaaaebaaaeb) 12, .run [.go []
    0] 12 (bs 88 0xfebbfbfabaaaaaebabfaeb) 12, .run [.go [] 0] 12 (bs 92 0xfebbfbfabaaaaaffaaabaeb) 12, .run [.go [] 0] 12 (bs 96 0xfebbfbfabaaaaaffaafebaeb) 12, .run
    [.go [] 0] 12 (bs 100 0xfebbfbfabaabfaaffaaaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xfebbfbfabaabfaaffabfaebaeb) 12, .run [.go [] 0] 12 (bs 108
    0xfebbfbfabaabfafeaaaabaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xfebbfbfabaabfafeaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebbfbfabaabfafebfaaaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 120 0xfebbfbfabaabfafebfabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xfebbfbfabaabfafffaaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 128
    0xfebbfbfabaabfafffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132 0xfebbfbfabaabfafffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136
    0xfebbfbfabaabfafffbfabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140 0xfebbfbfabfeabffeffaaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144
    0xfebbfbfabfeabffeffaaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148 0xfebbfbfabfeabffeffbfaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152
    0xfebbfbfabfeabffeffbfabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156 0xfebbfbfabfebfaafeffaaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160
    0xfebbfbfabfebfaafeffaaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164 0xfebbfbfabfebfaafeffbfaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168
    0xfebbfbfabfebfaafeffbfabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172 0xfebbfbfabfebfafefeffaaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176
    0xfebbfbfabfebfafefeffaaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180 0xfebbfbfabfebfafefeffbfaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184
    0xfebbfbfabfebfafefeffbfabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 15 ma8] 12 (bs 90 0x3faeaaaaeaeaeaafeaafeab) 9, .run [.go [] 0] 12 (bs 94
    0x3faeaaaaeaeaeaafeaafefeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaeaafeafefeaeb) 12, .run [.go [] 0] 12 (bs 102 0x3faeaaaaeaeaeaafeafefffaeb) 12, .run [.go []
    0, .ink 2 ia6] 12 (bs 68 0xfebaaaabababfeaab) 12, .run [.go [] 0] 12 (bs 72 0xfebaaaabababfeafeb) 12, .run [.go [] 0] 12 (bs 76 0xfebaaaababbfaaaaaeb) 12, .run [.go
    [] 0] 12 (bs 80 0xfebaaaababbfaaabfaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababbfafeaabaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaababbfafeafebaeb) 12, .run [.go
    [] 0] 12 (bs 92 0xfebaaaababbffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xfebaaaababbffeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xfebaaaababbffefeaabaebaeb) 12,
    .run [.go [] 0] 12 (bs 104 0xfebaaaababbffefeafebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebafeaabfebbfeaaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebafeaabfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebafeaabfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebafeaabfebbfefeafebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebfefefeababbfeaaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebfefefeababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebfefefeababbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebfefefeababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xbfabfaabfefefeababbfeaaaaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 160 0xbfabfaabfefefeababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164
    0xbfabfaabfefefeababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168 0xbfabfaabfefefeababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172
    0xbfabffeabfefefeababbfeaaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176 0xbfabffeabfefefeababbfeaabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xbfabffeabfefefeababbfefeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184 0xbfabffeabfefefeababbfefeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196
    0xfebaabfbfeabfefefeababbfeaaaaebaebaebaebaebaebaeb) 11, .run [.go [] 0] 12 (bs 200 0xfebaabfbfeabfefefeababbfeaabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    204 0xfebaabfbfeabfefefeababbfefeaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 208 0xfebaabfbfeabfefefeababbfefeafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 212 0xfebabfbfbfeabfefefeababbfeaaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 216 0xfebabfbfbfeabfefefeababbfeaabfaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 220 0xfebabfbfbfeabfefefeababbfefeaabaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 224
    0xfebabfbfbfeabfefefeababbfefeafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 18 ma82] 12 (bs 28 0xfffaaab) 12, .run [.go [] 0] 12 (bs 32 0xfffaafeb) 12, .run
    [.go [] 0] 12 (bs 60 0xfebaaaababaaaeb) 9, .run [.go [] 0] 12 (bs 64 0xfebaaaabababfaeb) 12, .run [.go [] 0] 12 (bs 68 0xfebaaaabbfaaabaeb) 12, .run [.go [] 0] 12 (bs
    72 0xfebaaaabbfaafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebafeaababaaaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebafeaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 84
    0xfebafeaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebafeaabbfaafebaebaeb) 12, .run [.go [] 0, .lev 6 ma5] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs
    46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
    .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go []
    0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40
    0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go
    [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0,
    .lev 1 ma0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩,
  .str ⟨bs 100 0xfffabfbffebfeababbfeabfab, [.go [] 0], [1], bs 98 0x3ffeafefffaffaaeaeffaafff, bs 92 0x7c07ffc7f7f07c07c7f07ff, 0, bs 92 0xbffebabfaaababbfebfbfeb, [.run
    [.go [] 0] 12 (bs 96 0xbffebabfaaababbfffbfbfeb) 12, .run [.go [] 0, .ink 1 ia2] 12 (bs 76 0xbffebabffefeabfebab) 12, .run [.go [] 0] 12 (bs 80
    0xbffebabffefeabfebfeb) 12, .run [.go [] 0] 12 (bs 84 0xbffebbfaafeaebfaabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbffebbfaafeaebffeabfeb) 12, .run [.go [] 0] 12 (bs 92
    0xbffebbfaaffffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbffebbfafeaaaabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 100 0xbffebbfafeaaabfbfbfeabfeb) 12, .run [.go [] 0,
    .ink 1 ia10] 12 (bs 64 0xbffebbfafeafeaab) 12, .run [.go [] 0] 12 (bs 68 0xbffebbfafeafeafeb) 12, .run [.go [] 0] 12 (bs 72 0xbffebbfafefeaaaaeb) 12, .run [.go [] 0]
    12 (bs 76 0xbffebbfafefeaabfaeb) 12, .run [.go [] 0] 12 (bs 80 0xbffebbfafefefeaabaeb) 12, .run [.go [] 0] 12 (bs 84 0xbffebbfafefefeafebaeb) 12, .run [.go [] 0, .lev
    4 ma0] 12 (bs 50 0x2fffaefffbfab) 12, .run [.go [] 0] 12 (bs 54 0x2fffaefffbffeb) 12, .far 0 (bs 47 0x3e003fffef80) [5] (bs 86 0x3faeaaaaeaeffaeaabbfeb), .run [.go []
    0, .ink 1 ia3] 12 (bs 60 0xfebafeaababbfeb) 12, .run [.go [] 0, .ink 1 ia57] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go []
    0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩,
  .str ⟨bs 254 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaafffebaaaab, (List.flatten [[.lev 1 ma0], gs 3, [.go [1] 0, .ink 2 ia8], gs 35, [.go [1, 1, 1] 0], gs
    16, [.lev 27 ma76], gs 4, [.go [1, 1, 0] 2, .ink 2 ia6, .go [] 0]]), [1], bs 102 0x3ffefeaffaaeaefeabbfebbfff, bs 96 0x7c01fc01fc1f7f7f07c7ffff, 0, bs 96
    0xaabfaaabfebbffffaffaeaeb, [.run [.go [] 0] 12 (bs 100 0xaabfaaabfebbffffaffaffaeb) 12, .run [.go [] 0] 12 (bs 120 0xbfaabfeabfbfaeabfebbffeaaffaeb) 10, .run [.go []
    0] 12 (bs 124 0xbfaabfeabfbfaeabfebbffffaaffaeb) 12, .run [.go [] 0, .ink 2 ia8] 12 (bs 100 0xbfabfaabffebfeabfeabfebab) 12, .run [.go [] 0] 12 (bs 104
    0xbfabfaabffebfeabfeabfebfeb) 12, .run [.go [] 0] 12 (bs 116 0xfebfeaabaaabaabfeabfebfaabfeb) 11, .run [.go [] 0] 12 (bs 120 0xfebfeaabaaabaabfeabfebffeabfeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebfeaabaaabfeabfebfabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 128 0xfebfeaabaaabfeabfebfbfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ia10] 12
    (bs 92 0xfebfeaabaaabfeabfffbfab) 12, .run [.go [] 0] 12 (bs 96 0xfebfeaabaaabfeabfffbffeb) 12, .run [.go [] 0] 12 (bs 100 0xfebfeaabaaabfebffeaabbfeb) 12, .run [.go
    [] 0] 12 (bs 104 0xfebfeaabafebfabfbfeaabbfeb) 12, .run [.go [] 0] 12 (bs 108 0xfebfeaabafebfbfbfbfeaabbfeb) 12, .run [.go [] 0, .ink 1 ia60] 12 (bs 64
    0xfebfeaabafffbfab) 12, .run [.go [] 0] 12 (bs 68 0xfebfeaabafffbffeb) 12, .run [.go [] 0] 12 (bs 72 0xfebfefeabfeaabbfeb) 12, .run [.go [] 0, .ink 1 ia115] 12 (bs 30
    0x3ffebfab) 12, .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeaaaaefffbfeb) 9, .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12, .run
    [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12, .run [.go [] 0, .ink 1 ia2] 12 (bs 50 0x3faefeaabfeab) 12, .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12, .run [.go []
    0] 12 (bs 58 0x3faefeabfafeaeb) 12, .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9, .run [.go [] 0] 12 (bs
    94 0x3faeaaaaeaeaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaababfffafeab) 12, .run
    [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12, .run [.go [] 0] 12 (bs 80 0xfebaaaababffffefeaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12, .run [.go
    [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ia3, .lev 1 ma0] 12 (bs 36 0xfebaaafeb) 12, .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12, .run [.go
    [] 0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3 ma0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  [])

theorem ans12_ok : bt22.deep ans12.1 ans12.2 = true := by decide +kernel

/-- What stands behind the levels of bt24, and the cells up to the new counter. -/
def ans13 : List Below × List Bool :=
  ([.str ⟨bs 376 0xaafebfefeaeaeaeffaebaaffbfbfefeaeffaebaaffbfbfebaeabfefeffbfabbfebafffebfaaabaafffaaeaaaeabfab, (List.flatten [gs 3, [.ink 1 ia46], gs 5, [.go [1, 1, 1,
    1] 0, .go [] 0, .go [] 0, .ink 2 ia40], gs 5, [.ink 1 ia2, .go [] 0, .go [] 0, .lev 2 ma0], gs 6, [.go [1] 0], gs 3, [.ink 2 ia0], gs 5, [.go [1] 0], gs 18, [.lev 13
    ma8], gs 4, [.ink 1 ia2], gs 9, [.ink 2 ia10], gs 5, [.ink 2 ia6], gs 8, [.lev 5 ma13], gs 24, [.lev 13 ma8, .lev 1 ma0], gs 3, [.ink 1 ia3], gs 10, [.lev 6 ma0], gs
    7, [.go [1] 0], gs 3, [.go [1] 0], gs 23]), [0, 3], bs 222 0x2bffebfaafebfeabfeaababbfefeafebaebaebaebaebaebaebaebaeb, bs 218
    0x1f7df7df7df7df7df7df7df7df7dffffc7f7f7ffc7ffc07dfff7fff, 0, bs 218 0x2aaaeabfaffaaffaaaeaeffaaaabaebaebaebaebaebaebaebaebaeb, [.run [.go [] 0] 12 (bs 222
    0x2aaaeabfaffaaffaaaeaeffaaafebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226 0x2aaaeabfaffaaffaaaeaeffbfaaaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go
    [] 0] 12 (bs 230 0x2aaaeabfaffaaffaaaeaeffbfabfaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 21 ma83] 12 (bs 20 0xaafeb) 12, .run [.go [] 0] 12 (bs 32
    0xfebaaaeb) 11, .run [.go [] 0] 12 (bs 36 0xfebabfaeb) 12, .run [.go [] 0] 12 (bs 40 0xfffaaabaeb) 12, .run [.go [] 0] 12 (bs 44 0xfffaafebaeb) 12, .run [.go [] 0] 12
    (bs 72 0xfebaaaababaaaebaeb) 9, .run [.go [] 0] 12 (bs 76 0xfebaaaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebaaaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 84
    0xfebaaaabbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebafeaababaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xfebafeaabababfaebaebaeb) 12, .run [.go [] 0] 12 (bs
    96 0xfebafeaabbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xfebafeaabbfaafebaebaebaeb) 12, .run [.go [] 0, .lev 8 ma5] 12 (bs 42 0x2feaafffeab) 10, .run [.go []
    0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58
    0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48
    0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab)
    11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52
    0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb)
    12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩,
  .str ⟨bs 84 0xfebfbffeababfebaafeab, (List.flatten [gs 7, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 ia42], gs 3, [.ink 1 ia6, .go [] 0, .go [] 0, .go [] 1, .ink 1 ia8], gs
    3, [.go [] 1, .go [] 0, .go [1] 2, .ink 1 ia12], gs 9]), [1], bs 62 0x3ffffbfabfaebaeb, bs 56 0x7df7df7dffffc0, 2, bs 72 0xfebbfeaaaaebaebaeb, [.run [.go [] 0] 12 (bs
    76 0xfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebaaaababbfeaaaaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafeaababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafeaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 ma9] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12
    (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩,
  .str ⟨bs 254 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaafffebaaaab, (List.flatten [[.lev 1 ma0], gs 3, [.go [1] 0, .ink 2 ia8], gs 35, [.go [1, 1, 1] 0], gs
    16, [.lev 27 ma76], gs 4, [.go [1, 1, 0] 2, .ink 2 ia6, .go [] 0]]), [1], bs 102 0x3ffefeaffaaeaefeabbfebbfff, bs 96 0x7c01fc01fc1f7f7f07c7ffff, 0, bs 96
    0xaabfaaabfebbffffaffaeaeb, [.run [.go [] 0] 12 (bs 100 0xaabfaaabfebbffffaffaffaeb) 12, .run [.go [] 0] 12 (bs 120 0xbfaabfeabfbfaeabfebbffeaaffaeb) 10, .run [.go []
    0] 12 (bs 124 0xbfaabfeabfbfaeabfebbffffaaffaeb) 12, .run [.go [] 0, .ink 2 ia8] 12 (bs 100 0xbfabfaabffebfeabfeabfebab) 12, .run [.go [] 0] 12 (bs 104
    0xbfabfaabffebfeabfeabfebfeb) 12, .run [.go [] 0] 12 (bs 116 0xfebfeaabaaabaabfeabfebfaabfeb) 11, .run [.go [] 0] 12 (bs 120 0xfebfeaabaaabaabfeabfebffeabfeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebfeaabaaabfeabfebfabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 128 0xfebfeaabaaabfeabfebfbfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ia10] 12
    (bs 92 0xfebfeaabaaabfeabfffbfab) 12, .run [.go [] 0] 12 (bs 96 0xfebfeaabaaabfeabfffbffeb) 12, .run [.go [] 0] 12 (bs 100 0xfebfeaabaaabfebffeaabbfeb) 12, .run [.go
    [] 0] 12 (bs 104 0xfebfeaabafebfabfbfeaabbfeb) 12, .run [.go [] 0] 12 (bs 108 0xfebfeaabafebfbfbfbfeaabbfeb) 12, .run [.go [] 0, .ink 1 ia60] 12 (bs 64
    0xfebfeaabafffbfab) 12, .run [.go [] 0] 12 (bs 68 0xfebfeaabafffbffeb) 12, .run [.go [] 0] 12 (bs 72 0xfebfefeabfeaabbfeb) 12, .run [.go [] 0, .ink 1 ia115] 12 (bs 30
    0x3ffebfab) 12, .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeaaaaefffbfeb) 9, .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12, .run
    [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12, .run [.go [] 0, .ink 1 ia2] 12 (bs 50 0x3faefeaabfeab) 12, .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12, .run [.go []
    0] 12 (bs 58 0x3faefeabfafeaeb) 12, .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9, .run [.go [] 0] 12 (bs
    94 0x3faeaaaaeaeaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaababfffafeab) 12, .run
    [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12, .run [.go [] 0] 12 (bs 80 0xfebaaaababffffefeaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12, .run [.go
    [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ia3, .lev 1 ma0] 12 (bs 36 0xfebaaafeb) 12, .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12, .run [.go
    [] 0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3 ma0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  [])

theorem ans13_ok : bt24.deep ans13.1 ans13.2 = true := by decide +kernel

/-- What stands behind the levels of bt25, and the cells up to the new counter. -/
def ans14 : List Below × List Bool :=
  ([.str ⟨bs 374 0x2abfaffbfabababbfebaeabfefeffbfabbfebaeabfefeffaebaaffbfbfefffaffaaffaabfaaabaafffaaeaaaeabfab, (List.flatten [gs 3, [.ink 1 ia46], gs 9, [.ink 2 ia40],
    gs 4, [.ink 1 ia2], gs 3, [.ink 1 ia5], gs 7, [.go [1, 1] 0, .ink 1 ia12], gs 24, [.lev 13 ma81], gs 6, [.lev 4 ma0], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2
    ia6], gs 9, [.go [1] 0], gs 12, [.lev 12 ma8], gs 5, [.ink 2 ia6, .go [] 0, .go [1, 1] 0], gs 8, [.ink 1 ia136], gs 7, [.ink 2 ia2], gs 9, [.ink 2 ia60], gs 8, [.ink
    1 ia43], gs 3, [.go [0] 2, .ink 1 ia5], gs 5, [.go [1] 2, .go [] 0, .go [] 1, .ink 2 ia0], gs 3]), [1], bs 36 0xffffefeff, bs 30 0x1f01ffc0, 2, bs 46 0x3faeffbfbfeb,
    [.run [.go [] 0] 12 (bs 74 0x3faeaaaaeaeffbfbfeb) 9, .run [.go [] 0] 12 (bs 78 0x3faebfaaaeaeffbfbfeb) 12, .run [.go [] 0, .ink 1 ia24] 12 (bs 42 0x2feaafffeab) 10,
    .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58
    0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48
    0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab)
    11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52
    0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb)
    12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩,
  .str ⟨bs 84 0xfebfbffeababfebaafeab, (List.flatten [gs 7, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 ia42], gs 3, [.ink 1 ia6, .go [] 0, .go [] 0, .go [] 1, .ink 1 ia8], gs
    3, [.go [] 1, .go [] 0, .go [1] 2, .ink 1 ia12], gs 9]), [1], bs 62 0x3ffffbfabfaebaeb, bs 56 0x7df7df7dffffc0, 2, bs 72 0xfebbfeaaaaebaebaeb, [.run [.go [] 0] 12 (bs
    76 0xfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebaaaababbfeaaaaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafeaababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafeaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 ma9] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12
    (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩,
  .str ⟨bs 254 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaafffebaaaab, (List.flatten [[.lev 1 ma0], gs 3, [.go [1] 0, .ink 2 ia8], gs 35, [.go [1, 1, 1] 0], gs
    16, [.lev 27 ma76], gs 4, [.go [1, 1, 0] 2, .ink 2 ia6, .go [] 0]]), [1], bs 102 0x3ffefeaffaaeaefeabbfebbfff, bs 96 0x7c01fc01fc1f7f7f07c7ffff, 0, bs 96
    0xaabfaaabfebbffffaffaeaeb, [.run [.go [] 0] 12 (bs 100 0xaabfaaabfebbffffaffaffaeb) 12, .run [.go [] 0] 12 (bs 120 0xbfaabfeabfbfaeabfebbffeaaffaeb) 10, .run [.go []
    0] 12 (bs 124 0xbfaabfeabfbfaeabfebbffffaaffaeb) 12, .run [.go [] 0, .ink 2 ia8] 12 (bs 100 0xbfabfaabffebfeabfeabfebab) 12, .run [.go [] 0] 12 (bs 104
    0xbfabfaabffebfeabfeabfebfeb) 12, .run [.go [] 0] 12 (bs 116 0xfebfeaabaaabaabfeabfebfaabfeb) 11, .run [.go [] 0] 12 (bs 120 0xfebfeaabaaabaabfeabfebffeabfeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebfeaabaaabfeabfebfabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 128 0xfebfeaabaaabfeabfebfbfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ia10] 12
    (bs 92 0xfebfeaabaaabfeabfffbfab) 12, .run [.go [] 0] 12 (bs 96 0xfebfeaabaaabfeabfffbffeb) 12, .run [.go [] 0] 12 (bs 100 0xfebfeaabaaabfebffeaabbfeb) 12, .run [.go
    [] 0] 12 (bs 104 0xfebfeaabafebfabfbfeaabbfeb) 12, .run [.go [] 0] 12 (bs 108 0xfebfeaabafebfbfbfbfeaabbfeb) 12, .run [.go [] 0, .ink 1 ia60] 12 (bs 64
    0xfebfeaabafffbfab) 12, .run [.go [] 0] 12 (bs 68 0xfebfeaabafffbffeb) 12, .run [.go [] 0] 12 (bs 72 0xfebfefeabfeaabbfeb) 12, .run [.go [] 0, .ink 1 ia115] 12 (bs 30
    0x3ffebfab) 12, .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeaaaaefffbfeb) 9, .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12, .run
    [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12, .run [.go [] 0, .ink 1 ia2] 12 (bs 50 0x3faefeaabfeab) 12, .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12, .run [.go []
    0] 12 (bs 58 0x3faefeabfafeaeb) 12, .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9, .run [.go [] 0] 12 (bs
    94 0x3faeaaaaeaeaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaababfffafeab) 12, .run
    [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12, .run [.go [] 0] 12 (bs 80 0xfebaaaababffffefeaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12, .run [.go
    [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ia3, .lev 1 ma0] 12 (bs 36 0xfebaaafeb) 12, .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12, .run [.go
    [] 0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3 ma0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  [])

theorem ans14_ok : bt25.deep ans14.1 ans14.2 = true := by decide +kernel

/-- What stands behind the levels of bt6, and the cells up to the new counter. -/
def ans2 : List Below × List Bool :=
  ([.str ⟨bs 138 0x2fefebfebbfbfebaeabffeaaffabaaaaaab, (List.flatten [gs 8, [.lev 5 ma0], gs 18, [.lev 10 ma39, .go [] 0, .go [1] 0, .lev 2 ma0], gs 3, [.go [1, 1, 1, 2]
    2], gs 3, [.ink 2 ia2], gs 6, [.ink 2 ia2, .go [] 0, .go [1] 3, .go [] 0, .go [] 1], gs 8]), [1], bs 130 0x3ffeabfafeabfeabfeaabbfeabfeabfeb, bs 124
    0x7df1fff1fff1fdfff1fff1fff07dfff, 0, bs 124 0xaafeabaaffaaffaaaeffaaffaaffaeb, [.run [.go [] 0, .ink 2 ia128] 12 (bs 28 0xaafefeb) 12, .run [.go [] 0] 12 (bs 32
    0xafefeaeb) 12, .run [.go [] 0] 12 (bs 36 0xafefffaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfafeaeffaeb) 11, .run [.go [] 0] 12 (bs 52 0xbffefeaeffaeb) 12, .far 0 (bs 45
    0xfbe3f83ff80) [2] (bs 60 0xfebbfefeaeffaeb), .run [.go [] 0] 12 (bs 88 0xfebaaaababbfefeaeffaeb) 9, .run [.go [] 0] 12 (bs 92 0xfebafeaababbfefeaeffaeb) 12, .run
    [.go [] 0, .ink 2 ia129] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12
    (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44
    0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run
    [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48
    0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
    .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go []
    0] 12 (bs 36 0xbffeabfeb) 12]⟩,
  .stock [.run [.go [] 0] 12 (bs 36 0xbffeabfeb) 37],
  .str ⟨bs 312 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeaabbfebaefeaaaebafeffaaaeaafeab, (List.flatten [gs 4, [.ink 2 ia6], gs 8, [.go [1] 0, .lev 6 ma75], gs 4,
    [.go [1] 0, .ink 2 ia8], gs 35, [.go [1, 1, 1] 0], gs 16, [.lev 27 ma76], gs 4, [.go [1, 1, 0] 2, .ink 2 ia6, .go [] 0]]), [1], bs 102 0x3ffefeaffaaeaefeabbfebbfff,
    bs 96 0x7c01fc01fc1f7f7f07c7ffff, 0, bs 96 0xaabfaaabfebbffffaffaeaeb, [.run [.go [] 0] 12 (bs 100 0xaabfaaabfebbffffaffaffaeb) 12, .run [.go [] 0] 12 (bs 120
    0xbfaabfeabfbfaeabfebbffeaaffaeb) 10, .run [.go [] 0] 12 (bs 124 0xbfaabfeabfbfaeabfebbffffaaffaeb) 12, .run [.go [] 0, .ink 2 ia8] 12 (bs 100
    0xbfabfaabffebfeabfeabfebab) 12, .run [.go [] 0] 12 (bs 104 0xbfabfaabffebfeabfeabfebfeb) 12, .run [.go [] 0] 12 (bs 116 0xfebfeaabaaabaabfeabfebfaabfeb) 11, .run
    [.go [] 0] 12 (bs 120 0xfebfeaabaaabaabfeabfebffeabfeb) 12, .run [.go [] 0] 12 (bs 124 0xfebfeaabaaabfeabfebfabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 128
    0xfebfeaabaaabfeabfebfbfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ia10] 12 (bs 92 0xfebfeaabaaabfeabfffbfab) 12, .run [.go [] 0] 12 (bs 96 0xfebfeaabaaabfeabfffbffeb)
    12, .run [.go [] 0] 12 (bs 100 0xfebfeaabaaabfebffeaabbfeb) 12, .run [.go [] 0] 12 (bs 104 0xfebfeaabafebfabfbfeaabbfeb) 12, .run [.go [] 0] 12 (bs 108
    0xfebfeaabafebfbfbfbfeaabbfeb) 12, .run [.go [] 0, .ink 1 ia60] 12 (bs 64 0xfebfeaabafffbfab) 12, .run [.go [] 0] 12 (bs 68 0xfebfeaabafffbffeb) 12, .run [.go [] 0]
    12 (bs 72 0xfebfefeabfeaabbfeb) 12, .run [.go [] 0, .ink 1 ia115] 12 (bs 30 0x3ffebfab) 12, .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12, .run [.go [] 0] 12 (bs 62
    0x3faeaaaaefffbfeb) 9, .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12, .run [.go [] 0, .ink 1 ia2] 12 (bs 50
    0x3faefeaabfeab) 12, .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12, .run [.go [] 0] 12 (bs 58 0x3faefeabfafeaeb) 12, .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb)
    12, .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9, .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98
    0x3faeaaaaeaeaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaababfffafeab) 12, .run [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12, .run [.go [] 0]
    12 (bs 80 0xfebaaaababffffefeaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12, .run [.go [] 0,
    .ink 2 ia3, .lev 1 ma0] 12 (bs 36 0xfebaaafeb) 12, .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12, .run [.go [] 0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3
    ma0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 169 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577)

theorem ans2_ok : bt6.deep ans2.1 ans2.2 = true := by decide +kernel

/-- What stands behind the levels of cf2, and the cells up to the new counter. -/
def ans23 : List Below × List Bool :=
  ([.str ⟨bs 368 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeaabbfebaeaeafebaafebfafeababfaeaaffaeaabfeaab, (List.flatten [gs 34, [.lev 18 ma50], gs 4, [.go [1] 0,
    .ink 1 ia7], gs 20, [.lev 11 ma1], gs 7, [.ink 1 ia46], gs 6, [.lev 4 ma0], gs 5, [.ink 1 ia125, .go [] 0, .go [1] 0], gs 4, [.ink 1 ia7], gs 4, [.lev 3 ma0], gs 5,
    [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 ia14], gs 4, [.go [1, 1] 0, .ink 1 ia21, .go [] 0, .go [0] 2], gs 22, [.lev 13 ma8, .go [] 0, .go [] 0, .lev 2 ma0], gs
    6, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 ia42], gs 3, [.ink 1 ia6, .go [] 0, .go [] 0, .go [] 1, .ink 1 ia8], gs 3, [.go [] 1, .go [] 0, .go [1] 2, .ink 1 ia12], gs
    9]), [1], bs 62 0x3ffffbfabfaebaeb, bs 56 0x7df7df7dffffc0, 2, bs 72 0xfebbfeaaaaebaebaeb, [.run [.go [] 0] 12 (bs 76 0xfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12
    (bs 80 0xfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xfebaaaababbfeaaaaebaebaebaeb) 9, .run [.go []
    0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 124
    0xfebaaaababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafeaababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafeaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 ma9] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12
    (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 213 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd)

theorem ans23_ok : cf2.deep ans23.1 ans23.2 = true := by decide +kernel

/-- What stands behind the levels of bt2, and the cells up to the new counter. -/
def ans1 : List Below × List Bool :=
  ([.calm,
  .str ⟨bs 216 0xbfbfeabfefeffaebaaffbfbfebffeaaaffaafffeabfeabfeaefeab, (List.flatten [gs 3, [.go [1] 0], gs 3, [.ink 2 ia2], gs 4, [.ink 1 ia8], gs 4, [.ink 1 ia5, .go []
    0, .go [] 0, .ink 1 ia8], gs 3, [.go [1, 1] 0], gs 12, [.ink 1 ia127], gs 11, [.go [1, 2] 2], gs 12, [.lev 13 ma73], gs 16, [.lev 9 ma1, .go [] 0, .go [1] 3], gs 7,
    [.ink 1 ia36], gs 4, [.ink 1 ia15, .go [] 0, .go [] 0, .ink 1 ia15], gs 7, [.go [] 1, .lev 5 ma13, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .go [] 1], gs 4, [.ink 2
    ia7, .go [] 0, .go [] 0, .go [] 1, .ink 1 ia6, .go [] 0, .go [1] 2, .go [] 0, .go [] 1, .ink 1 ia2], gs 3]), [1], bs 36 0xffffefeff, bs 30 0x1f01ffc0, 2, bs 46
    0x3faeffbfbfeb, [.run [.go [] 0] 12 (bs 74 0x3faeaaaaeaeffbfbfeb) 9, .run [.go [] 0] 12 (bs 78 0x3faebfaaaeaeffbfbfeb) 12, .run [.go [] 0, .ink 1 ia24] 12 (bs 42
    0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run
    [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0]
    12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36
    0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go []
    0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64
    0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb)
    12]⟩],
  [])

theorem ans1_ok : bt2.deep ans1.1 ans1.2 = true := by decide +kernel

/-- What stands behind the levels of bt13, and the cells up to the new counter. -/
def ans7 : List Below × List Bool :=
  ([.calm,
  .str ⟨bs 370 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeffaebababfaeabfaaebfbfeaabaafeafebffeaaafefebaafeabbfebab, (List.flatten [gs 5, [.ink 1 ia21], gs 7, [.ink 2 ia2], gs
    6, [.ink 2 ia2], gs 3, [.ink 1 ia8], gs 9, [.ink 2 ia7], gs 4, [.ink 1 ia8], gs 5, [.go [1] 0, .ink 1 ia132, .go [] 0, .ink 1 ia5], gs 8, [.ink 2 ia12], gs 5, [.ink 1
    ia2], gs 9, [.ink 2 ia7], gs 4, [.ink 2 ia3], gs 20, [.lev 11 ma1], gs 3, [.ink 1 ia6], gs 4, [.ink 1 ia7, .go [] 0, .go [1] 0], gs 8, [.lev 6 ma0, .go [] 0, .go [1]
    0], gs 4, [.ink 2 ia46], gs 16, [.lev 9 ma1], gs 10, [.lev 6 ma0, .go [] 0, .go [] 0, .lev 2 ma0, .go [1, 0] 2, .go [] 0, .go [1] 2, .ink 1 ia2, .go [] 0, .go []
    0]]), [1], bs 38 0x3ffebfaaff, bs 32 0x7c7ffc1f, 1, bs 40 0xbfaaeabfeb, [.run [.go [] 0, .ink 1 ia8] 12 (bs 22 0x2fefeb) 12, .run [.go [] 0] 12 (bs 34 0x3faefeaeb)
    11, .run [.go [] 0] 12 (bs 38 0x3faefffaeb) 12, .run [.go [] 0] 12 (bs 66 0x3faeaaaaffaeffaeb) 9, .run [.go [] 0, .ink 2 ia52] 12 (bs 32 0xbfaabfeb) 10, .run [.go []
    0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 283 0x557f5ff7f7fd75d5577fd75d57fdfdff555dff5d75757f5d57f55d7f7fd55755fd5fd7f)

theorem ans7_ok : bt13.deep ans7.1 ans7.2 = true := by decide +kernel

/-- What stands behind the levels of cf0, and the cells up to the new counter. -/
def ans21 : List Below × List Bool :=
  ([.str ⟨bs 306 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebababfaffbfabbfebfaaab, (List.flatten [gs 9, [.go [1] 0], gs 4, [.lev 8 ma79], gs 11, [.go [1] 0],
    gs 8, [.lev 11 ma8], gs 4, [.ink 1 ia7, .go [] 0, .go [] 0, .ink 1 ia8], gs 25, [.go [1, 1, 1] 0], gs 12, [.lev 20 ma80], gs 3, [.go [1, 1] 0, .go [0] 2], gs 11,
    [.ink 2 ia69], gs 6, [.ink 2 ia0, .go [] 0, .go [1] 2, .lev 2 ma0], gs 3]), [1], bs 62 0x3ffeabfaffbfbfeb, bs 56 0x7df01ffc07dfff, 0, bs 56 0xaafebfefeffaeb, [.run
    [.go [] 0, .ink 2 ia46] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 233 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd75d5d)

theorem ans21_ok : cf0.deep ans21.1 ans21.2 = true := by decide +kernel

end H60438
