import GrownAnswersDefs

/-!
# The checks for GrownAnswers.lean, part 3: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The theorems are in GrownAns.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- What stands behind the levels of bt9, and the cells up to the new counter. -/
def ans4 : List Below × List Bool :=
  ([.str ⟨bs 188 0xaaffaefeffaaffaaffaebbfbfeabfebafeaaffabaaaaaab, (List.flatten [gs 8, [.lev 5 ma0], gs 18, [.lev 10 ma39], gs 7, [.go [1, 1, 1] 0], gs 7, [.go [1] 0], gs
    23, [.go [1, 1, 0] 2, .lev 21 ma78, .go [] 0, .go [] 0, .ink 1 ia8], gs 12, [.lev 7 ma5, .go [] 0, .go [] 1, .go [] 0, .go [] 0]]), [1, 3], bs 54 0x3fabfbffebbfeb, bs
    56 0x7df1fdfdf1fc1f, 1, bs 64 0xbfaaeffaeaeffaeb, [.far 0 (bs 57 0xfbe3fbf803f83e) [2] (bs 72 0xfebbfabaeaeaeffaeb), .run [.go [] 0] 12 (bs 92
    0xbfaabfebaaabfeaeaeffaeb) 10, .run [.go [] 0] 12 (bs 96 0xbfaabfebaabfafeaeaeffaeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaabfebaabffefeaeaeffaeb) 12, .run [.go [] 0]
    12 (bs 104 0xbfaabfebfebfbfefeaeaeffaeb) 12, .run [.go [] 0] 12 (bs 108 0xbfaabfebfffbfbfefeaeaeffaeb) 12, .run [.go [] 0, .ink 2 ia125] 12 (bs 48 0xbffffaaaabab) 12,
    .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12, .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12, .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb), .run
    [.go [] 0, .ink 1 ia8] 12 (bs 62 0x2fffaaffaeaeafeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12, .run [.go [] 0] 12 (bs 70 0x2fffaaffaefeabfaeb) 12, .far 0
    (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb), .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 110
    0x3faeaaaaffaeaaaeaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaeaaaeaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12,
    .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaeaefeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaeaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x3faeabfafeaaffaaaeaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffaaaeaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x3faeabfafeaaffaaaeaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaeaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x3faeabfafffaaffaaaeaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffaaaeaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x3faeabfafffaaffaaaeaefeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaeaeaeaabaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 186
    0x2feaaffaeabffeffaaffaaaeaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffaaaeaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194
    0x2feaaffaeabffeffaaffaaaeaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaeaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    202 0x2feaaffaebfaafeffaaffaaaeaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffaaaeaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 210 0x2feaaffaebfaafeffaaffaaaeaefeabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaeaeaeaabaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaeaeaeafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 222
    0x2feaaffaebfafefeffaaffaaaeaefeaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226 0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go
    [] 0, .lev 17 ma10] 12 (bs 56 0xbffeabfffafeab) 12]⟩,
  .stock [.run [.go [] 0] 12 (bs 56 0xfebaabfbfeafeb) 36, .run [.go [] 0] 12 (bs 60 0xfebfeaabaaaaaeb) 12, .run [.go [] 0] 12 (bs 64 0xfebfeaabaaabfaeb) 12, .run [.go [] 0]
    12 (bs 68 0xfebfeaabafeaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xfebfeaabafeafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebfeaabfeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 80
    0xfebfeaabfeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebfeaabfefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebfeaabfefeafebaebaeb) 12, .run [.go [] 0] 12 (bs 92
    0xfebfefeabfeaaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xfebfefeabfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xfebfefeabfefeaabaebaebaeb) 12, .run [.go [] 0]
    12 (bs 104 0xfebfefeabfefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 ma1] 12 (bs 30 0x3ffebfab) 12, .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12, .run [.go [] 0] 12 (bs
    62 0x3faeaaaaefffbfeb) 9, .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12, .run [.go [] 0, .ink 1 ia2] 12 (bs 50
    0x3faefeaabfeab) 12, .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12, .run [.go [] 0] 12 (bs 58 0x3faefeabfafeaeb) 12, .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb)
    12, .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9, .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98
    0x3faeaaaaeaeaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaababfffafeab) 12, .run [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12, .run [.go [] 0]
    12 (bs 80 0xfebaaaababffffefeaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12, .run [.go [] 0,
    .ink 2 ia3, .lev 1 ma0] 12 (bs 36 0xfebaaafeb) 12, .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12, .run [.go [] 0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3
    ma0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12],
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

theorem ans4_ok : bt9.deep ans4.1 ans4.2 = true := by decide +kernel

/-- What stands behind the levels of cb8, and the cells up to the new counter. -/
def ans20 : List Below × List Bool :=
  ([.str ⟨bs 54 0x3ffeaaaeafebab, (gs 5), [1], bs 68 0xffffffbfbfeabfaff, bs 62 0x1f01f7ffc07ff000, 4, bs 94 0x2fffaaffaeaefeffaafebfeb, [.run [.go [] 0, .ink 1 ia30] 12
    (bs 48 0xbffeabfebfeb) 12, .far 0 (bs 41 0xf80f8fff80) [2] (bs 56 0xfebbfebfaabfeb), .run [.go [] 0] 12 (bs 60 0xfebbfebffeabfeb) 12, .run [.go [] 0] 12 (bs 88
    0xfebaaaabfebabfbfeabfeb) 9, .run [.go [] 0] 12 (bs 92 0xfebaaaabfebbfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ia10] 12 (bs 72 0xbfaabfebaafeababab) 10, .run [.go [] 0]
    12 (bs 76 0xbfaabfebaafeababfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaafebfaabfeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebaafebffeabfeb) 12, .run [.go [] 0] 12
    (bs 88 0xbffeabfebaafffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeabfebafeabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbffeabfebafebfbfbfeabfeb) 12, .far 0 (bs 89
    0xf8fff80ffe0f83ef8fff80) [2] (bs 104 0xfebbfeabfffafeabbfbfeabfeb), .run [.go [] 0, .ink 1 ia10] 12 (bs 68 0xfebbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 72
    0xfebbfeabffffefeaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebbfeabffffefffaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ia3] 12
    (bs 48 0xfebbfffaaaab) 12, .run [.go [] 0] 12 (bs 52 0xfebbfffaaafeb) 12, .run [.go [] 0] 12 (bs 56 0xfebbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 60 0xfebbfffbfabfaeb)
    12, .run [.go [] 0, .lev 3 ma0] 12 (bs 56 0xfebaafeabfebab) 9, .run [.go [] 0] 12 (bs 60 0xfebaafeabfebfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaaaebfaabfeb) 10,
    .run [.go [] 0] 12 (bs 84 0xbfaabfebaaaebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfebabffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebbfaaabfbfeabfeb)
    12, .run [.go [] 0] 12 (bs 96 0xbfaabfebbfaabfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ia10] 12 (bs 60 0xbfaabfebbffeaab) 12, .run [.go [] 0] 12 (bs 64
    0xbfaabfebbffeafeb) 12, .run [.go [] 0] 12 (bs 68 0xbffeabfebaaaaaaeb) 12, .run [.go [] 0] 12 (bs 72 0xbffeabfebaaaabfaeb) 12, .run [.go [] 0] 12 (bs 76
    0xbffeabfebaafeaabaeb) 12, .run [.go [] 0] 12 (bs 80 0xbffeabfebaafeafebaeb) 12, .run [.go [] 0] 12 (bs 84 0xbffeabfebafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 88
    0xbffeabfebafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeabfebafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xbffeabfebafefeafebaebaeb) 12, .far 0 (bs 89
    0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb), .run [.go [] 0] 12 (bs 108 0xfebbfeabfffaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebbfeabfffaaefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebbfeabfffaaefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 ma0] 12 (bs 58 0x3faeffaafffefeb) 12, .run
    [.go [] 0] 12 (bs 62 0x3faeffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 66 0x3faeffafeaafffaeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeffafffafeffaeb) 12, .run [.go [] 0] 12
    (bs 74 0x3faeffaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaabfffaafebab) 9, .run [.go [] 0] 12 (bs 76 0xfebaaaabfffaafebfeb) 12, .run [.go [] 0,
    .ink 1 ia5] 12 (bs 64 0xbfaabfebaafeabab) 10, .run [.go [] 0] 12 (bs 68 0xbfaabfebaafeabfeb) 12, .run [.go [] 0, .ink 1 ia8] 12 (bs 50 0x2fffaaffaeaab) 12, .run [.go
    [] 0] 12 (bs 54 0x2fffaaffaeafeb) 12, .run [.go [] 0] 12 (bs 58 0x2fffaafffeaaaeb) 12, .run [.go [] 0] 12 (bs 62 0x2fffaafffeabfaeb) 12, .far 0 (bs 55
    0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb), .run [.go [] 0] 12 (bs 98 0x3faeaaaaffaeaaaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 102
    0x3faeaaaaffaeaaaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaffaaaeaeaabaebaeb) 12, .run
    [.go [] 0] 12 (bs 114 0x3faeaaaaffaffaaaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaefeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 122
    0x3faeaaaaffaffaaaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeabfafeaaffaaaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x3faeabfafeaaffaaaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x3faeabfafeaaffaaaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x3faeabfafffaaffaaaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x3faeabfafffaaffaaaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x3faeabfafffaaffaaaefeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 174 0x2feaaffaeabffeffaaffaaaeaeaabaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 178
    0x2feaaffaeabffeffaaffaaaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 186
    0x2feaaffaeabffeffaaffaaaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190 0x2feaaffaebfaafeffaaffaaaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194
    0x2feaaffaebfaafeffaaffaaaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    202 0x2feaaffaebfaafeffaaffaaaefeabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 206 0x2feaaffaebfafefeffaaffaaaeaeaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 210 0x2feaaffaebfafefeffaaffaaaeaeafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaefeaaaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 17 ma25] 12 (bs 56 0xbffeabfffafeab) 12]⟩,
  .str ⟨bs 306 0x2abfefeffbfbfeabfebbfbfeabfefeffaebbfabbfebaeffaafffaafebfaaeffaeaefebfbfbfab, (List.flatten [[.go [] 0, .go [1] 0], gs 7, [.go [1] 0], gs 3, [.ink 1
    ia142], gs 3, [.ink 1 ia59], gs 9, [.ink 2 ia7], gs 3, [.go [1, 1, 1] 0], gs 60, [.lev 33 ma85], gs 6, [.lev 4 ma0], gs 4, [.ink 1 ia2], gs 4, [.ink 1 ia8], gs 8,
    [.ink 2 ia7], gs 3, [.go [1] 2, .ink 2 ia3], gs 8]), [1], bs 62 0x3ffffbfabfaebaeb, bs 56 0x7df7df7dffffc0, 2, bs 72 0xfebbfeaaaaebaebaeb, [.run [.go [] 0] 12 (bs 76
    0xfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebaaaababbfeaaaaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafeaababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafeaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 ma9] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12
    (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 175 0x557fdfdff7f7fd57fd77f7fd57fdfdff5d77f577fd75)

theorem ans20_ok : cb8.deep ans20.1 ans20.2 = true := by decide +kernel

/-- What stands behind the levels of bt30, and the cells up to the new counter. -/
def ans18 : List Below × List Bool :=
  ([.str ⟨bs 226 0x2abfeabfebbfabbfefefebfebbfbfebfafeaefeabfafeaeaabbfeffab, (List.flatten [gs 8, [.ink 2 ia25], gs 5, [.go [1, 1, 1] 0, .ink 1 ia14], gs 20, [.lev 11
    ma1], gs 10, [.ink 1 ia25], gs 4, [.ink 2 ia6], gs 3, [.go [1, 1, 0, 3] 2]]), [1], bs 136 0xfffabfbffebfeababbfffaeffbffebbfeb, bs 130
    0x1f7c7f00007ffdf007f7f07c07c7f07ff, 0, bs 130 0x2fffaeafebfaaffafffebfabaeaeffaeb, [.run [.go [] 0] 12 (bs 134 0x2fffaeafebfaaffafffffaaabfeaeffaeb) 12, .run [.go []
    0] 12 (bs 138 0x2fffaeafebfaaffafffffaabfafeaeffaeb) 12, .run [.go [] 0] 12 (bs 142 0x2fffaeafebfaaffafffffaabffefeaeffaeb) 12, .run [.go [] 0] 12 (bs 146
    0x2fffaeafebfaaffaffffffebfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 150 0x2fffaeafebfaaffaffffffffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 154
    0x2ffffffaaaeabfeaaaaebaeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 158 0x2ffffffaaaeabfeaabffebfeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 162
    0x2ffffffaaaeabfeaabffffafeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 166 0x2ffffffaaaeabfeaabfffffefeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 170
    0x2ffffffabffebfaaefeaebbfefeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 174 0x2ffffffabffebfbfaeaaaffbfefeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 178
    0x2ffffffabffebfbfaeaafebfbfefeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 182 0x2ffffffabffebfbfaeaafffbfbfefeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 186
    0x2ffffffabffebfbfaffafeffbfbfefeffbfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 190 0x2ffffffabffebfbfafffefeffbfbfefeffbfbfefeaeffaeb) 12, .run [.go [] 0, .ink 2
    ia140] 12 (bs 92 0xfebaaabfaabfbfeaeaeffab) 11, .run [.go [] 0] 12 (bs 96 0xfebaaabfaabfbfeaeaefffeb) 12, .run [.go [] 0] 12 (bs 100 0xfebaaabffeaabfeaaaffaeaeb) 12,
    .run [.go [] 0] 12 (bs 104 0xfebaaabffeaabfeaaaffaffaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebaaabffeaabfebfafeaaffaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebaaabffeaabfebfafffaaffaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebaaabffefebfaabffeffaaffaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaabffefebfabfaafeffaaffaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebaaabffefebfabfafefeffaaffaeb) 12, .run [.go [] 0, .ink 2 ia10] 12 (bs 82 0x3faeaaafffbffeaaafeab) 12, .run [.go [] 0] 12 (bs 86
    0x3faeaaafffbffeaaafefeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeaaafffbffeaafefeaeb) 12, .run [.go [] 0] 12 (bs 94 0x3faeaaafffbffeaafefffaeb) 12, .run [.go [] 0] 12
    (bs 98 0x3faeaaafffbffefefeaeffaeb) 12, .run [.go [] 0, .ink 2 ia6] 12 (bs 64 0xfebafebfbfeabfab) 12, .run [.go [] 0] 12 (bs 68 0xfebafebfbfeabffeb) 12, .run [.go []
    0] 12 (bs 72 0xfebafffbfbfebfbfeb) 12, .run [.go [] 0] 12 (bs 76 0xfebafffbfbfffbfbfeb) 12, .far 2 (bs 85 0xf80ffe0fe0fff80fe0f80) [4] (bs 116
    0xbfaabfebaafebbfebffebabbfbfeb), .run [.go [] 0, .ink 1 ia2] 12 (bs 96 0xbfaabfebaafebbfebffebfeb) 12, .run [.go [] 0] 12 (bs 100 0xbffeabfffafeaeaaaabaabfeb) 12,
    .run [.go [] 0] 12 (bs 104 0xbffeabfffafeaeaaaabfeabfeb) 12, .run [.go [] 0] 12 (bs 108 0xbffeabfffafeaeaafeabfeabfeb) 12, .run [.go [] 0, .ink 1 ia14] 12 (bs 74
    0x2fffaafffebfabfeaab) 12, .run [.go [] 0] 12 (bs 78 0x2fffaafffebfabfeafeb) 12, .run [.go [] 0] 12 (bs 82 0x2fffaafffebfbfaaaaaeb) 12, .run [.go [] 0] 12 (bs 86
    0x2fffaafffebfbfaaabfaeb) 12, .run [.go [] 0] 12 (bs 90 0x2fffaafffebfbfafeaabaeb) 12, .run [.go [] 0] 12 (bs 94 0x2fffaafffebfbfafeafebaeb) 12, .run [.go [] 0] 12
    (bs 98 0x2fffaafffebfbffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 102 0x2fffaafffebfbffeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 106 0x2fffaafffebfbffefeaabaebaeb) 12,
    .run [.go [] 0] 12 (bs 110 0x2fffaafffebfbffefeafebaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x2fffafeaaabfabbfeaaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 118
    0x2fffafeaaabfabbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x2fffafeaaabfabbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x2fffafeaaabfabbfefeafebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 130 0x2fffafeaabfbfabbfeaaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x2fffafeaabfbfabbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    138 0x2fffafeaabfbfabbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x2fffafeaabfbfabbfefeafebaebaebaebaeb) 12, .run [.go [] 0, .lev 10 ma40] 12 (bs 46
    0x2fffafefeaab) 12, .run [.go [] 0] 12 (bs 50 0x2fffafefeafeb) 12, .far 0 (bs 43 0x3effffe0f80) [4] (bs 74 0x2feaaffaeaaaeaaaaeb), .run [.go [] 0] 12 (bs 78
    0x2feaaffaeaaaeaabfaeb) 12, .run [.go [] 0] 12 (bs 82 0x2feaaffaeaaaefeaabaeb) 12, .run [.go [] 0] 12 (bs 86 0x2feaaffaeaaaefeafebaeb) 12, .run [.go [] 0, .lev 4 ma0]
    12 (bs 52 0xbfaabfebaafeb) 12, .run [.go [] 0] 12 (bs 56 0xbffeabfebaaaeb) 12, .run [.go [] 0] 12 (bs 60 0xbffeabfebabfaeb) 12, .run [.go [] 0] 12 (bs 64
    0xbffeabfffaaabaeb) 12, .run [.go [] 0] 12 (bs 68 0xbffeabfffaafebaeb) 12, .far 0 (bs 61 0xfbefbffe00fff80) [5] (bs 100 0xfebaaaabfebaaababaaaebaeb), .run [.go [] 0]
    12 (bs 104 0xfebaaaabfebaaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebaaaabfebaaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xfebaaaabfebaaabbfaafebaebaeb)
    12, .run [.go [] 0] 12 (bs 116 0xfebaaaabfebfeaababaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaabfebfeaabababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 124
    0xfebaaaabfebfeaabbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebaaaabfebfeaabbfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebaafebfaabfeaababaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebaafebfaabfeaabababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebaafebfaabfeaabbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xfebaafebfaabfeaabbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfebaafebffeabfeaababaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebaafebffeabfeaabababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xfebaafebffeabfeaabbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebaafebffeabfeaabbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xbfaabfebaafffbfeabfeaababaaaebaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 184 0xbfaabfebaafffbfeabfeaabababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xbfaabfebaafffbfeabfeaabbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xbfaabfebaafffbfeabfeaabbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196
    0xbfaabfebafeabfbfeabfeaababaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 200 0xbfaabfebafeabfbfeabfeaabababfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    204 0xbfaabfebafeabfbfeabfeaabbfaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 208 0xbfaabfebafeabfbfeabfeaabbfaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 212 0xbfaabfebafebfbfbfeabfeaababaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 216 0xbfaabfebafebfbfbfeabfeaabababfaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 220 0xbfaabfebafebfbfbfeabfeaabbfaaabaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 224
    0xbfaabfebafebfbfbfeabfeaabbfaafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 18 ma25] 12 (bs 56 0xbffeabfffafeab) 12]⟩],
  [])

theorem ans18_ok : bt30.deep ans18.1 ans18.2 = true := by decide +kernel

/-- What stands behind the levels of bt10, and the cells up to the new counter. -/
def ans5 : List Below × List Bool :=
  ([.str ⟨bs 270 0x2abfebbfbfeabfeabfebaefeffaaffaeabfebaefeffaebaaffbfbfebaeafffaaabab, (List.flatten [gs 3, [.ink 1 ia8], gs 7, [.go [1] 0], gs 7, [.go [1, 1, 1] 0, .lev
    9 ma1], gs 12, [.ink 2 ia17], gs 42, [.lev 22 ma77, .go [] 0, .go [1] 0], gs 8, [.lev 6 ma0], gs 29, [.go [1] 0, .lev 16 ma11], gs 11, [.go [1, 1, 1, 0] 2, .ink 1
    ia131], gs 4, [.ink 2 ia6], gs 10]), [1], bs 94 0x3ffebfaaaefeabfaebaebaeb, bs 88 0x7df7df7df7dfff7f7ffc1f, 1, bs 96 0xbfaaeaababaaaebaebaebaeb, [.run [.go [] 0] 12
    (bs 100 0xbfaaeaabababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbfaaeaabbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xbfaaeaabbfaafebaebaebaebaeb) 12,
    .run [.go [] 0, .lev 10 ma5] 12 (bs 22 0x2fefeb) 12, .run [.go [] 0] 12 (bs 34 0x3faefeaeb) 11, .run [.go [] 0] 12 (bs 38 0x3faefffaeb) 12, .run [.go [] 0] 12 (bs 66
    0x3faeaaaaffaeffaeb) 9, .run [.go [] 0, .ink 2 ia52] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩,
  .stock [.run [.go [] 0] 12 (bs 56 0xfebaabfbfeafeb) 36, .run [.go [] 0] 12 (bs 60 0xfebfeaabaaaaaeb) 12, .run [.go [] 0] 12 (bs 64 0xfebfeaabaaabfaeb) 12, .run [.go [] 0]
    12 (bs 68 0xfebfeaabafeaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xfebfeaabafeafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebfeaabfeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 80
    0xfebfeaabfeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebfeaabfefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebfeaabfefeafebaebaeb) 12, .run [.go [] 0] 12 (bs 92
    0xfebfefeabfeaaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xfebfefeabfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xfebfefeabfefeaabaebaebaeb) 12, .run [.go [] 0]
    12 (bs 104 0xfebfefeabfefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 ma1] 12 (bs 30 0x3ffebfab) 12, .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12, .run [.go [] 0] 12 (bs
    62 0x3faeaaaaefffbfeb) 9, .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12, .run [.go [] 0, .ink 1 ia2] 12 (bs 50
    0x3faefeaabfeab) 12, .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12, .run [.go [] 0] 12 (bs 58 0x3faefeabfafeaeb) 12, .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb)
    12, .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9, .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98
    0x3faeaaaaeaeaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaababfffafeab) 12, .run [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12, .run [.go [] 0]
    12 (bs 80 0xfebaaaababffffefeaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12, .run [.go [] 0,
    .ink 2 ia3, .lev 1 ma0] 12 (bs 36 0xfebaaafeb) 12, .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12, .run [.go [] 0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3
    ma0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12],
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

theorem ans5_ok : bt10.deep ans5.1 ans5.2 = true := by decide +kernel

/-- What stands behind the levels of cf1, and the cells up to the new counter. -/
def ans22 : List Below × List Bool :=
  ([.str ⟨bs 292 0xbfbfefeffaebaaffaaffaebbfbfebaeabfefeffaaffbfbfebaefeaeffaebabbfafeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ia6], gs 3, [.go [1] 0], gs 3, [.ink 2
    ia2], gs 3, [.go [1] 0, .ink 1 ia8], gs 6, [.ink 1 ia30], gs 3, [.ink 1 ia8], gs 4, [.ink 1 ia2], gs 4, [.ink 1 ia8], gs 3, [.ink 1 ia8], gs 6, [.lev 4 ma0], gs 8,
    [.lev 5 ma0], gs 5, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 ia12], gs 5, [.ink 2 ia6], gs 6, [.lev 4 ma0], gs 4, [.ink 1 ia8], gs 20, [.lev 11 ma1], gs 3,
    [.ink 1 ia6, .go [] 0, .go [1, 2] 2], gs 4, [.ink 1 ia60, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1 ia107, .go [] 0, .go [] 0, .go [] 2], gs 6, [.go [] 1, .ink 1
    ia0], gs 4, [.ink 2 ia3, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7]), [1], bs 90 0x3ffffaaffbfabfaebaebaeb, bs 84 0x7df7df7df7dffffc7ffc0, 2, bs 100
    0xfebbfeabfeaaaaebaebaebaeb, [.run [.go [] 0] 12 (bs 104 0xfebbfeabfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebbfeabfefeaabaebaebaebaeb) 12, .run [.go []
    0] 12 (bs 112 0xfebbfeabfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140 0xfebaaaababbfeabfeaaaaebaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 144
    0xfebaaaababbfeabfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148 0xfebaaaababbfeabfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152
    0xfebaaaababbfeabfefeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156 0xfebafeaababbfeabfeaaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160
    0xfebafeaababbfeabfeaabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164 0xfebafeaababbfeabfefeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168
    0xfebafeaababbfeabfefeafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 ma43] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go
    [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 249 0x17f7fdfdff5d755ff55ff5d77f7fd75d57fdfdff55ff7f7fd75dfd5dff5d757)

theorem ans22_ok : cf1.deep ans22.1 ans22.2 = true := by decide +kernel

/-- What stands behind the levels of bt27, and the cells up to the new counter. -/
def ans15 : List Below × List Bool :=
  ([.calm,
  .str ⟨bs 252 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeafffabfbfeafeaab, (List.flatten [gs 6, [.lev 4 ma0], gs 5, [.ink 1 ia2], gs 10, [.lev 6 ma0], gs 3, [.go [1]
    0, .go [] 0, .go [] 0, .ink 2 ia6], gs 9, [.go [1] 0, .lev 6 ma0], gs 3, [.ink 1 ia8], gs 20, [.lev 11 ma1, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1]
    0, .ink 1 ia2], gs 13, [.go [0] 2, .lev 8 ma5], gs 15, [.go [] 1, .lev 9 ma1], gs 4, [.go [] 2], gs 5, [.ink 1 ia137], gs 5, [.go [] 1, .ink 1 ia10], gs 7, [.ink 1
    ia10, .go [] 0, .go [1] 2], gs 8, [.lev 6 ma0, .go [] 0]]), [1], bs 52 0xfffbfbfbfffbf, bs 46 0x1f07ffff07ff, 0, bs 46 0x2feaeaafeaeb, [.run [.go [] 0] 12 (bs 50
    0x2feaeaafffaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feaffafeffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 40
    0xfebfeaabab) 11, .run [.go [] 0] 12 (bs 44 0xfebfeaabfeb) 12, .run [.go [] 0] 12 (bs 48 0xfebfefeabfeb) 12, .run [.go [] 0, .ink 1 ia8] 12 (bs 30 0x3ffebfab) 12,
    .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeaaaaefffbfeb) 9, .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12, .run [.go [] 0] 12 (bs
    70 0x3faeaabfaebfbfbfeb) 12, .run [.go [] 0, .ink 1 ia2] 12 (bs 50 0x3faefeaabfeab) 12, .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12, .run [.go [] 0] 12 (bs 58
    0x3faefeabfafeaeb) 12, .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9, .run [.go [] 0] 12 (bs 94
    0x3faeaaaaeaeaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaababfffafeab) 12, .run [.go
    [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12, .run [.go [] 0] 12 (bs 80 0xfebaaaababffffefeaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12, .run [.go []
    0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ia3, .lev 1 ma0] 12 (bs 36 0xfebaaafeb) 12, .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12, .run [.go []
    0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3 ma0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  [])

theorem ans15_ok : bt27.deep ans15.1 ans15.2 = true := by decide +kernel

/-- What stands behind the levels of bt1, and the cells up to the new counter. -/
def ans0 : List Below × List Bool :=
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

theorem ans0_ok : bt1.deep ans0.1 ans0.2 = true := by decide +kernel

/-- What stands behind the levels of bt12, and the cells up to the new counter. -/
def ans6 : List Below × List Bool :=
  ([.calm,
  .str ⟨bs 370 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeffaebababfaeabfaaebfbfeaabaafeafebffeaaafefebaafeabbfebab, (List.flatten [gs 5, [.ink 1 ia21], gs 7, [.ink 2 ia2], gs
    6, [.ink 2 ia2], gs 3, [.ink 1 ia8], gs 9, [.ink 2 ia7], gs 4, [.ink 1 ia8], gs 5, [.go [1] 0, .ink 1 ia132, .go [] 0, .ink 1 ia5], gs 8, [.ink 2 ia12], gs 5, [.ink 1
    ia2], gs 9, [.ink 2 ia7], gs 4, [.ink 2 ia3], gs 20, [.lev 11 ma1], gs 3, [.ink 1 ia6], gs 4, [.ink 1 ia7, .go [] 0, .go [1] 0], gs 8, [.lev 6 ma0, .go [] 0, .go [1]
    0], gs 4, [.ink 2 ia46], gs 16, [.lev 9 ma1], gs 10, [.lev 6 ma0, .go [] 0, .go [] 0, .lev 2 ma0, .go [1, 0] 2, .go [] 0, .go [1] 2, .ink 1 ia2, .go [] 0, .go []
    0]]), [1], bs 38 0x3ffebfaaff, bs 32 0x7c7ffc1f, 1, bs 40 0xbfaaeabfeb, [.run [.go [] 0, .ink 1 ia8] 12 (bs 22 0x2fefeb) 12, .run [.go [] 0] 12 (bs 34 0x3faefeaeb)
    11, .run [.go [] 0] 12 (bs 38 0x3faefffaeb) 12, .run [.go [] 0] 12 (bs 66 0x3faeaaaaffaeffaeb) 9, .run [.go [] 0, .ink 2 ia52] 12 (bs 32 0xbfaabfeb) 10, .run [.go []
    0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 283 0x557f5ff7f7fd75d5577fd75d57fdfdff555dff5d75757f5d57f55d7f7fd55755fd5fd7f)

theorem ans6_ok : bt12.deep ans6.1 ans6.2 = true := by decide +kernel

/-- What stands behind the levels of bt15, and the cells up to the new counter. -/
def ans8 : List Below × List Bool :=
  ([.calm,
  .str ⟨bs 306 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebababfaffbfabbfebfaaab, (List.flatten [gs 9, [.go [1] 0], gs 4, [.lev 8 ma79], gs 11, [.go [1] 0],
    gs 8, [.lev 11 ma8], gs 4, [.ink 1 ia7, .go [] 0, .go [] 0, .ink 1 ia8], gs 25, [.go [1, 1, 1] 0], gs 12, [.lev 20 ma80], gs 3, [.go [1, 1] 0, .go [0] 2], gs 11,
    [.ink 2 ia69], gs 6, [.ink 2 ia0, .go [] 0, .go [1] 2, .lev 2 ma0], gs 3]), [1], bs 62 0x3ffeabfaffbfbfeb, bs 56 0x7df01ffc07dfff, 0, bs 56 0xaafebfefeffaeb, [.run
    [.go [] 0, .ink 2 ia46] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 233 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd75d5d)

theorem ans8_ok : bt15.deep ans8.1 ans8.2 = true := by decide +kernel

end H60438
