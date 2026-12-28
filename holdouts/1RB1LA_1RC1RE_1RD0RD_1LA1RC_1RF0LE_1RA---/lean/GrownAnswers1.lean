import GrownAnswersDefs

/-!
# The checks for GrownAnswers.lean, part 1: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The theorems are in GrownAns.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- What stands behind the levels of bt7, and the cells up to the new counter. -/
def ans3 : List Below × List Bool :=
  ([.str ⟨bs 220 0xbfbfaffaefeffaebaafebfebaefeffaebaaffbfbfebaeafffaaabab, (List.flatten [gs 3, [.ink 1 ia8], gs 7, [.go [1] 0], gs 7, [.go [1, 1, 1] 0, .lev 9 ma1], gs
    12, [.ink 2 ia17], gs 42, [.lev 22 ma77], gs 10, [.lev 6 ma0], gs 17, [.go [1] 0], gs 7, [.go [1, 1, 2] 2, .lev 14 ma28], gs 6, [.ink 1 ia12, .go [] 0]]), [1], bs 62
    0x3faffabbfffaefff, bs 56 0x7c07f01fdf001f, 2, bs 72 0xfebfefffaeaeffbfeb, [.run [.go [] 0] 12 (bs 76 0xfebfefffaffaebfbfeb) 12, .run [.go [] 0] 12 (bs 80
    0xfebfefffaffaffbfbfeb) 12, .run [.go [] 0] 12 (bs 108 0xfebaaaabbfbfaeafeaaffbfbfeb) 9, .run [.go [] 0] 12 (bs 112 0xfebaaaabbfbfaeafffaaffbfbfeb) 12, .run [.go []
    0] 12 (bs 116 0xfebaaaabbfbffeafeffaaffbfbfeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaabbfbffefefeffaaffbfbfeb) 12, .run [.go [] 0, .ink 1 ia17] 12 (bs 66
    0x3faebfaaaeaeabfab) 12, .run [.go [] 0] 12 (bs 70 0x3faebfaaaeaeabffeb) 12, .run [.go [] 0] 12 (bs 74 0x3faebfaaaffaebfbfeb) 12, .run [.go [] 0] 12 (bs 78
    0x3faebfaaaffaffbfbfeb) 12, .run [.go [] 0] 12 (bs 82 0x3faebfbfafeaaffbfbfeb) 12, .run [.go [] 0] 12 (bs 86 0x3faebfbfafffaaffbfbfeb) 12, .run [.go [] 0] 12 (bs 90
    0x3faffbfbffeffaaffbfbfeb) 12, .run [.go [] 0] 12 (bs 94 0x3ffebfabaafeffaaffbfbfeb) 12, .run [.go [] 0] 12 (bs 98 0x3ffebfabafefeffaaffbfbfeb) 12, .run [.go [] 0,
    .ink 1 ia17] 12 (bs 44 0xfffaffffeab) 12, .run [.go [] 0] 12 (bs 48 0xfffaffffefeb) 12, .run [.go [] 0] 12 (bs 52 0xffffeaaafeaeb) 12, .run [.go [] 0] 12 (bs 56
    0xffffeaaafffaeb) 12, .run [.go [] 0] 12 (bs 60 0xffffebfafeffaeb) 12, .run [.go [] 0] 12 (bs 64 0xffffebffefeffaeb) 12, .run [.go [] 0] 12 (bs 92
    0xfebbfaaaebabfbfefeffaeb) 9, .run [.go [] 0] 12 (bs 96 0xfebbfaaaebbfbfbfefeffaeb) 12, .run [.go [] 0, .ink 2 ia12] 12 (bs 52 0xfebbfbfaaffab) 12, .run [.go [] 0] 12
    (bs 56 0xfebbfbfaafffeb) 12, .run [.go [] 0] 12 (bs 76 0xbfaabfebbffffaaeaeb) 10, .run [.go [] 0] 12 (bs 80 0xbfaabfebbffffaaffaeb) 12, .far 0 (bs 73
    0xfbe3ffe000fefe0f80) [4] (bs 104 0xbffeabfffaaeabfebabaaffaeb), .run [.go [] 0, .ink 2 ia8] 12 (bs 80 0xbffeabfffaaeabfebfeb) 12, .run [.go [] 0] 12 (bs 84
    0xbffeabfffbfaebfaabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfffbfaebffeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbffebfaabfabfffbfeabfeb) 12, .run [.go [] 0] 12 (bs
    96 0xbffebfaabfbfaabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 100 0xbffebfaabfbfabfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ia10, .lev 1 ma0] 12 (bs 44 0xbffebffeaab) 12,
    .run [.go [] 0] 12 (bs 48 0xbffebffeafeb) 12, .run [.go [] 0] 12 (bs 52 0xbffffaaaaaaeb) 12, .run [.go [] 0] 12 (bs 56 0xbffffaaaabfaeb) 12, .run [.go [] 0] 12 (bs 60
    0xbffffaafeaabaeb) 12, .run [.go [] 0] 12 (bs 64 0xbffffaafeafebaeb) 12, .run [.go [] 0] 12 (bs 68 0xbffffafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 72
    0xbffffafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 76 0xbffffafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xbffffafefeafebaebaeb) 12, .far 0 (bs 73
    0xfbefbefbffff83e000) [4] (bs 104 0xbffeabfebbfaaeaaaaebaebaeb), .run [.go [] 0] 12 (bs 108 0xbffeabfebbfaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xbffeabfebbfaaefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xbffeabfebbfaaefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 ma0] 12 (bs 58 0x2fffaaffaefefeb) 12, .far
    0 (bs 51 0x3e0ffef8fff80) [2] (bs 66 0x3faeffaaffaefeaeb), .run [.go [] 0] 12 (bs 70 0x3faeffaaffaefffaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faebfaaaffaeaaaffaeffaeb)
    9, .run [.go [] 0] 12 (bs 102 0x3faebfbfaafffebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faffbffffaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 134
    0x3faeaabfaefeaebbfaaefebfaaeaeffaeb) 9, .run [.go [] 0] 12 (bs 138 0x3faefeaabaeaaaffbfaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 142
    0x3faefeaabaeaafebfbfaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 146 0x3faefeaabaeaafffbfbfaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 150
    0x3faefeaabaffafeffbfbfaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 154 0x3faefeaabafffefeffbfbfaaefebfaaeaeffaeb) 12, .run [.go [] 0, .ink 2 ia130] 12 (bs 72
    0xbfaabfebfeafebabab) 10, .run [.go [] 0] 12 (bs 76 0xbfaabfebfeafebabfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebfeafffaabfeb) 12, .run [.go [] 0] 12 (bs 84
    0xbfaabfebfeaffffeabfeb) 12, .run [.go [] 0, .ink 1 ia8] 12 (bs 66 0x2feaafffefeafebab) 12, .run [.go [] 0] 12 (bs 70 0x2feaafffefeafebfeb) 12, .far 0 (bs 63
    0x3e03effffefe0f80) [4] (bs 94 0x2feaaffaeaaaeaeaaafebfeb), .run [.go [] 0] 12 (bs 98 0x2feaaffaeaaaeaebfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 70
    0x2feaaffaeaaafffeab) 12, .run [.go [] 0] 12 (bs 74 0x2feaaffaeaaafffefeb) 12, .run [.go [] 0] 12 (bs 78 0x2feaaffaeaafeaafeaeb) 12, .run [.go [] 0] 12 (bs 82
    0x2feaaffaeaafeaafffaeb) 12, .run [.go [] 0] 12 (bs 86 0x2feaaffaeaafffafeffaeb) 12, .run [.go [] 0] 12 (bs 90 0x2feaaffaeaaffffefeffaeb) 12, .run [.go [] 0, .ink 2
    ia2] 12 (bs 64 0xbffebfabfaafebab) 12, .run [.go [] 0] 12 (bs 68 0xbffebfabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 40 0xbffffaaaab) 12, .run [.go [] 0] 12
    (bs 44 0xbffffaaafeb) 12, .run [.go [] 0] 12 (bs 48 0xbffffbfaaaeb) 12, .run [.go [] 0] 12 (bs 52 0xbffffbfabfaeb) 12, .far 0 (bs 45 0xfbeffffe000) [4] (bs 76
    0xbffeabfebabaaaabaeb), .run [.go [] 0] 12 (bs 80 0xbffeabfebabaaafebaeb) 12, .run [.go [] 0] 12 (bs 84 0xbffeabfebabbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 88
    0xbffeabfebabbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0] 12 (bs 48 0xbffeabfebfeb) 12, .far 0 (bs 41 0xf80f8fff80) [2] (bs 56 0xfebbfebfaabfeb), .run [.go [] 0] 12
    (bs 60 0xfebbfebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaabfebabfbfeabfeb) 9, .run [.go [] 0] 12 (bs 92 0xfebaaaabfebbfbfbfeabfeb) 12, .run [.go [] 0, .ink 1
    ia10] 12 (bs 72 0xbfaabfebaafeababab) 10, .run [.go [] 0] 12 (bs 76 0xbfaabfebaafeababfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaafebfaabfeb) 12, .run [.go [] 0]
    12 (bs 84 0xbfaabfebaafebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfebaafffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeabfebafeabfbfeabfeb) 12, .run [.go []
    0] 12 (bs 96 0xbffeabfebafebfbfbfeabfeb) 12, .far 0 (bs 89 0xf8fff80ffe0f83ef8fff80) [2] (bs 104 0xfebbfeabfffafeabbfbfeabfeb), .run [.go [] 0, .ink 1 ia10] 12 (bs 68
    0xfebbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 72 0xfebbfeabffffefeaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebbfeabffffefffaeb) 12, .run [.go [] 0] 12 (bs 80
    0xfebbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ia3] 12 (bs 48 0xfebbfffaaaab) 12, .run [.go [] 0] 12 (bs 52 0xfebbfffaaafeb) 12, .run [.go [] 0] 12 (bs 56
    0xfebbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 60 0xfebbfffbfabfaeb) 12, .run [.go [] 0, .lev 3 ma0] 12 (bs 56 0xfebaafeabfebab) 9, .run [.go [] 0] 12 (bs 60
    0xfebaafeabfebfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaaaebfaabfeb) 10, .run [.go [] 0] 12 (bs 84 0xbfaabfebaaaebffeabfeb) 12, .run [.go [] 0] 12 (bs 88
    0xbfaabfebabffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebbfaaabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbfaabfebbfaabfbfbfeabfeb) 12, .run [.go [] 0, .ink
    1 ia10] 12 (bs 60 0xbfaabfebbffeaab) 12, .run [.go [] 0] 12 (bs 64 0xbfaabfebbffeafeb) 12, .run [.go [] 0] 12 (bs 68 0xbffeabfebaaaaaaeb) 12, .run [.go [] 0] 12 (bs
    72 0xbffeabfebaaaabfaeb) 12, .run [.go [] 0] 12 (bs 76 0xbffeabfebaafeaabaeb) 12, .run [.go [] 0] 12 (bs 80 0xbffeabfebaafeafebaeb) 12, .run [.go [] 0] 12 (bs 84
    0xbffeabfebafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfebafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeabfebafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs
    96 0xbffeabfebafefeafebaebaeb) 12, .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb), .run [.go [] 0] 12 (bs 108
    0xfebbfeabfffaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xfebbfeabfffaaefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebbfeabfffaaefeafebaebaebaeb) 12, .run
    [.go [] 0, .lev 8 ma0] 12 (bs 58 0x3faeffaafffefeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 66 0x3faeffafeaafffaeb) 12, .run [.go
    [] 0] 12 (bs 70 0x3faeffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 74 0x3faeffaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ia2] 12 (bs 72 0xfebaaaabfffaafebab) 9, .run
    [.go [] 0] 12 (bs 76 0xfebaaaabfffaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 64 0xbfaabfebaafeabab) 10, .run [.go [] 0] 12 (bs 68 0xbfaabfebaafeabfeb) 12, .run
    [.go [] 0, .ink 1 ia8] 12 (bs 50 0x2fffaaffaeaab) 12, .run [.go [] 0] 12 (bs 54 0x2fffaaffaeafeb) 12, .run [.go [] 0] 12 (bs 58 0x2fffaafffeaaaeb) 12, .run [.go [] 0]
    12 (bs 62 0x2fffaafffeabfaeb) 12, .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb), .run [.go [] 0] 12 (bs 98 0x3faeaaaaffaeaaaeaeafebaeb) 12,
    .run [.go [] 0] 12 (bs 102 0x3faeaaaaffaeaaaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 110
    0x3faeaaaaffaffaaaeaeaabaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaffaaaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaefeaaaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeabfafeaaffaaaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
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

theorem ans3_ok : bt7.deep ans3.1 ans3.2 = true := by decide +kernel

/-- What stands behind the levels of bt21, and the cells up to the new counter. -/
def ans11 : List Below × List Bool :=
  ([.str ⟨bs 366 0x2feaeffaebaaffaefeffbfbfefefebfebbfbfaffbfbfebaeabfefeffbfabbfebafffebfaaabaafffaaeaaaeabfab, (List.flatten [gs 3, [.ink 1 ia46], gs 5, [.go [1, 1, 1, 1]
    0, .go [] 0, .go [] 0, .ink 2 ia40], gs 5, [.ink 1 ia2, .go [] 0, .go [] 0, .lev 2 ma0], gs 6, [.go [1, 1, 1, 1, 1] 0], gs 3, [.ink 2 ia0], gs 24, [.lev 13 ma8], gs
    4, [.ink 1 ia2], gs 7, [.go [1, 2, 3] 2, .ink 2 ia59], gs 8, [.lev 5 ma0], gs 6, [.lev 4 ma0], gs 3, [.ink 1 ia8], gs 4, [.ink 1 ia2], gs 3, [.ink 1 ia8], gs 7, [.ink
    1 ia12], gs 5, [.go [] 1, .ink 2 ia2], gs 8, [.go [] 1], gs 6, [.go [] 1, .ink 2 ia133], gs 19, [.go [1] 2, .lev 11 ma1], gs 3, [.go [] 1], gs 6, [.ink 2 ia12], gs
    3]), [1], bs 64 0xfffafefeaebbffeb, bs 58 0x1f7c07f1ffffc1f, 1, bs 66 0x2feabafeabfeffaeb, [.run [.go [] 0] 12 (bs 70 0x2feabafebfafeffaeb) 12, .run [.go [] 0] 12 (bs
    74 0x2feabafebffefeffaeb) 12, .run [.go [] 0] 12 (bs 78 0x2fefffafffbfefeffaeb) 12, .run [.go [] 0] 12 (bs 82 0x2feffffeabfbfefeffaeb) 12, .run [.go [] 0] 12 (bs 86
    0x2feffffebfbfbfefeffaeb) 12, .run [.go [] 0, .ink 2 ia12] 12 (bs 74 0x3faeaaafeaaffaefeab) 8, .run [.go [] 0] 12 (bs 78 0x3faeaaafeaaffaefefeb) 12, .run [.go [] 0]
    12 (bs 82 0x3faeaaafffaaffaefeaeb) 12, .run [.go [] 0] 12 (bs 86 0x3faeaaafffaaffaefffaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faffaafeaeaaaffaeffaeb) 12, .run [.go []
    0] 12 (bs 94 0x3faffaaffffebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 114 0x2feafffafeabfaefebfaaeaeffaeb) 10, .run [.go [] 0] 12 (bs 126
    0x3faffaaaeaaaebfbfefebfaaeaeffaeb) 11, .run [.go [] 0] 12 (bs 130 0x3faffaaaeabffeabafefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 134
    0x3faffaaaeabffeabfefefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 138 0x3faffabfaebfbfeabfefefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 142
    0x3faffabfaffbfbfeabfefefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 146 0x3ffeaaabfaffbfbfeabfefefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 150
    0x3ffeafeabfaffbfbfeabfefefebfaaeaeffaeb) 12, .run [.go [] 0, .ink 2 ia134] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12
    (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
    .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12 (bs 12 0xfeb) 11, .run
    [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩,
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

theorem ans11_ok : bt21.deep ans11.1 ans11.2 = true := by decide +kernel

/-- What stands behind the levels of cb7, and the cells up to the new counter. -/
def ans19 : List Below × List Bool :=
  ([.stock [.run [.go [] 0] 12 (bs 58 0x2feabbfeafebfeb) 42, .run [.go [] 0] 12 (bs 62 0x2fefebaaaafebfeb) 12, .run [.go [] 0] 12 (bs 66 0x2fefebabfaafebfeb) 12, .run [.go
    [] 0, .ink 1 ia5] 12 (bs 38 0x2fefffaaab) 12, .run [.go [] 0] 12 (bs 42 0x2fefffaafeb) 12, .run [.go [] 0] 12 (bs 78 0x3faeaaaaeaeaeffaaaeb) 8, .run [.go [] 0] 12 (bs
    82 0x3faeaaaaeaeaeffabfaeb) 12, .run [.go [] 0] 12 (bs 86 0x3faeaaaaeaffaeaaaabaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaffaeaaafebaeb) 12, .run [.go [] 0] 12
    (bs 94 0x3faeaaaaeaffaebfaaaebaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaffaebfabfaebaeb) 12, .run [.go [] 0] 12 (bs 102 0x3faeaaaaeaffaffaaaabaebaeb) 12, .run
    [.go [] 0] 12 (bs 106 0x3faeaaaaeaffaffaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaaaeaffaffbfaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 114
    0x3faeaaaaeaffaffbfabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaaafeafeaaffaaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x3faeaaafeafeaaffaaafebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 126 0x3faeaaafeafeaaffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 130 0x3faeaaafeafeaaffbfabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134
    0x3faeaaafeafffaaffaaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138 0x3faeaaafeafffaaffaaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142
    0x3faeaaafeafffaaffbfaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146 0x3faeaaafeafffaaffbfabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150
    0x3faeaafeaafeffaaffaaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154 0x3faeaafeaafeffaaffaaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158
    0x3faeaafeaafeffaaffbfaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162 0x3faeaafeaafeffaaffbfabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 166
    0x3faeaafeafefeffaaffaaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 170 0x3faeaafeafefeffaaffaaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 174
    0x3faeaafeafefeffaaffbfaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 178 0x3faeaafeafefeffaaffbfabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 15 ma38] 12
    (bs 44 0xfebabfaaaab) 12, .run [.go [] 0] 12 (bs 48 0xfebabfaaafeb) 12, .run [.go [] 0] 12 (bs 52 0xfebabfbfaaaeb) 12, .run [.go [] 0] 12 (bs 56 0xfebabfbfabfaeb) 12,
    .run [.go [] 0, .lev 3 ma0] 12 (bs 28 0xfffaaab) 12, .run [.go [] 0] 12 (bs 32 0xfffaafeb) 12, .run [.go [] 0] 12 (bs 60 0xfebaaaababaaaeb) 9, .run [.go [] 0] 12 (bs
    64 0xfebaaaabababfaeb) 12, .run [.go [] 0] 12 (bs 68 0xfebaaaabbfaaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xfebaaaabbfaafebaeb) 12, .run [.go [] 0] 12 (bs 76
    0xfebafeaababaaaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebafeaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebafeaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 88
    0xfebafeaabbfaafebaebaeb) 12, .run [.go [] 0, .lev 6 ma5] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50
    0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb)
    12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go []
    0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44
    0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run
    [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12 (bs 12 0xfeb) 11, .run [.go
    [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12],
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

theorem ans19_ok : cb7.deep ans19.1 ans19.2 = true := by decide +kernel

/-- What stands behind the levels of bt18, and the cells up to the new counter. -/
def ans10 : List Below × List Bool :=
  ([.str ⟨bs 52 0xbfaaaaaaebfab, (List.flatten [gs 5, [.ink 1 ia2], gs 10, [.lev 6 ma0], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 ia6, .go [] 0, .go [] 1], gs 7]), [1],
    bs 56 0xfffbfabfaebaeb, bs 50 0x1f7df7df7ffff, 0, bs 50 0x2aaaaebaebaeb, [.run [.go [] 0] 12 (bs 54 0x2aabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feaabaebaebaeb)
    12, .run [.go [] 0] 12 (bs 62 0x2feafebaebaebaeb) 12, .run [.go [] 0, .lev 8 ma0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12
    (bs 36 0xbffeabfeb) 12]⟩,
  .str ⟨bs 368 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeaabbfebaeaeafebaafebfafeababfaeaaffaeaabfeaab, (List.flatten [gs 34, [.lev 18 ma50], gs 4, [.go [1] 0, .ink
    1 ia7], gs 20, [.lev 11 ma1], gs 7, [.ink 1 ia46], gs 6, [.lev 4 ma0], gs 5, [.ink 1 ia125, .go [] 0, .go [1] 0], gs 4, [.ink 1 ia7], gs 4, [.lev 3 ma0], gs 5, [.go
    [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 ia14], gs 4, [.go [1, 1] 0, .ink 1 ia21, .go [] 0, .go [0] 2], gs 22, [.lev 13 ma8, .go [] 0, .go [] 0, .lev 2 ma0], gs 6,
    [.go [1] 2, .go [] 0, .go [] 0, .ink 2 ia42], gs 3, [.ink 1 ia6, .go [] 0, .go [] 0, .go [] 1, .ink 1 ia8], gs 3, [.go [] 1, .go [] 0, .go [1] 2, .ink 1 ia12], gs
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

theorem ans10_ok : bt18.deep ans10.1 ans10.2 = true := by decide +kernel

/-- What stands behind the levels of cf3, and the cells up to the new counter. -/
def ans24 : List Below × List Bool :=
  ([.str ⟨bs 438 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebabaaaeabfafeabffeabfbffeaafebfaafefebffffafeaaaaebfeab, (List.flatten [gs 6, [.ink 2 ia2, .go []
    0, .go [] 0, .ink 1 ia3], gs 4, [.ink 2 ia143], gs 5, [.go [1] 0, .ink 1 ia144], gs 20, [.lev 11 ma1], gs 12, [.ink 2 ia74], gs 5, [.go [1] 0], gs 8, [.lev 8 ma86],
    gs 3, [.ink 1 ia8], gs 7, [.ink 1 ia12, .go [] 0, .go [1, 1, 1] 0], gs 6, [.go [1, 1] 0, .ink 2 ia145], gs 4, [.ink 2 ia3], gs 26, [.lev 14 ma39, .go [] 0, .go [] 0,
    .ink 1 ia8], gs 7, [.go [0, 3] 2, .lev 5 ma13], gs 3]), [1], bs 56 0xfffbfbfbfeafeb, bs 50 0x1f7dfffff07ff, 0, bs 50 0x2feaeaaaabaeb, [.run [.go [] 0] 12 (bs 54
    0x2feaeaaafebaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feaebfaaaebaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaebfabfaebaeb) 12, .run [.go [] 0] 12 (bs 66
    0x2feaffaaaabaebaeb) 12, .run [.go [] 0] 12 (bs 70 0x2feaffaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 74 0x2feaffbfaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 78
    0x2feaffbfabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeaaaffaaaabaebaebaeb) 11, .run [.go [] 0] 12 (bs 94 0x3faeaaaffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    98 0x3faeaaaffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 102 0x3faeaaaffbfabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faebfaaffaaaabaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 110 0x3faebfaaffaaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faebfaaffbfaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 118
    0x3faebfaaffbfabfaebaebaebaebaeb) 12, .run [.go [] 0, .lev 11 ma1] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs
    50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb)
    12, .run [.go [] 0, .ink 2 ia2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go []
    0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ia5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44
    0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run
    [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 ma0, .lev 1 ma0] 12 (bs 12 0xfeb) 11, .run [.go
    [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 329 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd75d5d55755fd7f55fff55fdfff557)

theorem ans24_ok : cf3.deep ans24.1 ans24.2 = true := by decide +kernel

/-- What stands behind the levels of bt28, and the cells up to the new counter. -/
def ans16 : List Below × List Bool :=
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

theorem ans16_ok : bt28.deep ans16.1 ans16.2 = true := by decide +kernel

/-- What stands behind the levels of bt29, and the cells up to the new counter. -/
def ans17 : List Below × List Bool :=
  ([.str ⟨bs 326 0x2abfefeffbfbfaffaaffaebbfbfebaeabfebbfbfeabfebaaffaefeffaaaeffaebabfaeaafffebaaaab, (List.flatten [[.lev 1 ma0], gs 3, [.go [1] 0, .ink 2 ia8], gs 5,
    [.go [1, 1] 0], gs 33, [.go [1, 1, 1, 1] 0, .lev 21 ma84], gs 16, [.lev 9 ma0, .go [] 0, .ink 1 ia5, .go [] 0, .go [1, 1] 0, .lev 3 ma0], gs 3, [.ink 1 ia8], gs 7,
    [.go [1, 1] 0], gs 4, [.ink 2 ia138], gs 19]), [0], bs 150 0x2bffffafefefebfeabfefeafebaebaebaebaeb, bs 138 0x1f7df7df7df7df7dffffc7ffc07c1ffc1f0, 2, bs 154
    0x3faefeabbfbfaffaaffaaaabaebaebaebaebaeb, [.run [.go [] 0] 12 (bs 158 0x3faefeabbfbfaffaaffaaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x3faefeabbfbfaffaaffbfaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 166 0x3faefeabbfbfaffaaffbfabfaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 13 ma73] 12 (bs 34
    0x3faefefeb) 12, .run [.go [] 0] 12 (bs 54 0x2feaaffaefeaeb) 10, .run [.go [] 0] 12 (bs 58 0x2feaaffaefffaeb) 12, .far 0 (bs 51 0x3ef80fefe0f80) [4] (bs 82
    0x2feaaffaeaaaffaeffaeb), .run [.go [] 0] 12 (bs 86 0x2fffaafffebfaaeaeffaeb) 12, .far 0 (bs 79 0x3ef8fefe0f83e00fff80) [5] (bs 118 0x3faeaaaaffaeaaaefebfaaeaeffaeb),
    .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeabfafeaaffaaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 130
    0x3faeabfafffaaffaaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 150 0x2feaaffaeabffeffaaffaaaefebfaaeaeffaeb) 10, .run [.go [] 0] 12 (bs 154
    0x2feaaffaebfaafeffaaffaaaefebfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 158 0x2feaaffaebfafefeffaaffaaaefebfaaeaeffaeb) 12, .run [.go [] 0, .ink 2 ia139] 12 (bs 56
    0xbffeabfffafeab) 12]⟩],
  [])

theorem ans17_ok : bt29.deep ans17.1 ans17.2 = true := by decide +kernel

/-- What stands behind the levels of bt16, and the cells up to the new counter. -/
def ans9 : List Below × List Bool :=
  ([.calm,
  .str ⟨bs 306 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebababfaffbfabbfebfaaab, (List.flatten [gs 9, [.go [1] 0], gs 4, [.lev 8 ma79], gs 11, [.go [1] 0],
    gs 8, [.lev 11 ma8], gs 4, [.ink 1 ia7, .go [] 0, .go [] 0, .ink 1 ia8], gs 25, [.go [1, 1, 1] 0], gs 12, [.lev 20 ma80], gs 3, [.go [1, 1] 0, .go [0] 2], gs 11,
    [.ink 2 ia69], gs 6, [.ink 2 ia0, .go [] 0, .go [1] 2, .lev 2 ma0], gs 3]), [1], bs 62 0x3ffeabfaffbfbfeb, bs 56 0x7df01ffc07dfff, 0, bs 56 0xaafebfefeffaeb, [.run
    [.go [] 0, .ink 2 ia46] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]⟩],
  bs 233 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd75d5d)

theorem ans9_ok : bt16.deep ans9.1 ans9.2 = true := by decide +kernel

end H60438
