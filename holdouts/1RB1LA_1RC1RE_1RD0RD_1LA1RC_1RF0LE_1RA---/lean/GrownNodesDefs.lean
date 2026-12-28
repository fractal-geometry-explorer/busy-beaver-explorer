import GrownLevels

/-!
# The levels, the data: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every level.  The theorems are in GrownLevels.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Strings and programs -/

def my0 : Mark := ⟨bs 58 0x2fefebfeabfeaaa, bs 62 0x2fefebfeabfeaabf, bs 60 0xbfbfaffaaffbfaa, bs 64 0xbfbfaffaaffbfabf⟩

def my1 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def my2 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩

def my3 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def my4 : Mark := ⟨bs 124 0xaafebfeabfefeaeaefeababbfeaabaa, bs 128 0xaafebfeabfefeaeaefeababbfeaababf, bs 126 0x2abfaffaaffbfababbfaaeaeffaafeaa, bs 130
    0x2abfaffaaffbfababbfaaeaeffaafeabf⟩

def my5 : Mark := ⟨bs 46 0x2abfeaababaa, bs 50 0x2abfeaabababf, bs 48 0xaaffaaaefeaa, bs 52 0xaaffaaaefeabf⟩

def my6 : Mark := ⟨bs 46 0x2abfeabfeaaa, bs 50 0x2abfeabfeaabf, bs 48 0xaaffaaffbfaa, bs 52 0xaaffaaffbfabf⟩

def my7 : Mark := ⟨bs 74 0x2abfaffaaffbfbfeaaa, bs 78 0x2abfaffaaffbfbfeaabf, bs 76 0xaafebfeabfefeffbfaa, bs 80 0xaafebfeabfefeffbfabf⟩

def my8 : Mark := ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩

def my9 : Mark := ⟨bs 64 0xbfbfeabfeaababaa, bs 68 0xbfbfeabfeaabababf, bs 66 0x2feffaaffaaaefeaa, bs 70 0x2feffaaffaaaefeabf⟩

def my10 : Mark := ⟨bs 100 0xbfabbfeabfafeababbfeaabaa, bs 104 0xbfabbfeabfafeababbfeaababf, bs 102 0x2feaeffaafebfaaeaeffaafeaa, bs 106 0x2feaeffaafebfaaeaeffaafeabf⟩

def my11 : Mark := ⟨bs 110 0x2feffbfbfeaababbfaffbfbfeaaa, bs 114 0x2feffbfbfeaababbfaffbfbfeaabf, bs 112 0xbfbfefeffaaaeaefebfefeffbfaa, bs 116
    0xbfbfefeffaaaeaefebfefeffbfabf⟩

def my12 : Mark := ⟨bs 160 0xbfabbfeabfafeababbfeabfaaeffaafeabbfeaaa, bs 164 0xbfabbfeabfafeababbfeabfaaeffaafeabbfeaabf, bs 162
    0x2feaeffaafebfaaeaeffaafeabbfeabfaaeffbfaa, bs 166 0x2feaeffaafebfaaeaeffaafeabbfeabfaaeffbfabf⟩

def my13 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def my14 : Mark := ⟨bs 48 0xbfabbfeaabaa, bs 52 0xbfabbfeaababf, bs 50 0x2feaeffaafeaa, bs 54 0x2feaeffaafeabf⟩

def my15 : Mark := ⟨bs 50 0x2feffbfababaa, bs 54 0x2feffbfabababf, bs 52 0xbfbfefeaefeaa, bs 56 0xbfbfefeaefeabf⟩

def my16 : Mark := ⟨bs 66 0x2abfefeaefeababaa, bs 70 0x2abfefeaefeabababf, bs 68 0xaaffbfabbfaaefeaa, bs 72 0xaaffbfabbfaaefeabf⟩

def my17 : Mark := ⟨bs 82 0x2abfaffbfabababbfeaaa, bs 86 0x2abfaffbfabababbfeaabf, bs 84 0xaafebfefeaeaeaeffbfaa, bs 88 0xaafebfefeaeaeaeffbfabf⟩

def my18 : Mark := ⟨bs 64 0xaaffaaaefebfeaaa, bs 68 0xaaffaaaefebfeaabf, bs 66 0x2abfeaabbfaffbfaa, bs 70 0x2abfeaabbfaffbfabf⟩

def my19 : Mark := ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩

def my20 : Mark := ⟨bs 88 0xaafebfeabfeaababbfeaaa, bs 92 0xaafebfeabfeaababbfeaabf, bs 90 0x2abfaffaaffaaaeaeffbfaa, bs 94 0x2abfaffaaffaaaeaeffbfabf⟩

def my21 : Mark := ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩

def my22 : Mark := ⟨bs 114 0x2aababababbfeabfefeaefebfeaaa, bs 118 0x2aababababbfeabfefeaefebfeaabf, bs 116 0xaaaeaeaeaeffaaffbfabbfaffbfaa, bs 120
    0xaaaeaeaeaeffaaffbfabbfaffbfabf⟩

def my23 : Mark := ⟨bs 58 0x2feffbfabbfeaaa, bs 62 0x2feffbfabbfeaabf, bs 60 0xbfbfefeaeffbfaa, bs 64 0xbfbfefeaeffbfabf⟩

def my24 : Mark := ⟨bs 48 0xaafeabbfeaaa, bs 52 0xaafeabbfeaabf, bs 50 0x2abfaaeffbfaa, bs 54 0x2abfaaeffbfabf⟩

def my25 : Mark := ⟨bs 136 0xaafeabbfefefeababbfefefeababbfeaaa, bs 140 0xaafeabbfefefeababbfefefeababbfeaabf, bs 138 0x2abfaaeffbfbfaaeaeffbfbfaaeaeffbfaa, bs 142
    0x2abfaaeffbfbfaaeaeffbfbfaaeaeffbfabf⟩

def my26 : Mark := ⟨bs 90 0x2feffaaaefeababbfeaabaa, bs 94 0x2feffaaaefeababbfeaababf, bs 92 0xbfbfeaabbfaaeaeffaafeaa, bs 96 0xbfbfeaabbfaaeaeffaafeabf⟩

def my27 : Mark := ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩

def my28 : Mark := ⟨bs 46 0x2aababbfeaaa, bs 50 0x2aababbfeaabf, bs 48 0xaaaeaeffbfaa, bs 52 0xaaaeaeffbfabf⟩

def my29 : Mark := ⟨bs 24 0xbfabaa, bs 28 0xbfababf, bs 26 0x2fefeaa, bs 30 0x2fefeabf⟩

def my30 : Mark := ⟨bs 58 0x2feffbfbfeaabaa, bs 62 0x2feffbfbfeaababf, bs 60 0xbfbfefeffaafeaa, bs 64 0xbfbfefeffaafeabf⟩

def my31 : Mark := ⟨bs 40 0xbfabbfeaaa, bs 44 0xbfabbfeaabf, bs 42 0x2feaeffbfaa, bs 46 0x2feaeffbfabf⟩

def my32 : Mark := ⟨bs 144 0xbfbfaaeaeffbfbfaffaaffbfabababbfeaaa, bs 148 0xbfbfaaeaeffbfbfaffaaffbfabababbfeaabf, bs 146 0x2fefeababbfefefebfeabfefeaeaeaeffbfaa, bs 150
    0x2fefeababbfefefebfeabfefeaeaeaeffbfabf⟩

def my33 : Mark := ⟨bs 56 0xbfbfeabfeaabaa, bs 60 0xbfbfeabfeaababf, bs 58 0x2feffaaffaafeaa, bs 62 0x2feffaaffaafeabf⟩

def my34 : Mark := ⟨bs 90 0x2abfeaabbfafeababbfeaaa, bs 94 0x2abfeaabbfafeababbfeaabf, bs 92 0xaaffaaaefebfaaeaeffbfaa, bs 96 0xaaffaaaefebfaaeaeffbfabf⟩

def my35 : Mark := ⟨bs 54 0x2abfeaabababaa, bs 58 0x2abfeaababababf, bs 56 0xaaffaaaeaefeaa, bs 60 0xaaffaaaeaefeabf⟩

def my36 : Mark := ⟨bs 106 0x2abfaffaaffbfabababbfeaabaa, bs 110 0x2abfaffaaffbfabababbfeaababf, bs 108 0xaafebfeabfefeaeaeaeffaafeaa, bs 112
    0xaafebfeabfefeaeaeaeffaafeabf⟩

def my37 : Mark := ⟨bs 114 0x2abfaffbfbfeabfeaababbfeaabaa, bs 118 0x2abfaffbfbfeabfeaababbfeaababf, bs 116 0xaafebfefeffaaffaaaeaeffaafeaa, bs 120
    0xaafebfefeffaaffaaaeaeffaafeabf⟩

def my38 : Mark := ⟨bs 64 0xbfbfeabfeabfeaaa, bs 68 0xbfbfeabfeabfeaabf, bs 66 0x2feffaaffaaffbfaa, bs 70 0x2feffaaffaaffbfabf⟩

def my39 : Mark := ⟨bs 32 0xbfababaa, bs 36 0xbfabababf, bs 34 0x2feaefeaa, bs 38 0x2feaefeabf⟩

def my40 : Mark := ⟨bs 66 0x2abfaffbfabababaa, bs 70 0x2abfaffbfababababf, bs 68 0xaafebfefeaeaefeaa, bs 72 0xaafebfefeaeaefeabf⟩

def my41 : Mark := ⟨bs 68 0xaaffbfbfefefeabaa, bs 72 0xaaffbfbfefefeababf, bs 70 0x2abfefeffbfbfafeaa, bs 74 0x2abfefeffbfbfafeabf⟩

def my42 : Mark := ⟨bs 72 0xaaaeaeffbfabbfeaaa, bs 76 0xaaaeaeffbfabbfeaabf, bs 74 0x2aababbfefeaeffbfaa, bs 78 0x2aababbfefeaeffbfabf⟩

def my43 : Mark := ⟨bs 34 0x2fefeabaa, bs 38 0x2fefeababf, bs 36 0xbfbfafeaa, bs 40 0xbfbfafeabf⟩

def my44 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩

def my45 : Mark := ⟨bs 90 0x2abfefeaeffbfbfeabfeaaa, bs 94 0x2abfefeaeffbfbfeabfeaabf, bs 92 0xaaffbfabbfefeffaaffbfaa, bs 96 0xaaffbfabbfefeffaaffbfabf⟩

def my46 : Mark := ⟨bs 72 0xaaaeaeffaaaefeabaa, bs 76 0xaaaeaeffaaaefeababf, bs 74 0x2aababbfeaabbfafeaa, bs 78 0x2aababbfeaabbfafeabf⟩

def my47 : Mark := ⟨bs 82 0x2abfaaeffaafeabbfeaaa, bs 86 0x2abfaaeffaafeabbfeaabf, bs 84 0xaafeabbfeabfaaeffbfaa, bs 88 0xaafeabbfeabfaaeffbfabf⟩

def my48 : Mark := ⟨bs 66 0x2feaeffbfabbfeaaa, bs 70 0x2feaeffbfabbfeaabf, bs 68 0xbfabbfefeaeffbfaa, bs 72 0xbfabbfefeaeffbfabf⟩

def my49 : Mark := ⟨bs 108 0xaafeabbfeabfaaeffbfabbfeaaa, bs 112 0xaafeabbfeabfaaeffbfabbfeaabf, bs 110 0x2abfaaeffaafeabbfefeaeffbfaa, bs 114
    0x2abfaaeffaafeabbfefeaeffbfabf⟩

def my50 : Mark := ⟨bs 56 0xbfabbfeaababaa, bs 60 0xbfabbfeaabababf, bs 58 0x2feaeffaaaefeaa, bs 62 0x2feaeffaaaefeabf⟩

def my51 : Mark := ⟨bs 100 0xaafeabbfefefeababbfeaabaa, bs 104 0xaafeabbfefefeababbfeaababf, bs 102 0x2abfaaeffbfbfaaeaeffaafeaa, bs 106 0x2abfaaeffbfbfaaeaeffaafeabf⟩

def my52 : Mark := ⟨bs 56 0xaaffbfbfeaabaa, bs 60 0xaaffbfbfeaababf, bs 58 0x2abfefeffaafeaa, bs 62 0x2abfefeffaafeabf⟩

def my53 : Mark := ⟨bs 144 0xaaffbfbfefefeababbfeabfaffbfbfeaabaa, bs 148 0xaaffbfbfefefeababbfeabfaffbfbfeaababf, bs 146 0x2abfefeffbfbfaaeaeffaafebfefeffaafeaa, bs 150
    0x2abfefeffbfbfaaeaeffaafebfefeffaafeabf⟩

def my54 : Mark := ⟨bs 56 0xaaffaaffbfabaa, bs 60 0xaaffaaffbfababf, bs 58 0x2abfeabfefefeaa, bs 62 0x2abfeabfefefeabf⟩

def my55 : Mark := ⟨bs 56 0xbfbfeaabababaa, bs 60 0xbfbfeaababababf, bs 58 0x2feffaaaeaefeaa, bs 62 0x2feffaaaeaefeabf⟩

def my56 : Mark := ⟨bs 64 0xaaffbfabbfeaabaa, bs 68 0xaaffbfabbfeaababf, bs 66 0x2abfefeaeffaafeaa, bs 70 0x2abfefeaeffaafeabf⟩

def my57 : Mark := ⟨bs 82 0x2abfefeaeffaafebfeaaa, bs 86 0x2abfefeaeffaafebfeaabf, bs 84 0xaaffbfabbfeabfaffbfaa, bs 88 0xaaffbfabbfeabfaffbfabf⟩

def my58 : Mark := ⟨bs 162 0x2feffbfbfeabfaffbfbfeabfaaeffbfabbfeaabaa, bs 166 0x2feffbfbfeabfaffbfbfeabfaaeffbfabbfeaababf, bs 164
    0xbfbfefeffaafebfefeffaafeabbfefeaeffaafeaa, bs 168 0xbfbfefeffaafebfefeffaafeabbfefeaeffaafeabf⟩

def my59 : Mark := ⟨bs 84 0xbfbfeabfeaabbfafeabaa, bs 88 0xbfbfeabfeaabbfafeababf, bs 86 0x2feffaaffaaaefebfafeaa, bs 90 0x2feffaaffaaaefebfafeabf⟩

def my60 : Mark := ⟨bs 74 0x2feffaaffaaaefeabaa, bs 78 0x2feffaaffaaaefeababf, bs 76 0xbfbfeabfeaabbfafeaa, bs 80 0xbfbfeabfeaabbfafeabf⟩

def my61 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩

def my62 : Mark := ⟨bs 110 0x2abfaffbfbfeabfaffbfbfeaabaa, bs 114 0x2abfaffbfbfeabfaffbfbfeaababf, bs 112 0xaafebfefeffaafebfefeffaafeaa, bs 116
    0xaafebfefeffaafebfefeffaafeabf⟩

def my63 : Mark := ⟨bs 126 0x2feffaaffbfabbfaaeaeffbfabbfeaaa, bs 130 0x2feffaaffbfabbfaaeaeffbfabbfeaabf, bs 128 0xbfbfeabfefeaefeababbfefeaeffbfaa, bs 132
    0xbfbfeabfefeaefeababbfefeaeffbfabf⟩

def my64 : Mark := ⟨bs 66 0x2feffaaffbfbfeaaa, bs 70 0x2feffaaffbfbfeaabf, bs 68 0xbfbfeabfefeffbfaa, bs 72 0xbfbfeabfefeffbfabf⟩

def my65 : Mark := ⟨bs 40 0xbfbfeaabaa, bs 44 0xbfbfeaababf, bs 42 0x2feffaafeaa, bs 46 0x2feffaafeabf⟩

def my66 : Mark := ⟨bs 72 0xaaffbfabababbfeaaa, bs 76 0xaaffbfabababbfeaabf, bs 74 0x2abfefeaeaeaeffbfaa, bs 78 0x2abfefeaeaeaeffbfabf⟩

def my67 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩

def my68 : Mark := ⟨bs 82 0x2feffaaffaaffbfbfeaaa, bs 86 0x2feffaaffaaffbfbfeaabf, bs 84 0xbfbfeabfeabfefeffbfaa, bs 88 0xbfbfeabfeabfefeffbfabf⟩

def my69 : Mark := ⟨bs 72 0xbfbfeabfeaabababaa, bs 76 0xbfbfeabfeaababababf, bs 74 0x2feffaaffaaaeaefeaa, bs 78 0x2feffaaffaaaeaefeabf⟩

def my70 : Mark := ⟨bs 64 0xaafebfeabfeaabaa, bs 68 0xaafebfeabfeaababf, bs 66 0x2abfaffaaffaafeaa, bs 70 0x2abfaffaaffaafeabf⟩

def my71 : Mark := ⟨bs 90 0x2abfefeaeffaaffbfbfeaaa, bs 94 0x2abfefeaeffaaffbfbfeaabf, bs 92 0xaaffbfabbfeabfefeffbfaa, bs 96 0xaaffbfabbfeabfefeffbfabf⟩

def my72 : Mark := ⟨bs 68 0xbfbfefeffbfbfeaaa, bs 72 0xbfbfefeffbfbfeaabf, bs 70 0x2feffbfbfefeffbfaa, bs 74 0x2feffbfbfefeffbfabf⟩

def my73 : Mark := ⟨bs 76 0xaaffbfbfaaefeababaa, bs 80 0xaaffbfbfaaefeabababf, bs 78 0x2abfefefeabbfaaefeaa, bs 82 0x2abfefefeabbfaaefeabf⟩

def my74 : Mark := ⟨bs 84 0xbfbfaaeaeffbfabbfeaaa, bs 88 0xbfbfaaeaeffbfabbfeaabf, bs 86 0x2fefeababbfefeaeffbfaa, bs 90 0x2fefeababbfefeaeffbfabf⟩

def my75 : Mark := ⟨bs 78 0x2feffbfbfafeabababaa, bs 82 0x2feffbfbfafeababababf, bs 80 0xbfbfefefebfaaeaefeaa, bs 84 0xbfbfefefebfaaeaefeabf⟩

def my76 : Mark := ⟨bs 74 0x2abfaaeffbfabbfeaaa, bs 78 0x2abfaaeffbfabbfeaabf, bs 76 0xaafeabbfefeaeffbfaa, bs 80 0xaafeabbfefeaeffbfabf⟩

def my77 : Mark := ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩

def my78 : Mark := ⟨bs 40 0xaafeababaa, bs 44 0xaafeabababf, bs 42 0x2abfaaefeaa, bs 46 0x2abfaaefeabf⟩

def my79 : Mark := ⟨bs 110 0x2feffbfbfeabfaaeffbfabbfeaaa, bs 114 0x2feffbfbfeabfaaeffbfabbfeaabf, bs 112 0xbfbfefeffaafeabbfefeaeffbfaa, bs 116
    0xbfbfefeffaafeabbfefeaeffbfabf⟩

def my80 : Mark := ⟨bs 74 0x2feffaaffaaffbfabaa, bs 78 0x2feffaaffaaffbfababf, bs 76 0xbfbfeabfeabfefefeaa, bs 80 0xbfbfeabfeabfefefeabf⟩

def my81 : Mark := ⟨bs 118 0x2feffbfbfeabfaaeffbfabbfeaabaa, bs 122 0x2feffbfbfeabfaaeffbfabbfeaababf, bs 120 0xbfbfefeffaafeabbfefeaeffaafeaa, bs 124
    0xbfbfefeffaafeabbfefeaeffaafeabf⟩

def my82 : Mark := ⟨bs 58 0x2abfefefebfeaaa, bs 62 0x2abfefefebfeaabf, bs 60 0xaaffbfbfaffbfaa, bs 64 0xaaffbfbfaffbfabf⟩

def my83 : Mark := ⟨bs 84 0xbfbfefeffaafeabbfeaaa, bs 88 0xbfbfefeffaafeabbfeaabf, bs 86 0x2feffbfbfeabfaaeffbfaa, bs 90 0x2feffbfbfeabfaaeffbfabf⟩

def my84 : Mark := ⟨bs 90 0x2abfaaeffaafeabbfeaabaa, bs 94 0x2abfaaeffaafeabbfeaababf, bs 92 0xaafeabbfeabfaaeffaafeaa, bs 96 0xaafeabbfeabfaaeffaafeabf⟩

def my85 : Mark := ⟨bs 56 0xaafeabbfeaabaa, bs 60 0xaafeabbfeaababf, bs 58 0x2abfaaeffaafeaa, bs 62 0x2abfaaeffaafeabf⟩

def my86 : Mark := ⟨bs 60 0xbfbfefeaefeabaa, bs 64 0xbfbfefeaefeababf, bs 62 0x2feffbfabbfafeaa, bs 66 0x2feffbfabbfafeabf⟩

def my87 : Mark := ⟨bs 58 0x2feffaaaefeabaa, bs 62 0x2feffaaaefeababf, bs 60 0xbfbfeaabbfafeaa, bs 64 0xbfbfeaabbfafeabf⟩

def my88 : Mark := ⟨bs 100 0xbfbfeabfefeffaaffbfababaa, bs 104 0xbfbfeabfefeffaaffbfabababf, bs 102 0x2feffaaffbfbfeabfefeaefeaa, bs 106 0x2feffaaffbfbfeabfefeaefeabf⟩

def my89 : Mark := ⟨bs 72 0xbfabbfeabfeabfeaaa, bs 76 0xbfabbfeabfeabfeaabf, bs 74 0x2feaeffaaffaaffbfaa, bs 78 0x2feaeffaaffaaffbfabf⟩

def my90 : Mark := ⟨bs 72 0xbfbfeaababbfeaabaa, bs 76 0xbfbfeaababbfeaababf, bs 74 0x2feffaaaeaeffaafeaa, bs 78 0x2feffaaaeaeffaafeabf⟩

def my91 : Mark := ⟨bs 84 0xbfbfeabfefeaefeababaa, bs 88 0xbfbfeabfefeaefeabababf, bs 86 0x2feffaaffbfabbfaaefeaa, bs 90 0x2feffaaffbfabbfaaefeabf⟩

def my92 : Mark := ⟨bs 90 0x2feffaaffaaffaaffbfabaa, bs 94 0x2feffaaffaaffaaffbfababf, bs 92 0xbfbfeabfeabfeabfefefeaa, bs 96 0xbfbfeabfeabfeabfefefeabf⟩

def my93 : Mark := ⟨bs 118 0x2abfefefeabbfefeffaaffbfbfeaaa, bs 122 0x2abfefefeabbfefeffaaffbfbfeaabf, bs 120 0xaaffbfbfaaeffbfbfeabfefeffbfaa, bs 124
    0xaaffbfbfaaeffbfbfeabfefeffbfabf⟩

def my94 : Mark := ⟨bs 58 0x2feffaafebfeaaa, bs 62 0x2feffaafebfeaabf, bs 60 0xbfbfeabfaffbfaa, bs 64 0xbfbfeabfaffbfabf⟩

def my95 : Mark := ⟨bs 74 0x2abfaffbfbfeabfeaaa, bs 78 0x2abfaffbfbfeabfeaabf, bs 76 0xaafebfefeffaaffbfaa, bs 80 0xaafebfefeffaaffbfabf⟩

def my96 : Mark := ⟨bs 124 0xaaffbfabababbfeabfefeaefebfeaaa, bs 128 0xaaffbfabababbfeabfefeaefebfeaabf, bs 126 0x2abfefeaeaeaeffaaffbfabbfaffbfaa, bs 130
    0x2abfefeaeaeaeffaaffbfabbfaffbfabf⟩

def my97 : Mark := ⟨bs 40 0xaafebfeaaa, bs 44 0xaafebfeaabf, bs 42 0x2abfaffbfaa, bs 46 0x2abfaffbfabf⟩

def my98 : Mark := ⟨bs 70 0x2abfefefebfafeabaa, bs 74 0x2abfefefebfafeababf, bs 72 0xaaffbfbfafebfafeaa, bs 76 0xaaffbfbfafebfafeabf⟩

def my99 : Mark := ⟨bs 94 0x2abfaffbfbfaffbfbfeaabaa, bs 98 0x2abfaffbfbfaffbfbfeaababf, bs 96 0xaafebfefefebfefeffaafeaa, bs 100 0xaafebfefefebfefeffaafeabf⟩

def my100 : Mark := ⟨bs 50 0x2abfaffbfabaa, bs 54 0x2abfaffbfababf, bs 52 0xaafebfefefeaa, bs 56 0xaafebfefefeabf⟩

def my101 : Mark := ⟨bs 48 0xaaffbfababaa, bs 52 0xaaffbfabababf, bs 50 0x2abfefeaefeaa, bs 54 0x2abfefeaefeabf⟩

def my102 : Mark := ⟨bs 64 0xaaffaaffaafeabaa, bs 68 0xaaffaaffaafeababf, bs 66 0x2abfeabfeabfafeaa, bs 70 0x2abfeabfeabfafeabf⟩

def my103 : Mark := ⟨bs 108 0xbfabbfeabfaaeffbfabbfeaabaa, bs 112 0xbfabbfeabfaaeffbfabbfeaababf, bs 110 0x2feaeffaafeabbfefeaeffaafeaa, bs 114
    0x2feaeffaafeabbfefeaeffaafeabf⟩

def my104 : Mark := ⟨bs 100 0xbfabbfeabfaaeffbfabbfeaaa, bs 104 0xbfabbfeabfaaeffbfabbfeaabf, bs 102 0x2feaeffaafeabbfefeaeffbfaa, bs 106 0x2feaeffaafeabbfefeaeffbfabf⟩

def my105 : Mark := ⟨bs 80 0xaaaeaeffaafeabbfeaaa, bs 84 0xaaaeaeffaafeabbfeaabf, bs 82 0x2aababbfeabfaaeffbfaa, bs 86 0x2aababbfeabfaaeffbfabf⟩

def my106 : Mark := ⟨bs 74 0x2feffaaaeaeaefeabaa, bs 78 0x2feffaaaeaeaefeababf, bs 76 0xbfbfeaabababbfafeaa, bs 80 0xbfbfeaabababbfafeabf⟩

def my107 : Mark := ⟨bs 88 0xaaffbfbfeabfeaabababaa, bs 92 0xaaffbfbfeabfeaababababf, bs 90 0x2abfefeffaaffaaaeaefeaa, bs 94 0x2abfefeffaaffaaaeaefeabf⟩

def my108 : Mark := ⟨bs 56 0xaafebfeabfeaaa, bs 60 0xaafebfeabfeaabf, bs 58 0x2abfaffaaffbfaa, bs 62 0x2abfaffaaffbfabf⟩

def my109 : Mark := ⟨bs 92 0xbfbfeabfefefeababbfeaaa, bs 96 0xbfbfeabfefefeababbfeaabf, bs 94 0x2feffaaffbfbfaaeaeffbfaa, bs 98 0x2feffaaffbfbfaaeaeffbfabf⟩

def my110 : Mark := ⟨bs 126 0x2feffaaffbfabbfaffaaffbfbfeaabaa, bs 130 0x2feffaaffbfabbfaffaaffbfbfeaababf, bs 128 0xbfbfeabfefeaefebfeabfefeffaafeaa, bs 132
    0xbfbfeabfefeaefebfeabfefeffaafeabf⟩

def my111 : Mark := ⟨bs 66 0x2feffbfbfeabfeaaa, bs 70 0x2feffbfbfeabfeaabf, bs 68 0xbfbfefeffaaffbfaa, bs 72 0xbfbfefeffaaffbfabf⟩

def my112 : Mark := ⟨bs 116 0xaaffbfbfeabfaffbfabababbfeaaa, bs 120 0xaaffbfbfeabfaffbfabababbfeaabf, bs 118 0x2abfefeffaafebfefeaeaeaeffbfaa, bs 122
    0x2abfefeffaafebfefeaeaeaeffbfabf⟩

def my113 : Mark := ⟨bs 110 0x2feffbfbfefeaeffbfabbfeaabaa, bs 114 0x2feffbfbfefeaeffbfabbfeaababf, bs 112 0xbfbfefeffbfabbfefeaeffaafeaa, bs 116
    0xbfbfefeffbfabbfefeaeffaafeabf⟩

def my114 : Mark := ⟨bs 74 0x2feffbfabbfeabfeaaa, bs 78 0x2feffbfabbfeabfeaabf, bs 76 0xbfbfefeaeffaaffbfaa, bs 80 0xbfbfefeaeffaaffbfabf⟩

def my115 : Mark := ⟨bs 136 0xaaffbfbfefefeababbfeabfaffbfbfeaaa, bs 140 0xaaffbfbfefefeababbfeabfaffbfbfeaabf, bs 138 0x2abfefeffbfbfaaeaeffaafebfefeffbfaa, bs 142
    0x2abfefeffbfbfaaeaeffaafebfefeffbfabf⟩

def my116 : Mark := ⟨bs 58 0x2abfaaefeababaa, bs 62 0x2abfaaefeabababf, bs 60 0xaafeabbfaaefeaa, bs 64 0xaafeabbfaaefeabf⟩

def my117 : Mark := ⟨bs 58 0x2abfaffbfbfeaaa, bs 62 0x2abfaffbfbfeaabf, bs 60 0xaafebfefeffbfaa, bs 64 0xaafebfefeffbfabf⟩

def my118 : Mark := ⟨bs 54 0x2aababbfeaabaa, bs 58 0x2aababbfeaababf, bs 56 0xaaaeaeffaafeaa, bs 60 0xaaaeaeffaafeabf⟩

def iy0 : List Bool := bs 18 0x2feff

def iy1 : List Bool := bs 16 0xaaff

def iy2 : List Bool := bs 26 0x2abfaff

def iy3 : List Bool := bs 80 0xbfbfefefebfefeffaaff

def iy4 : List Bool := bs 46 0x2fefebfefeff

def iy5 : List Bool := bs 28 0xbfbfaff

def iy6 : List Bool := bs 34 0x2abfefeff

def iy7 : List Bool := bs 26 0x2feaeff

def iy8 : List Bool := bs 50 0x2aababbfefeff

def iy9 : List Bool := bs 78 0x2fefebfeabfefeffaaff

def iy10 : List Bool := bs 32 0xaaffaaff

def iy11 : List Bool := bs 42 0x2abfefeaeff

def iy12 : List Bool := bs 66 0x2abfefeffaaaeaeff

def iy13 : List Bool := bs 136 0xaafebfeabfefeaeaefeababbfeabfaaeff

def iy14 : List Bool := bs 52 0xbfbfeabfefeff

def iy15 : List Bool := bs 36 0xbfbfefeff

def iy16 : List Bool := bs 34 0x2feffaaff

def iy17 : List Bool := bs 90 0x2feffbfbfaaefebfaaeaeff

def iy18 : List Bool := bs 24 0xaaaeff

def iy19 : List Bool := bs 44 0xaafebfefeff

def iy20 : List Bool := bs 44 0xbfbfaffaaff

def iy21 : List Bool := bs 42 0x2aababbfaff

def iy22 : List Bool := bs 42 0x2abfaaeaeff

def iy23 : List Bool := bs 78 0x2feffaaffbfbfefeaeff

def iy24 : List Bool := bs 60 0xbfbfefeffaaaeff

def iy25 : List Bool := bs 44 0xbfbfaaeaeff

def iy26 : List Bool := bs 68 0xaaffbfbfeabfefeff

def iy27 : List Bool := bs 44 0xbfbfefeaeff

def iy28 : List Bool := bs 42 0x2abfaffaaff

def iy29 : List Bool := bs 108 0xbfbfefefebfeabfefeffbfbfaff

def iy30 : List Bool := bs 114 0x2abfaffbfbfeabfefefebfaaeaeff

def iy31 : List Bool := bs 50 0x2feffaaaeaeff

def iy32 : List Bool := bs 60 0xaafebfeabfefeff

def iy33 : List Bool := bs 94 0x2feffaaffaaaefebfaaeaeff

def iy34 : List Bool := bs 50 0x2feffaaffaaff

def iy35 : List Bool := bs 44 0xbfbfeabfaff

def iy36 : List Bool := bs 110 0x2abfefeffbfbfeabfeabfaaeaeff

def iy37 : List Bool := bs 52 0xaaffbfbfaaeff

def iy38 : List Bool := bs 54 0x2feffbfbfefeff

def iy39 : List Bool := bs 68 0xbfbfefeffaaffaaff

def iy40 : List Bool := bs 84 0xaaffaaaefeabbfefeaeff

def iy41 : List Bool := bs 50 0x2abfefeffaaff

def iy42 : List Bool := bs 76 0xaaffbfabbfeabfefeff

def iy43 : List Bool := bs 70 0x2feffbfbfeabfaaeff

def iy44 : List Bool := bs 34 0x2abfaaeff

def iy45 : List Bool := bs 122 0x2abfeabfeabfeabfeaababbfaffaaff

def iy46 : List Bool := bs 48 0xaaffaaaeaeff

def iy47 : List Bool := bs 110 0x2abfefeffaaffbfbfeabfaffaaff

def iy48 : List Bool := bs 52 0xbfabbfefeaeff

def iy49 : List Bool := bs 60 0xbfabbfeabfaaeff

def iy50 : List Bool := bs 58 0x2abfefeaeaeaeff

def iy51 : List Bool := bs 60 0xbfbfaffaaffaaff

def iy52 : List Bool := bs 62 0x2fefebfeabfefeff

def iy53 : List Bool := bs 136 0xaaaeaeaeffbfbfeabfeabfaaefebfefeff

def iy54 : List Bool := bs 120 0xaaffbfbfeabfaffaaffbfababbfaff

def iy55 : List Bool := bs 118 0x2abfaffaaffbfabababbfeabfaaeff

def iy56 : List Bool := bs 56 0xaaffaaffaaaeff

def iy57 : List Bool := bs 94 0x2aabbfefeffaaffbfbfaaeff

def iy58 : List Bool := bs 50 0x2abfeabfefeff

def iy59 : List Bool := bs 128 0xbfbfeaabbfaffbfbfeabfeabfaaeaeff

def iy60 : List Bool := bs 42 0x2aabbfaaeff

def iy61 : List Bool := bs 84 0xaaaeaeffbfabbfefeaeff

def iy62 : List Bool := bs 54 0x2feffbfbfaaeff

def iy63 : List Bool := bs 48 0xaaaeaeaeaeff

def iy64 : List Bool := bs 88 0xbfbfefeaefebfefeffaaff

def iy65 : List Bool := bs 50 0x2aabbfaaeaeff

def iy66 : List Bool := bs 50 0x2feaeffaaaeff

def iy67 : List Bool := bs 78 0x2feaeffaafebfaaeaeff

def iy68 : List Bool := bs 122 0x2abfaaeffbfbfaaeaeffbfbfaaeaeff

def iy69 : List Bool := bs 48 0xaaaeaeffaaff

def iy70 : List Bool := bs 78 0x2abfefeffbfbfaaeaeff

def iy71 : List Bool := bs 58 0x2abfeabfaaeaeff

def iy72 : List Bool := bs 32 0xaaaeaeff

def iy73 : List Bool := bs 120 0xaaffbfbfaaeffbfbfeabfefeffaaff

def iy74 : List Bool := bs 60 0xbfbfeabfefeaeff

def iy75 : List Bool := bs 36 0xbfabbfaff

def iy76 : List Bool := bs 42 0x2feffaaaeff

def iy77 : List Bool := bs 106 0x2abfefeffaafebfefefebfefeff

def iy78 : List Bool := bs 130 0x2feffaaffbfbfefefebfeabfeabfefeff

def iy79 : List Bool := bs 68 0xaafebfeabfaaeaeff

def iy80 : List Bool := bs 122 0x2abfaffbfbfeabfaffbfbfeabfaaeff

def iy81 : List Bool := bs 52 0xbfababbfefeff

def iy82 : List Bool := bs 78 0x2abfeabfaaefebfefeff

def iy83 : List Bool := bs 64 0xbfbfefeffbfbfaff

def iy84 : List Bool := bs 70 0x2feffbfbfeabfefeff

def iy85 : List Bool := bs 88 0xaaffaaffaaaeffaaffaaff

def iy86 : List Bool := bs 58 0x2aababbfefeaeff

def iy87 : List Bool := bs 52 0xbfbfefeaeaeff

def iy88 : List Bool := bs 64 0xbfbfefefebfefeff

def iy89 : List Bool := bs 46 0x2feffbfbfaff

def iy90 : List Bool := bs 78 0x2feffaafebfeabfefeff

def iy91 : List Bool := bs 60 0xaaffbfbfefeaeff

def iy92 : List Bool := bs 98 0x2feffbfbfefeffbfbfefeaeff

def iy93 : List Bool := bs 62 0x2abfefefebfefeff

def iy94 : List Bool := bs 66 0x2abfeabfeabfefeff

def iy95 : List Bool := bs 78 0x2abfefeffaafebfefeff

def iy96 : List Bool := bs 114 0x2abfaffbfbfefeffaaffbfbfaaeff

def iy97 : List Bool := bs 92 0xbfabbfeabfeabfefeffaaff

def iy98 : List Bool := bs 116 0xaaffbfabababbfeabfaaeffaaaeff

def iy99 : List Bool := bs 72 0xaafebfefefebfefeff

def iy100 : List Bool := bs 96 0xbfbfefeffaafebfeabfefeff

def iy101 : List Bool := bs 76 0xaaffaaaefebfaaeaeff

def iy102 : List Bool := bs 62 0x2feffbfbfefeaeff

def iy103 : List Bool := bs 130 0x2feffbfbfeabfaaeffbfabbfeabfaaeff

def iy104 : List Bool := bs 122 0x2feffbfbfefeffaaaefebfeabfefeff

def iy105 : List Bool := bs 58 0x2abfefeffaaaeff

def iy106 : List Bool := bs 60 0xbfbfefeaeffaaff

def iy107 : List Bool := bs 118 0x2abfefeaeaeaeffaafeabbfefeaeff

def iy108 : List Bool := bs 102 0x2abfaaeffaafeabbfeabfaaeff

def iy109 : List Bool := bs 62 0x2abfefeffbfbfaff

def iy110 : List Bool := bs 98 0x2abfefeaeaeffaaffaaffaaff

def iy111 : List Bool := bs 58 0x2abfeabfefeaeff

def iy112 : List Bool := bs 112 0xbfbfefeaeffbfbfeabfefeffaaff

def iy113 : List Bool := bs 58 0x2abfaaeffaaaeff

def iy114 : List Bool := bs 122 0x2feffaaffbfabbfaffbfbfefeffaaff

def iy115 : List Bool := bs 40 0xaaffaaaeff

def iy116 : List Bool := bs 68 0xaaaeaefebfefeaeff

def iy117 : List Bool := bs 76 0xaafebfaaeaeffaaaeff

def iy118 : List Bool := bs 60 0xbfbfeabfaffaaff

def iy119 : List Bool := bs 60 0xaaaeaefebfefeff

def iy120 : List Bool := bs 96 0xaafebfefeffbfabbfefeaeff

def iy121 : List Bool := bs 70 0x2feffaaffbfbfaaeff

def iy122 : List Bool := bs 52 0xbfbfeaabbfaff

def iy123 : List Bool := bs 106 0x2abfaffbfbfaffbfbfeabfaaeff

def iy124 : List Bool := bs 54 0x2feaeffbfbfaff

def iy125 : List Bool := bs 130 0x2abfaffaaffaaaefebfefeaeffbfbfaff

def iy126 : List Bool := bs 146 0x2abfefeaeaeffbfbfeabfeabfaaefebfefeff

def iy127 : List Bool := bs 98 0x2feaeffaafebfefeffbfbfaff

def iy128 : List Bool := bs 86 0x2feffaaffaaffbfbfaaeff

def iy129 : List Bool := bs 118 0x2feffaaffbfbfeabfeabfefeffaaff

def iy130 : List Bool := bs 92 0xaaffaaffaaaefeabbfaaeff

def iy131 : List Bool := bs 92 0xaaaeaeffaafeabbfefeaeff

def iy132 : List Bool := bs 44 0xaaffbfbfaff

def iy133 : List Bool := bs 52 0xaaffbfbfefeff

def iy134 : List Bool := bs 78 0x2abfefeaeffbfbfefeff

def iy135 : List Bool := bs 110 0x2feffaaffaafeabbfeabfaffaaff

def iy136 : List Bool := bs 76 0xaaffaaffbfababbfaff

def iy137 : List Bool := bs 128 0xaaffbfababbfefeffbfababbfaaeaeff

def iy138 : List Bool := bs 90 0x2feffaaaeaeaeaeaeaeaeff

def iy139 : List Bool := bs 86 0x2feffaaffbfbfefeffaaff

def iy140 : List Bool := bs 70 0x2feffbfabababbfaff

def iy141 : List Bool := bs 90 0x2feaeffbfbfefeffbfbfaff

def iy142 : List Bool := bs 76 0xaaffbfabababbfefeff

def iy143 : List Bool := bs 84 0xaaffaaaeaeaeffbfbfaff

def iy144 : List Bool := bs 118 0x2feffaaffbfabbfeabfeabfaaeaeff

def iy145 : List Bool := bs 34 0x2aabbfaff

def iy146 : List Bool := bs 36 0xbfbfaaeff

def iy147 : List Bool := bs 96 0xaaffbfbfeabfefeffbfbfaff

def iy148 : List Bool := bs 86 0x2abfaffbfbfeabfaffaaff

def iy149 : List Bool := bs 102 0x2abfaaeffbfbfeabfefeffaaff

def iy150 : List Bool := bs 102 0x2feaeaeffaaffaaffbfbfaaeff

def iy151 : List Bool := bs 96 0xbfbfefeffaafeabbfefeaeff

def iy152 : List Bool := bs 78 0x2feffaaffaafebfaaeff

def iy153 : List Bool := bs 70 0x2abfaffbfbfefeaeff

def iy154 : List Bool := bs 66 0x2aababbfeabfaaeff

def nm0 : Mark :=
  ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def ns0 : List Bool :=
  bs 216 0xbfbfeabfefeffaebaaffbfbfebffeaaaffaafffeabfeabfeaefeab

def ny0 : Key :=
  ⟨nm0, false, ns0, 120⟩

def np0 : List Op :=
  (List.flatten [gs 3, [.go [1] 0], gs 3, [.ink 2 iy0], gs 4, [.ink 1 iy1], gs 4, [.ink 1 iy2, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.go [1, 1] 0], gs 12, [.ink 1 iy3],
    gs 11, [.go [1, 2] 2], gs 12, [.lev 13 my0], gs 16, [.lev 9 my1, .go [] 0, .go [1] 3], gs 7, [.ink 1 iy4], gs 4, [.ink 1 iy5, .go [] 0, .go [] 0, .ink 1 iy5], gs 7,
    [.go [] 1, .lev 5 my2, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .go [] 1], gs 4, [.ink 2 iy6, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy7, .go [] 0, .go [1] 2, .go [] 0,
    .go [] 1, .ink 1 iy0], gs 3])

def no0 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeaaaaeaeffbfbfeb) 9

def no1 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faebfaaaeaeffbfbfeb) 12

def no2 : LOp :=
  .run [.go [] 0, .ink 1 iy8] 12 (bs 42 0x2feaafffeab) 10

def no3 : LOp :=
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12

def no4 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12

def no5 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12

def no6 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12

def no7 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12

def no8 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 44 0xfebfeafebab) 11

def no9 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12

def no10 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12

def no11 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12

def no12 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 36 0xbfaaaaaab) 11

def no13 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12

def no14 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12

def no15 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12

def no16 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12

def no17 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12

def no18 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12

def no19 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12

def no20 : LOp :=
  .run [.go [] 0, .lev 5 my3, .lev 1 my3] 12 (bs 12 0xfeb) 11

def no21 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12

def nl0 : List LOp :=
  [no0, no1, no2, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na0 : SlowC :=
  ⟨ns0, np0, [1], (bs 36 0xffffefeff), (bs 30 0x1f01ffc0), 2, (bs 46 0x3faeffbfbfeb), nl0⟩

def np1 : List Op :=
  (List.flatten [gs 3, [.go [1] 0], gs 3, [.ink 2 iy0], gs 4, [.ink 1 iy1], gs 4, [.ink 1 iy2, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.go [1, 1] 0], gs 12, [.ink 1 iy3],
    gs 11, [.go [1, 2] 2], gs 12])

def nm1 : Mark :=
  ⟨bs 58 0x2fefebfeabfeaaa, bs 62 0x2fefebfeabfeaabf, bs 60 0xbfbfaffaaffbfaa, bs 64 0xbfbfaffaaffbfabf⟩

def ns1 : List Bool :=
  bs 114 0x3fafffebabafefffeabfeafffaaab

def ny1 : Key :=
  ⟨nm1, false, ns1, 128⟩

def ns2 : List Bool :=
  bs 230 0x2feffbfbfaffbfbfeabfebaaffaeabfaffaeabfebbfbfebaebfafeffab

def ns3 : List Bool :=
  bs 194 0x2feffbfbfaffbfbfeabfebaaffaeabfafffeababababfaaab

def np2 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0], gs 3, [.go [1] 0], gs 7, [.go [1] 0], gs 32, [.lev 28 my4, .go [] 0, .go [1] 0], gs 8, [.lev 6 my3], gs 5, [.go [1, 2] 2, .ink 2
    iy6, .go [] 0, .go [1] 3, .ink 1 iy2], gs 3, [.go [] 1], gs 6, [.go [] 1, .ink 1 iy9], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nk0 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [] 0

def nc0 : Cell :=
  ⟨[], 0, ns2, [.go [1] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns3 np2 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns4 : List Bool :=
  bs 222 0x2feffbfbfaffbfbfeabfebaaffaeabfafffeabababaabfefefebabab

def ns5 : List Bool :=
  bs 206 0x2feffbfbfaffbfbfeabfebaaffaeabfafffeabbfbfaaabffebab

def np3 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy10], gs 10, [.ink 2 iy11], gs 4, [.ink 2 iy7], gs 7, [.go [1] 0, .lev 5 my2], gs 9, [.go [1] 0, .lev 6 my2], gs 9, [.go [1] 0, .lev 6
    my2, .go [] 0, .go [1, 2] 2], gs 4])

def ns6 : List Bool :=
  bs 108 0xfffaafeaaafebffffeaababbfeb

def ns7 : List Bool :=
  bs 102 0x1f7c7f7f7ffc07f01fff07dfff

def ns8 : List Bool :=
  bs 102 0x2abfaaffbfbfeffaaaeaeffaeb

def no22 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2abfafebfabafeffaaaeaeffaeb) 12

def no23 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2abfafebfabfefeffaaaeaeffaeb) 12

def no24 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2abfafffaaabfefeffaaaeaeffaeb) 12

def no25 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2abfafffafeabfefeffaaaeaeffaeb) 12

def no26 : LOp :=
  .run [.go [] 0, .ink 2 iy12] 12 (bs 68 0xbfaabfebafeffaaab) 9

def no27 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbfaabfebafeffaafeb) 12

def no28 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfaabfebfefeffaaaeb) 12

def no29 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebfefeffabfaeb) 12

def no30 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfffafeaeaaaabaeb) 12

def no31 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfffafeaeaaafebaeb) 12

def no32 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfaabfffafeaebfaaaebaeb) 12

def no33 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfffafeaebfabfaebaeb) 12

def no34 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfffafeaffaaaabaebaeb) 12

def no35 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfffafeaffaaafebaebaeb) 12

def no36 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfffafeaffbfaaaebaebaeb) 12

def no37 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfffafeaffbfabfaebaebaeb) 12

def no38 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfaabffffeaaaffaaaabaebaebaeb) 12

def no39 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabffffeaaaffaaafebaebaebaeb) 12

def no40 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfaabffffeaaaffbfaaaebaebaebaeb) 12

def no41 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfaabffffeaaaffbfabfaebaebaebaeb) 12

def no42 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbfaabffffebfaaffaaaabaebaebaebaeb) 12

def no43 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbfaabffffebfaaffaaafebaebaebaebaeb) 12

def no44 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabffffebfaaffbfaaaebaebaebaebaeb) 12

def no45 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfaabffffebfaaffbfabfaebaebaebaebaeb) 12

def no46 : LOp :=
  .far 0 (bs 137 0xfbefbefbefbefbeffffe3ffe0f80fe0f80) [4] (bs 168 0xbffeabfebaaaebaaabaaffaaaabaebaebaebaebaeb)

def no47 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xbffeabfebaaaebaaabaaffaaafebaebaebaebaebaeb) 12

def no48 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xbffeabfebaaaebaaabaaffbfaaaebaebaebaebaebaeb) 12

def no49 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xbffeabfebaaaebaaabaaffbfabfaebaebaebaebaebaeb) 12

def no50 : LOp :=
  .run [.go [] 0, .lev 13 my1] 12 (bs 76 0xbffeabfebaaaebaafeb) 12

def no51 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffeabfebabfaebaaaeb) 12

def no52 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffeabfebabfaebabfaeb) 12

def no53 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffeabfebabfaffaaabaeb) 12

def no54 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffeabfebabfaffaafebaeb) 12

def no55 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffeabfffaabfaffaaaebaeb) 12

def no56 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbffeabfffaabfaffabfaebaeb) 12

def no57 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbffeabfffaabffeaaaabaebaeb) 12

def no58 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbffeabfffaabffeaaafebaebaeb) 12

def no59 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbffeabfffaabffebfaaaebaebaeb) 12

def no60 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbffeabfffaabffebfabfaebaebaeb) 12

def no61 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbffeabfffaabffffaaaabaebaebaeb) 12

def no62 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbffeabfffaabffffaaafebaebaebaeb) 12

def no63 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbffeabfffaabffffbfaaaebaebaebaeb) 12

def no64 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbffeabfffaabffffbfabfaebaebaebaeb) 12

def no65 : LOp :=
  .far 0 (bs 125 0xfbefbefbefbeffffe0fe0f8000fff80) [5] (bs 164 0xfebaafeabfebaaaebaafebabaaaabaebaebaebaeb)

def no66 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaafeabfebaaaebaafebabaaafebaebaebaebaeb) 12

def no67 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaafeabfebaaaebaafebabbfaaaebaebaebaebaeb) 12

def no68 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaafeabfebaaaebaafebabbfabfaebaebaebaebaeb) 12

def no69 : LOp :=
  .run [.go [] 0, .lev 11 my3, .ink 1 iy2] 12 (bs 68 0xfebaafeabfebaaaeb) 12

def no70 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaafeabfebabfaeb) 12

def no71 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaafeabfffaaabaeb) 12

def no72 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebaafeabfffaafebaeb) 12

def no73 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfebabffeababaaaebaeb) 10

def no74 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebabffeabababfaebaeb) 12

def no75 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebabffeabbfaaabaebaeb) 12

def no76 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfebabffeabbfaafebaebaeb) 12

def no77 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfabfaaaaaabaaababaaaebaebaeb) 12

def no78 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfabfaaaaaabaaabababfaebaebaeb) 12

def no79 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfabfaaaaaabaaabbfaaabaebaebaeb) 12

def no80 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfabfaaaaaabaaabbfaafebaebaebaeb) 12

def no81 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbfabfaaaaaabfeaababaaaebaebaebaeb) 12

def no82 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbfabfaaaaaabfeaabababfaebaebaebaeb) 12

def no83 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfabfaaaaaabfeaabbfaaabaebaebaebaeb) 12

def no84 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfabfaaaaaabfeaabbfaafebaebaebaebaeb) 12

def no85 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbfabfaaaafeabfeaababaaaebaebaebaebaeb) 12

def no86 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xbfabfaaaafeabfeaabababfaebaebaebaebaeb) 12

def no87 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbfabfaaaafeabfeaabbfaaabaebaebaebaebaeb) 12

def no88 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbfabfaaaafeabfeaabbfaafebaebaebaebaebaeb) 12

def no89 : LOp :=
  .run [.go [] 0, .lev 12 my5] 12 (bs 46 0x2feafeafeaab) 12

def no90 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2feafeafeafeb) 12

def no91 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2feafefeaaaaeb) 12

def no92 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feafefeaabfaeb) 12

def no93 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feafefefeaabaeb) 12

def no94 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2feafefefeafebaeb) 12

def no95 : LOp :=
  .run [.go [] 0, .lev 4 my3] 12 (bs 32 0xbfbfbfab) 12

def no96 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xbfbfbffeb) 12

def no97 : LOp :=
  .far 0 (bs 29 0xf800ffe) [0, 0] (bs 16 0xbfeb)

def nl1 : List LOp :=
  [no22, no23, no24, no25, no26, no27, no28, no29, no30, no31, no32, no33, no34, no35, no36, no37, no38, no39, no40, no41, no42, no43, no44, no45, no46, no47, no48, no49,
    no50, no51, no52, no53, no54, no55, no56, no57, no58, no59, no60, no61, no62, no63, no64, no65, no66, no67, no68, no69, no70, no71, no72, no73, no74, no75, no76,
    no77, no78, no79, no80, no81, no82, no83, no84, no85, no86, no87, no88, no89, no90, no91, no92, no93, no94, no95, no96, no97]

def nl2 : List LOp :=
  [.far 0 (bs 9 0xf8) [1] (bs 16 0xbfeb)]

def nk1 : Kind :=
  .fast nl1 nl2 (bs 16 0xbfeb) 4 0 1

def nc1 : Cell :=
  ⟨[1, 1, 1], 0, ns4, (gs 6), .turn (bs 40 0xaaffbfabab) ns5 np3 [1] ns6 ns7 0 ns8 nk1⟩

def ns9 : List Bool :=
  bs 220 0xbfbfefefebfefeffaaffaeabfebaafebfffaaeaeaeaaffabafeffab

def np4 : List Op :=
  (List.flatten [gs 8, [.go [1, 1] 0], gs 4, [.go [1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0]])

def ns10 : List Bool :=
  bs 172 0xaafebfefeffaafebfefeffbfbfeabfefeffaaffbfab

def ns11 : List Bool :=
  bs 104 0xbfbfefefffafffaeaabaeaaaab

def np5 : List Op :=
  (List.flatten [gs 24, [.lev 13 my6], gs 5, [.go [2] 2, .lev 4 my3], gs 8, [.lev 5 my3], gs 17])

def ns12 : List Bool :=
  bs 126 0x3faffbffefeaeffbfabfaebaebaebaeb

def ns13 : List Bool :=
  bs 120 0x7df7df7df7df7dffffc7f07ff1fc1f

def ns14 : List Bool :=
  bs 128 0xbfaaeffbfabbfeaaaaebaebaebaebaeb

def nk2 : Kind :=
  .third ⟨bs 68 0xbfaaeffbfabbfeaaa, bs 94 0x2aefeabbfefeaeffbfabfaeb, bs 93 0xfbefbffff8fe0ffe3f83efe⟩ [] 8

def nc2 : Cell :=
  ⟨[1, 1, 1], 0, ns9, np4, .turn ns10 ns11 np5 [1] ns12 ns13 1 ns14 nk2⟩

def ns15 : List Bool :=
  bs 232 0xbfbfefefebfefeffaaffaeabfebaafebfebaaffaefeffaebfeafebabab

def ns16 : List Bool :=
  bs 200 0xbfbfefefebfefeffaaffaeabfebaafebfffaaeaeaeaaffbfab

def np6 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .go [1] 0, .go [] 0, .go [1] 0], gs 8, [.ink 1 iy13, .go [] 0, .go [1] 0], gs 8, [.lev 6 my3], gs 5, [.go [1, 2] 2, .ink 2 iy6, .go
    [] 0, .go [1] 3, .ink 1 iy2], gs 3, [.go [] 1], gs 6, [.go [] 1, .ink 1 iy9], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc3 : Cell :=
  ⟨[1], 0, ns15, (List.flatten [gs 4, [.go [1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns16 np6 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns17 : List Bool :=
  bs 192 0xbfbfefefebfefeffaaffaeabfebaafebfebaaffaefeffaeb

def ns18 : List Bool :=
  bs 220 0xbfbfaffaefeffaebaafebfebaefeffaebaaffbfbfebaeafffaaabab

def ny2 : Key :=
  ⟨nm0, false, ns18, 133⟩

def np7 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 7, [.go [1] 0], gs 7, [.go [1, 1, 1] 0, .lev 9 my1], gs 12, [.ink 2 iy14], gs 42, [.lev 22 my7], gs 10, [.lev 6 my3], gs 17, [.go
    [1] 0], gs 7, [.go [1, 1, 2] 2, .lev 14 my8], gs 6, [.ink 1 iy15, .go [] 0]])

def ns19 : List Bool :=
  bs 62 0x3faffabbfffaefff

def ns20 : List Bool :=
  bs 72 0xfebfefffaeaeffbfeb

def no98 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebfefffaffaebfbfeb) 12

def no99 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebfefffaffaffbfbfeb) 12

def no100 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaaabbfbfaeafeaaffbfbfeb) 9

def no101 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaabbfbfaeafffaaffbfbfeb) 12

def no102 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaabbfbffeafeffaaffbfbfeb) 12

def no103 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaabbfbffefefeffaaffbfbfeb) 12

def no104 : LOp :=
  .run [.go [] 0, .ink 1 iy14] 12 (bs 66 0x3faebfaaaeaeabfab) 12

def no105 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faebfaaaeaeabffeb) 12

def no106 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faebfaaaffaebfbfeb) 12

def no107 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faebfaaaffaffbfbfeb) 12

def no108 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faebfbfafeaaffbfbfeb) 12

def no109 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faebfbfafffaaffbfbfeb) 12

def no110 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faffbfbffeffaaffbfbfeb) 12

def no111 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3ffebfabaafeffaaffbfbfeb) 12

def no112 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3ffebfabafefeffaaffbfbfeb) 12

def no113 : LOp :=
  .run [.go [] 0, .ink 1 iy14] 12 (bs 44 0xfffaffffeab) 12

def no114 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfffaffffefeb) 12

def no115 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xffffeaaafeaeb) 12

def no116 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xffffeaaafffaeb) 12

def no117 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xffffebfafeffaeb) 12

def no118 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xffffebffefeffaeb) 12

def no119 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebbfaaaebabfbfefeffaeb) 9

def no120 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebbfaaaebbfbfbfefeffaeb) 12

def no121 : LOp :=
  .run [.go [] 0, .ink 2 iy15] 12 (bs 52 0xfebbfbfaaffab) 12

def no122 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebbfbfaafffeb) 12

def no123 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfaabfebbffffaaeaeb) 10

def no124 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebbffffaaffaeb) 12

def no125 : LOp :=
  .far 0 (bs 73 0xfbe3ffe000fefe0f80) [4] (bs 104 0xbffeabfffaaeabfebabaaffaeb)

def no126 : LOp :=
  .run [.go [] 0, .ink 2 iy1] 12 (bs 80 0xbffeabfffaaeabfebfeb) 12

def no127 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffeabfffbfaebfaabfeb) 12

def no128 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffeabfffbfaebffeabfeb) 12

def no129 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffebfaabfabfffbfeabfeb) 12

def no130 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffebfaabfbfaabfbfeabfeb) 12

def no131 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbffebfaabfbfabfbfbfeabfeb) 12

def no132 : LOp :=
  .run [.go [] 0, .ink 1 iy16, .lev 1 my3] 12 (bs 44 0xbffebffeaab) 12

def no133 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xbffebffeafeb) 12

def no134 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xbffffaaaaaaeb) 12

def no135 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xbffffaaaabfaeb) 12

def no136 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xbffffaafeaabaeb) 12

def no137 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbffffaafeafebaeb) 12

def no138 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbffffafeaaaaebaeb) 12

def no139 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbffffafeaabfaebaeb) 12

def no140 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbffffafefeaabaebaeb) 12

def no141 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffffafefeafebaebaeb) 12

def no142 : LOp :=
  .far 0 (bs 73 0xfbefbefbffff83e000) [4] (bs 104 0xbffeabfebbfaaeaaaaebaebaeb)

def no143 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbffeabfebbfaaeaabfaebaebaeb) 12

def no144 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbffeabfebbfaaefeaabaebaebaeb) 12

def no145 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbffeabfebbfaaefeafebaebaebaeb) 12

def no146 : LOp :=
  .run [.go [] 0, .lev 8 my3] 12 (bs 58 0x2fffaaffaefefeb) 12

def no147 : LOp :=
  .far 0 (bs 51 0x3e0ffef8fff80) [2] (bs 66 0x3faeffaaffaefeaeb)

def no148 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeffaaffaefffaeb) 12

def no149 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faebfaaaffaeaaaffaeffaeb) 9

def no150 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faebfbfaafffebfaaeaeffaeb) 12

def no151 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faffbffffaaefebfaaeaeffaeb) 12

def no152 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faeaabfaefeaebbfaaefebfaaeaeffaeb) 9

def no153 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faefeaabaeaaaffbfaaefebfaaeaeffaeb) 12

def no154 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faefeaabaeaafebfbfaaefebfaaeaeffaeb) 12

def no155 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faefeaabaeaafffbfbfaaefebfaaeaeffaeb) 12

def no156 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faefeaabaffafeffbfbfaaefebfaaeaeffaeb) 12

def no157 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faefeaabafffefeffbfbfaaefebfaaeaeffaeb) 12

def no158 : LOp :=
  .run [.go [] 0, .ink 2 iy17] 12 (bs 72 0xbfaabfebfeafebabab) 10

def no159 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfaabfebfeafebabfeb) 12

def no160 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebfeafffaabfeb) 12

def no161 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebfeaffffeabfeb) 12

def no162 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 66 0x2feaafffefeafebab) 12

def no163 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2feaafffefeafebfeb) 12

def no164 : LOp :=
  .far 0 (bs 63 0x3e03effffefe0f80) [4] (bs 94 0x2feaaffaeaaaeaeaaafebfeb)

def no165 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2feaaffaeaaaeaebfaafebfeb) 12

def no166 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 70 0x2feaaffaeaaafffeab) 12

def no167 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feaaffaeaaafffefeb) 12

def no168 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaaffaeaafeaafeaeb) 12

def no169 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feaaffaeaafeaafffaeb) 12

def no170 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaaffaeaafffafeffaeb) 12

def no171 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaaffaeaaffffefeffaeb) 12

def no172 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 64 0xbffebfabfaafebab) 12

def no173 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbffebfabfaafebfeb) 12

def no174 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 40 0xbffffaaaab) 12

def no175 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xbffffaaafeb) 12

def no176 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xbffffbfaaaeb) 12

def no177 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xbffffbfabfaeb) 12

def no178 : LOp :=
  .far 0 (bs 45 0xfbeffffe000) [4] (bs 76 0xbffeabfebabaaaabaeb)

def no179 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffeabfebabaaafebaeb) 12

def no180 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffeabfebabbfaaaebaeb) 12

def no181 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffeabfebabbfabfaebaeb) 12

def no182 : LOp :=
  .run [.go [] 0, .lev 5 my3] 12 (bs 48 0xbffeabfebfeb) 12

def no183 : LOp :=
  .far 0 (bs 41 0xf80f8fff80) [2] (bs 56 0xfebbfebfaabfeb)

def no184 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebbfebffeabfeb) 12

def no185 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebaaaabfebabfbfeabfeb) 9

def no186 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebaaaabfebbfbfbfeabfeb) 12

def no187 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 72 0xbfaabfebaafeababab) 10

def no188 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfaabfebaafeababfeb) 12

def no189 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebaafebfaabfeb) 12

def no190 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaafebffeabfeb) 12

def no191 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffeabfebaafffbfeabfeb) 12

def no192 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffeabfebafeabfbfeabfeb) 12

def no193 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffeabfebafebfbfbfeabfeb) 12

def no194 : LOp :=
  .far 0 (bs 89 0xf8fff80ffe0f83ef8fff80) [2] (bs 104 0xfebbfeabfffafeabbfbfeabfeb)

def no195 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 68 0xfebbfeabfffafefeb) 12

def no196 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebbfeabffffefeaeb) 12

def no197 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebbfeabffffefffaeb) 12

def no198 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebbfebfabfaaaeffaeb) 12

def no199 : LOp :=
  .run [.go [] 0, .ink 2 iy18] 12 (bs 48 0xfebbfffaaaab) 12

def no200 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfebbfffaaafeb) 12

def no201 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebbfffbfaaaeb) 12

def no202 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebbfffbfabfaeb) 12

def no203 : LOp :=
  .run [.go [] 0, .lev 3 my3] 12 (bs 56 0xfebaafeabfebab) 9

def no204 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebaafeabfebfeb) 12

def no205 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebaaaebfaabfeb) 10

def no206 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaaebffeabfeb) 12

def no207 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfebabffffbfeabfeb) 12

def no208 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfaabfebbfaaabfbfeabfeb) 12

def no209 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfebbfaabfbfbfeabfeb) 12

def no210 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 60 0xbfaabfebbffeaab) 12

def no211 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbfaabfebbffeafeb) 12

def no212 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbffeabfebaaaaaaeb) 12

def no213 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbffeabfebaaaabfaeb) 12

def no214 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbffeabfebaafeaabaeb) 12

def no215 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffeabfebaafeafebaeb) 12

def no216 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffeabfebafeaaaaebaeb) 12

def no217 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffeabfebafeaabfaebaeb) 12

def no218 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffeabfebafefeaabaebaeb) 12

def no219 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffeabfebafefeafebaebaeb) 12

def no220 : LOp :=
  .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb)

def no221 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebbfeabfffaaeaabfaebaebaeb) 12

def no222 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebbfeabfffaaefeaabaebaebaeb) 12

def no223 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebbfeabfffaaefeafebaebaebaeb) 12

def no224 : LOp :=
  .run [.go [] 0, .lev 8 my3] 12 (bs 58 0x3faeffaafffefeb) 12

def no225 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3faeffafeaafeaeb) 12

def no226 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeffafeaafffaeb) 12

def no227 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeffafffafeffaeb) 12

def no228 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeffaffffefeffaeb) 12

def no229 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 72 0xfebaaaabfffaafebab) 9

def no230 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaaaabfffaafebfeb) 12

def no231 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 64 0xbfaabfebaafeabab) 10

def no232 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbfaabfebaafeabfeb) 12

def no233 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 50 0x2fffaaffaeaab) 12

def no234 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2fffaaffaeafeb) 12

def no235 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2fffaafffeaaaeb) 12

def no236 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2fffaafffeabfaeb) 12

def no237 : LOp :=
  .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb)

def no238 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeaaaaffaeaaaeaeafebaeb) 12

def no239 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faeaaaaffaeaaaefeaaaebaeb) 12

def no240 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaefeabfaebaeb) 12

def no241 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaffaaaeaeaabaebaeb) 12

def no242 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaffaaaeaeafebaebaeb) 12

def no243 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaefeaaaebaebaeb) 12

def no244 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaefeabfaebaebaeb) 12

def no245 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faeabfafeaaffaaaeaeaabaebaebaeb) 12

def no246 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faeabfafeaaffaaaeaeafebaebaebaeb) 12

def no247 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaefeaaaebaebaebaeb) 12

def no248 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaefeabfaebaebaebaeb) 12

def no249 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faeabfafffaaffaaaeaeaabaebaebaebaeb) 12

def no250 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faeabfafffaaffaaaeaeafebaebaebaebaeb) 12

def no251 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaefeaaaebaebaebaebaeb) 12

def no252 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaefeabfaebaebaebaebaeb) 12

def no253 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x2feaaffaeabffeffaaffaaaeaeaabaebaebaebaebaeb) 10

def no254 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x2feaaffaeabffeffaaffaaaeaeafebaebaebaebaebaeb) 12

def no255 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaefeaaaebaebaebaebaebaeb) 12

def no256 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaefeabfaebaebaebaebaebaeb) 12

def no257 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x2feaaffaebfaafeffaaffaaaeaeaabaebaebaebaebaebaeb) 12

def no258 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x2feaaffaebfaafeffaaffaaaeaeafebaebaebaebaebaebaeb) 12

def no259 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaefeaaaebaebaebaebaebaebaeb) 12

def no260 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaefeabfaebaebaebaebaebaebaeb) 12

def no261 : LOp :=
  .run [.go [] 0] 12 (bs 206 0x2feaaffaebfafefeffaaffaaaeaeaabaebaebaebaebaebaebaeb) 12

def no262 : LOp :=
  .run [.go [] 0] 12 (bs 210 0x2feaaffaebfafefeffaaffaaaeaeafebaebaebaebaebaebaebaeb) 12

def no263 : LOp :=
  .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaefeaaaebaebaebaebaebaebaebaeb) 12

def no264 : LOp :=
  .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaefeabfaebaebaebaebaebaebaebaeb) 12

def no265 : LOp :=
  .run [.go [] 0, .lev 17 my9] 12 (bs 56 0xbffeabfffafeab) 12

def nl3 : List LOp :=
  [no98, no99, no100, no101, no102, no103, no104, no105, no106, no107, no108, no109, no110, no111, no112, no113, no114, no115, no116, no117, no118, no119, no120, no121,
    no122, no123, no124, no125, no126, no127, no128, no129, no130, no131, no132, no133, no134, no135, no136, no137, no138, no139, no140, no141, no142, no143, no144,
    no145, no146, no147, no148, no149, no150, no151, no152, no153, no154, no155, no156, no157, no158, no159, no160, no161, no162, no163, no164, no165, no166, no167,
    no168, no169, no170, no171, no172, no173, no174, no175, no176, no177, no178, no179, no180, no181, no182, no183, no184, no185, no186, no187, no188, no189, no190,
    no191, no192, no193, no194, no195, no196, no197, no198, no199, no200, no201, no202, no203, no204, no205, no206, no207, no208, no209, no210, no211, no212, no213,
    no214, no215, no216, no217, no218, no219, no220, no221, no222, no223, no224, no225, no226, no227, no228, no229, no230, no231, no232, no233, no234, no235, no236,
    no237, no238, no239, no240, no241, no242, no243, no244, no245, no246, no247, no248, no249, no250, no251, no252, no253, no254, no255, no256, no257, no258, no259,
    no260, no261, no262, no263, no264, no265]

def na1 : SlowC :=
  ⟨ns18, np7, [1], ns19, (bs 56 0x7c07f01fdf001f), 2, ns20, nl3⟩

def np8 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 7, [.go [1] 0], gs 7, [.go [1, 1, 1] 0]])

def nm2 : Mark :=
  ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def ns21 : List Bool :=
  bs 174 0x2fefebfebbfbfebaeabffeaaffababfbfbfbfeaefeab

def ny3 : Key :=
  ⟨nm2, false, ns21, 120⟩

def np9 : List Op :=
  (List.flatten [gs 3, [.go [2] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 2 iy19], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc4 : Cell :=
  ⟨[], 0, (bs 60 0xaaffaebfafeffab), [.go [1] 0, .go [] 0, .go [1, 0] 2], .turn (bs 32 0xaaffbfab) (bs 34 0x3faaefeab) np9 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20
    0xaaaeb) nk0⟩

def ns22 : List Bool :=
  bs 62 0x3faaeaefefebabab

def nk3 : Kind :=
  .fast [] nl2 (bs 16 0xbfeb) 0 0 1

def nc5 : Cell :=
  ⟨[1, 0], 2, ns22, (List.flatten [[.go [1, 3] 2], gs 7]), .turn2 (bs 58 0x2feffaaffbfabab) (bs 52 0xfffabfbfaaaab) ⟨(List.flatten [gs 4, [.lev 3 my3, .go [] 0]]), [1],
    (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs 16 0xbfeb)⟩ nk3⟩

def no266 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 10 0x3eb) 13

def no267 : LOp :=
  .run [.go [] 0] 12 (bs 34 0x2feabfaeb) 12

def no268 : LOp :=
  .far 0 (bs 27 0x3efbffe) [0] (bs 26 0x2aabaeb)

def nl4 : List LOp :=
  [no266, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk4 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl4 1

def nc6 : Cell :=
  ⟨[1, 0], 2, (bs 60 0xfeabababafeffab), (gs 3), .turn (bs 32 0xaaffbfab) (bs 40 0xfffaaaabab) [.go [] 0, .go [] 0] [1] (bs 42 0x3ffeabfaaff) (bs 36 0x7c7ffdfff) 0 (bs 36
    0xaaaeabfeb) nk4⟩

def ns23 : List Bool :=
  bs 62 0x2abfebfeafebabab

def no269 : LOp :=
  .far 0 (bs 45 0xf8fefe0f83e) [1] (bs 52 0xbfafeababbfeb)

def nl5 : List LOp :=
  [no269]

def nk5 : Kind :=
  .fast [] nl5 (bs 52 0xbfafeababbfeb) 0 0 1

def nc7 : Cell :=
  ⟨[1], 0, ns23, (List.flatten [gs 4, [.go [1, 0] 2]]), .turn (bs 40 0xaaffbfabab) (bs 40 0xfeababbfab) [.go [] 0, .go [1] 2] [1] (bs 50 0x3ffeaaaffaeff) (bs 44
    0x7c7f7f07c1f) 1 (bs 52 0xbfafeababbfeb) nk5⟩

def ns24 : List Bool :=
  bs 370 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeffaebababfaeabfaaebfbfeaabaafeafebffeaaafefebaafeabbfebab

def ny4 : Key :=
  ⟨nm0, false, ns24, 120⟩

def np10 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy20], gs 7, [.ink 2 iy0], gs 6, [.ink 2 iy0], gs 3, [.ink 1 iy1], gs 9, [.ink 2 iy6], gs 4, [.ink 1 iy1], gs 5, [.go [1] 0, .ink 1 iy21,
    .go [] 0, .ink 1 iy2], gs 8, [.ink 2 iy15], gs 5, [.ink 1 iy0], gs 9, [.ink 2 iy6], gs 4, [.ink 2 iy18], gs 20, [.lev 11 my1], gs 3, [.ink 1 iy7], gs 4, [.ink 1 iy6,
    .go [] 0, .go [1] 0], gs 8, [.lev 6 my3, .go [] 0, .go [1] 0], gs 4, [.ink 2 iy19], gs 16, [.lev 9 my1], gs 10, [.lev 6 my3, .go [] 0, .go [] 0, .lev 2 my3, .go [1,
    0] 2, .go [] 0, .go [1] 2, .ink 1 iy0, .go [] 0, .go [] 0]])

def no270 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 22 0x2fefeb) 12

def no271 : LOp :=
  .run [.go [] 0] 12 (bs 34 0x3faefeaeb) 11

def no272 : LOp :=
  .run [.go [] 0] 12 (bs 38 0x3faefffaeb) 12

def no273 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeaaaaffaeffaeb) 9

def no274 : LOp :=
  .run [.go [] 0, .ink 2 iy22] 12 (bs 32 0xbfaabfeb) 10

def nl6 : List LOp :=
  [no270, no271, no272, no273, no274, no21]

def na2 : SlowC :=
  ⟨ns24, np10, [1], (bs 38 0x3ffebfaaff), (bs 32 0x7c7ffc1f), 1, (bs 40 0xbfaaeabfeb), nl6⟩

def np11 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy20], gs 7, [.ink 2 iy0], gs 6, [.ink 2 iy0], gs 3, [.ink 1 iy1], gs 9, [.ink 2 iy6], gs 4, [.ink 1 iy1], gs 5, [.go [1] 0, .ink 1 iy21,
    .go [] 0, .ink 1 iy2], gs 8, [.ink 2 iy15], gs 5, [.ink 1 iy0], gs 9, [.ink 2 iy6], gs 4, [.ink 2 iy18], gs 20])

def ns25 : List Bool :=
  bs 184 0xaafebfefeffaebaaaeffaebafebfababfaafffaabfbfab

def ny5 : Key :=
  ⟨nm2, false, ns25, 139⟩

def ns26 : List Bool :=
  bs 472 0xaaaeffaebaaffbfbfebaefeffaefeffbfbfebaeabfaffaeaababbfaffaeabfebaaffbfbfebaeabfebbfbfebaefeffaebbfbfaffaaffaebfafeffab

def ns27 : List Bool :=
  bs 440 0xaaaeffaebaaffbfbfebaefeffaefeffbfbfebaeabfaffaeaababbfaffaeabfebaaffbfbfebaeabfebbfbfebaefeffaebbfbffeaaaefeab

def np12 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1, 1, 1] 0], gs 5, [.ink 2 iy6], gs 10, [.ink 2 iy23], gs 5, [.go [1] 0], gs 19, [.go [1] 0, .lev 14 my10], gs 9, [.go [1] 0, .lev 6
    my2], gs 10, [.lev 6 my2], gs 9, [.go [1, 1] 0], gs 3, [.go [1, 1, 1] 0], gs 48, [.lev 32 my11], gs 3, [.ink 1 iy1], gs 9, [.ink 2 iy24], gs 8, [.lev 5 my3], gs 4,
    [.lev 3 my3], gs 4, [.lev 3 my3], gs 7, [.go [1] 0, .lev 5 my3, .go [] 0, .go [1] 1, .go [] 0, .go [1] 2], gs 19, [.go [] 1, .lev 13 my1], gs 3, [.ink 1 iy5], gs 5,
    [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc8 : Cell :=
  ⟨[], 0, ns26, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns27 np12 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns28 : List Bool :=
  bs 468 0xaaaeffaebaaffbfbfebaefeffaefeffbfbfebaeabfaffaeaababbfaffaeabfebaaffbfbfebaeabfebbfbfebaefeffaebbfbffeaaaeaefefebabab

def ns29 : List Bool :=
  bs 422 0x2aabbfebaeabfefeffaebbfbfebbfbfefeffaebaafebfebaaaeaefebfebaaffaeabfefeffaffaaeaeaeaaffabaabfffaeafeaaaaab

def np13 : List Op :=
  (List.flatten [gs 8, [.lev 5 my3], gs 10, [.ink 2 iy23], gs 5, [.go [1] 0], gs 19, [.go [1] 0, .lev 14 my10], gs 9, [.go [1] 0, .lev 6 my2], gs 10, [.lev 6 my2], gs 9,
    [.go [1, 1] 0], gs 3, [.go [1, 1, 1] 0], gs 48, [.lev 32 my11], gs 3, [.ink 1 iy1], gs 9, [.ink 2 iy24], gs 8, [.lev 5 my3], gs 4, [.lev 3 my3], gs 4, [.lev 3 my3],
    gs 7, [.go [1] 0, .lev 5 my3, .go [] 0, .go [1] 1, .go [] 0, .go [1] 2], gs 19, [.go [] 1, .lev 13 my1], gs 3, [.ink 1 iy5], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc9 : Cell :=
  ⟨[1, 1], 0, ns28, (List.flatten [[.go [1, 1, 1, 1, 1] 0], gs 7]), .turn (bs 58 0x2feffaaffbfabab) ns29 np13 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns30 : List Bool :=
  bs 466 0x2aabbfebaeabfefeffaebbfbfebbfbfefeffaebaafebfebaaaeaefebfebaaffaeabfefeffaebaaffaefeffaebbfbfebaefefffaaabababafeffab

def ns31 : List Bool :=
  bs 446 0x2aabbfebaeabfefeffaebbfbfebbfbfefeffaebaafebfebaaaeaefebfebaaffaeabfefeffaebaaffaefeffaebbfbfebaefefffabfaaaabab

def np14 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0, .ink 1 iy1], gs 8, [.lev 5 my2], gs 25, [.go [1] 0], gs 19, [.go [1] 0, .lev 24 my12], gs 9, [.go [1] 0, .lev 6
    my2], gs 10, [.lev 6 my2], gs 9, [.go [1, 1] 0], gs 3, [.go [1, 1, 1] 0], gs 48, [.lev 32 my11], gs 3, [.ink 1 iy1], gs 9, [.ink 2 iy24], gs 8, [.lev 5 my3], gs 4,
    [.lev 3 my3], gs 4, [.lev 3 my3], gs 7, [.go [1] 0, .lev 5 my3, .go [] 0, .go [1] 1, .go [] 0, .go [1] 2], gs 19, [.go [] 1, .lev 13 my1], gs 3, [.ink 1 iy5], gs 5,
    [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc10 : Cell :=
  ⟨[1, 1], 0, ns30, (gs 3), .turn (bs 32 0xaaffbfab) ns31 np14 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns32 : List Bool :=
  bs 474 0x2aabbfebaeabfefeffaebbfbfebbfbfefeffaebaafebfebaaaeaefebfebaaffaeabfefeffaebaaffaefeffaebbfbfebaefefebfeabfebfeafebabab

def ns33 : List Bool :=
  bs 446 0x2aabbfebaeabfefeffaebbfbfebbfbfefeffaebaafebfebaaaeaefebfebaaffaeabfefeffaebaaffaefeffaebbfbfebaefefffaaababbfab

def np15 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy25], gs 25, [.go [1] 0], gs 19, [.go [1] 0, .lev 24 my12], gs 9, [.go [1] 0, .lev 6
    my2], gs 10, [.lev 6 my2], gs 9, [.go [1, 1] 0], gs 3, [.go [1, 1, 1] 0], gs 48, [.lev 32 my11], gs 3, [.ink 1 iy1], gs 9, [.ink 2 iy24], gs 8, [.lev 5 my3], gs 4,
    [.lev 3 my3], gs 4, [.lev 3 my3], gs 7, [.go [1] 0, .lev 5 my3, .go [] 0, .go [1] 1, .go [] 0, .go [1] 2], gs 19, [.go [] 1, .lev 13 my1], gs 3, [.ink 1 iy5], gs 5,
    [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc11 : Cell :=
  ⟨[1], 0, ns32, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns33 np15 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns34 : List Bool :=
  bs 434 0x2aabbfebaeabfefeffaebbfbfebbfbfefeffaebaafebfebaaaeaefebfebaaffaeabfefeffaebaaffaefeffaebbfbfebaefefebfeabfeb

def ns35 : List Bool :=
  bs 366 0x2feaeffaebaaffaefeffbfbfefefebfebbfbfaffbfbfebaeabfefeffbfabbfebafffebfaaabaafffaaeaaaeabfab

def ny6 : Key :=
  ⟨nm2, false, ns35, 120⟩

def np16 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy19], gs 5, [.go [1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy26], gs 5, [.ink 1 iy0, .go [] 0, .go [] 0, .lev 2 my3], gs 6, [.go [1, 1,
    1, 1, 1] 0], gs 3, [.ink 2 iy27], gs 24, [.lev 13 my13], gs 4, [.ink 1 iy0], gs 7, [.go [1, 2, 3] 2, .ink 2 iy28], gs 8, [.lev 5 my3], gs 6, [.lev 4 my3], gs 3, [.ink
    1 iy1], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15], gs 5, [.go [] 1, .ink 2 iy0], gs 8, [.go [] 1], gs 6, [.go [] 1, .ink 2 iy29], gs 19, [.go [1] 2,
    .lev 11 my1], gs 3, [.go [] 1], gs 6, [.ink 2 iy15], gs 3])

def ns36 : List Bool :=
  bs 64 0xfffafefeaebbffeb

def ns37 : List Bool :=
  bs 66 0x2feabafeabfeffaeb

def no275 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2feabafebfafeffaeb) 12

def no276 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feabafebffefeffaeb) 12

def no277 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2fefffafffbfefeffaeb) 12

def no278 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feffffeabfbfefeffaeb) 12

def no279 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feffffebfbfbfefeffaeb) 12

def no280 : LOp :=
  .run [.go [] 0, .ink 2 iy15] 12 (bs 74 0x3faeaaafeaaffaefeab) 8

def no281 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaaafeaaffaefefeb) 12

def no282 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeaaafffaaffaefeaeb) 12

def no283 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeaaafffaaffaefffaeb) 12

def no284 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faffaafeaeaaaffaeffaeb) 12

def no285 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faffaaffffebfaaeaeffaeb) 12

def no286 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2feafffafeabfaefebfaaeaeffaeb) 10

def no287 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faffaaaeaaaebfbfefebfaaeaeffaeb) 11

def no288 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faffaaaeabffeabafefebfaaeaeffaeb) 12

def no289 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faffaaaeabffeabfefefebfaaeaeffaeb) 12

def no290 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faffabfaebfbfeabfefefebfaaeaeffaeb) 12

def no291 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faffabfaffbfbfeabfefefebfaaeaeffaeb) 12

def no292 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3ffeaaabfaffbfbfeabfefefebfaaeaeffaeb) 12

def no293 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3ffeafeabfaffbfbfeabfefefebfaaeaeffaeb) 12

def no294 : LOp :=
  .run [.go [] 0, .ink 2 iy30] 12 (bs 36 0xbfaaaaaab) 11

def nl7 : List LOp :=
  [no275, no276, no277, no278, no279, no280, no281, no282, no283, no284, no285, no286, no287, no288, no289, no290, no291, no292, no293, no294, no13, no14, no15, no16,
    no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na3 : SlowC :=
  ⟨ns35, np16, [1], ns36, (bs 58 0x1f7c07f1ffffc1f), 1, ns37, nl7⟩

def np17 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy19], gs 5, [.go [1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy26], gs 5, [.ink 1 iy0, .go [] 0, .go [] 0]])

def ns38 : List Bool :=
  bs 242 0x2feaeffaebaaffaefeffbfbfefefebfebbfbffebfbfaaabbfbfafeaefeaeb

def ny7 : Key :=
  ⟨nm0, false, ns38, 123⟩

def ns39 : List Bool :=
  bs 208 0xbfbfebaaffbfbfeabfefeffaebaafebfefeffaeabfebfafeffab

def ns40 : List Bool :=
  bs 184 0xbfbfebaaffbfbfeabfefeffaebaafebfefeffaebffeaab

def np18 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 18, [.lev 10 my14], gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1] 0], gs 26, [.lev 15 my6], gs 5, [.go [1, 1, 2,
    3] 3], gs 32, [.lev 20 my15], gs 16, [.lev 9 my3, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .ink 1 iy5], gs 3, [.go [1] 2], gs 4, [.ink 2 iy6], gs 4, [.go [] 1], gs 4,
    [.go [] 1, .ink 2 iy31], gs 9])

def ns41 : List Bool :=
  bs 90 0x3fbfbffffaaefeabfaebaeb

def ns42 : List Bool :=
  bs 92 0x7df7df7dfff7f07dfdf001f

def ns43 : List Bool :=
  bs 100 0xbffeffaefeababaaaebaebaeb

def no295 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbffeffaefeabababfaebaebaeb) 12

def no296 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbffeffaefeabbfaaabaebaebaeb) 12

def no297 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbffeffaefeabbfaafebaebaebaeb) 12

def no298 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabfebabfaeaefeababaaaebaebaebaeb) 9

def no299 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfaabfebabfaeaefeabababfaebaebaebaeb) 12

def no300 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbfaabfebabfaeaefeabbfaaabaebaebaebaeb) 12

def no301 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xbfaabfebabfaeaefeabbfaafebaebaebaebaeb) 12

def no302 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbfaabfffabfbfeaefeababaaaebaebaebaebaeb) 12

def no303 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbfaabfffabfbfeaefeabababfaebaebaebaebaeb) 12

def no304 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xbfaabfffabfbfeaefeabbfaaabaebaebaebaebaeb) 12

def no305 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xbfaabfffabfbfeaefeabbfaafebaebaebaebaebaeb) 12

def no306 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xbfabfaaaaaabafeaefeababaaaebaebaebaebaebaeb) 12

def no307 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xbfabfaaaaaabafeaefeabababfaebaebaebaebaebaeb) 12

def no308 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xbfabfaaaaaabafeaefeabbfaaabaebaebaebaebaebaeb) 12

def no309 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xbfabfaaaaaabafeaefeabbfaafebaebaebaebaebaebaeb) 12

def no310 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xbfabfaaaaaabfefeaefeababaaaebaebaebaebaebaebaeb) 12

def no311 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xbfabfaaaaaabfefeaefeabababfaebaebaebaebaebaebaeb) 12

def no312 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xbfabfaaaaaabfefeaefeabbfaaabaebaebaebaebaebaebaeb) 12

def no313 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xbfabfaaaaaabfefeaefeabbfaafebaebaebaebaebaebaebaeb) 12

def no314 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xbfabfaaaafeabfefeaefeababaaaebaebaebaebaebaebaebaeb) 12

def no315 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xbfabfaaaafeabfefeaefeabababfaebaebaebaebaebaebaebaeb) 12

def no316 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xbfabfaaaafeabfefeaefeabbfaaabaebaebaebaebaebaebaebaeb) 12

def no317 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xbfabfaaaafeabfefeaefeabbfaafebaebaebaebaebaebaebaebaeb) 12

def no318 : LOp :=
  .run [.go [] 0, .lev 18 my16] 12 (bs 46 0x2feafeafeaab) 12

def nl8 : List LOp :=
  [no295, no296, no297, no298, no299, no300, no301, no302, no303, no304, no305, no306, no307, no308, no309, no310, no311, no312, no313, no314, no315, no316, no317, no318,
    no90, no91, no92, no93, no94, no95, no96, no97]

def nk6 : Kind :=
  .fast nl8 nl2 (bs 16 0xbfeb) 2 0 1

def nc12 : Cell :=
  ⟨[], 0, ns39, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns40 np18 [1, 3] ns41 ns42 1 ns43 nk6⟩

def ns44 : List Bool :=
  bs 212 0xbfbfebaaffbfbfeabfefeffaebaafebfefeffaebfafefefebabab

def ns45 : List Bool :=
  bs 170 0x2feffaeabfefeffafebfababfaaabafeffababfeaab

def np19 : List Op :=
  (List.flatten [gs 42, [.lev 22 my17, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 iy2], gs 6, [.ink 2 iy0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 iy1], gs 4, [.go [1,
    2, 3] 3, .go [] 0, .go [] 0, .ink 1 iy15, .go [] 0, .go [] 0, .lev 2 my3], gs 28, [.go [1] 2, .lev 16 my18, .go [] 0, .go [1] 2, .go [] 0]])

def ns46 : List Bool :=
  bs 80 0xbfaabfebaaababbfbfeb

def no319 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl9 : List LOp :=
  [no319]

def no320 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12

def no321 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 46 0x2fffaafffeab) 12

def no322 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12

def no323 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12

def no324 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12

def no325 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12

def no326 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12

def no327 : LOp :=
  .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90 0x2feaafffeabfaeaefeffaeb)

def no328 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 64 0xbfaabfffaafebfeb) 12

def no329 : LOp :=
  .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb)

def no330 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl10 : List LOp :=
  [no320, no321, no322, no323, no324, no325, no326, no327, no328, no329, no330]

def nk7 : Kind :=
  .fast nl9 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc13 : Cell :=
  ⟨[], 0, ns44, [.go [1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0], .turn (bs 58 0x2feffaaffbfabab) ns45 np19 [1] (bs 54
    0x3ffeaafffefeff) (bs 48 0x7c07ff7f07c0) 4 ns46 nk7⟩

def ns47 : List Bool :=
  bs 210 0x2feffaeabfefeffaaffbfbfebaeabfaffbfbfebafebfabafeffab

def ns48 : List Bool :=
  bs 174 0x2feffaeabfefeffaaffbfbfebfeababfbfebaafeffab

def np20 : List Op :=
  (List.flatten [gs 5, [.ink 2 iy20, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy4, .go [] 0, .go [1, 1, 2, 3] 3], gs 6, [.ink 2 iy16], gs 12, [.lev 7 my1], gs 15, [.go []
    1, .lev 9 my13, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.go [1] 3], gs 15])

def ns49 : List Bool :=
  bs 126 0x3ffeabfaaffbfbfaafebaebaebaebaeb

def ns50 : List Bool :=
  bs 120 0x7df7df7df7df7df7ffc1ffc7ffdfff

def ns51 : List Bool :=
  bs 120 0xaaaeabfefeaeaabaebaebaebaebaeb

def no331 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xaaaeabfefeaeafebaebaebaebaebaeb) 12

def no332 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xaaaeabfefefeaaaebaebaebaebaebaeb) 12

def no333 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xaaaeabfefefeabfaebaebaebaebaebaeb) 12

def no334 : LOp :=
  .run [.go [] 0, .lev 13 my19] 12 (bs 10 0x3eb) 13

def nl11 : List LOp :=
  [no331, no332, no333, no334, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk8 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl11 1

def nc14 : Cell :=
  ⟨[], 0, ns47, [.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns48 np20 [1] ns49 ns50 0 ns51 nk8⟩

def ns52 : List Bool :=
  bs 210 0x2feffaeabfefeffaaffbfbfebaeabfaffbfbfebaafffeafebabab

def ns53 : List Bool :=
  bs 190 0x2feffaeabfefeffaaffbfbfebaeabfaffbfbfebafebfbfab

def np21 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 18, [.lev 10 my14], gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1] 0], gs 26, [.lev 15 my6], gs 5, [.go [1, 1, 2,
    3] 3], gs 32, [.lev 20 my15], gs 16, [.lev 9 my3, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .ink 1 iy5], gs 3, [.go [1] 2], gs 4, [.ink 2 iy6], gs 4, [.go [] 1], gs 4,
    [.go [] 1, .ink 2 iy31], gs 9])

def nc15 : Cell :=
  ⟨[1], 0, ns52, (gs 5), .turn (bs 40 0xaaffbfabab) ns53 np21 [1, 3] ns41 ns42 1 ns43 nk6⟩

def ns54 : List Bool :=
  bs 154 0x2feffaeabfefeffaaffbfbfebaeabfaffbfbfeb

def ns55 : List Bool :=
  bs 376 0xaafebfefeaeaeaeffaebaaffbfbfefeaeffaebaaffbfbfebaeabfefeffbfabbfebafffebfaaabaafffaaeaaaeabfab

def ny8 : Key :=
  ⟨nm2, false, ns55, 120⟩

def np22 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy19], gs 5, [.go [1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy26], gs 5, [.ink 1 iy0, .go [] 0, .go [] 0, .lev 2 my3], gs 6, [.go [1] 0],
    gs 3, [.ink 2 iy27], gs 5, [.go [1] 0], gs 18, [.lev 13 my13], gs 4, [.ink 1 iy0], gs 9, [.ink 2 iy16], gs 5, [.ink 2 iy7], gs 8, [.lev 5 my2], gs 24, [.lev 13 my13,
    .lev 1 my3], gs 3, [.ink 1 iy18], gs 10, [.lev 6 my3], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 23])

def ns56 : List Bool :=
  bs 222 0x2bffebfaafebfeabfeaababbfefeafebaebaebaebaebaebaebaebaeb

def ns57 : List Bool :=
  bs 218 0x1f7df7df7df7df7df7df7df7df7dffffc7f7f7ffc7ffc07dfff7fff

def ns58 : List Bool :=
  bs 218 0x2aaaeabfaffaaffaaaeaeffaaaabaebaebaebaebaebaebaebaebaeb

def no335 : LOp :=
  .run [.go [] 0] 12 (bs 222 0x2aaaeabfaffaaffaaaeaeffaaafebaebaebaebaebaebaebaebaebaeb) 12

def no336 : LOp :=
  .run [.go [] 0] 12 (bs 226 0x2aaaeabfaffaaffaaaeaeffbfaaaebaebaebaebaebaebaebaebaebaeb) 12

def no337 : LOp :=
  .run [.go [] 0] 12 (bs 230 0x2aaaeabfaffaaffaaaeaeffbfabfaebaebaebaebaebaebaebaebaebaeb) 12

def no338 : LOp :=
  .run [.go [] 0, .lev 21 my20] 12 (bs 20 0xaafeb) 12

def no339 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xfebabfaeb) 12

def no340 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xfffaaabaeb) 12

def no341 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xfffaafebaeb) 12

def no342 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaaaababaaaebaeb) 9

def no343 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaaaabababfaebaeb) 12

def no344 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebaaaabbfaaabaebaeb) 12

def no345 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebaaaabbfaafebaebaeb) 12

def no346 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebafeaababaaaebaebaeb) 12

def no347 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebafeaabababfaebaebaeb) 12

def no348 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebafeaabbfaaabaebaebaeb) 12

def no349 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebafeaabbfaafebaebaebaeb) 12

def no350 : LOp :=
  .run [.go [] 0, .lev 8 my21] 12 (bs 42 0x2feaafffeab) 10

def nl12 : List LOp :=
  [no335, no336, no337, no338, .run [.go [] 0] 12 (bs 32 0xfebaaaeb) 11, no339, no340, no341, no342, no343, no344, no345, no346, no347, no348, no349, no350, no3, no4,
    no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na4 : SlowC :=
  ⟨ns55, np22, [0, 3], ns56, ns57, 0, ns58, nl12⟩

def ns59 : List Bool :=
  bs 252 0xaafebfefeaeaeaeffaebaaffbfbfefeaeffaebafebfbfaaabbfbfafeaefeaeb

def ny9 : Key :=
  ⟨nm0, false, ns59, 161⟩

def ns60 : List Bool :=
  bs 326 0x2abfefeffbfbfaffaaffaebbfbfebaeabfebbfbfeabfebaaffaefeffaaaeffaebabfaeaafffebaaaab

def ny10 : Key :=
  ⟨nm0, false, ns60, 168⟩

def np23 : List Op :=
  (List.flatten [[.lev 1 my3], gs 3, [.go [1] 0, .ink 2 iy1], gs 5, [.go [1, 1] 0], gs 33, [.go [1, 1, 1, 1] 0, .lev 21 my22], gs 16, [.lev 9 my3, .go [] 0, .ink 1 iy2,
    .go [] 0, .go [1, 1] 0, .lev 3 my3], gs 3, [.ink 1 iy1], gs 7, [.go [1, 1] 0], gs 4, [.ink 2 iy32], gs 19])

def ns61 : List Bool :=
  bs 150 0x2bffffafefefebfeabfefeafebaebaebaebaeb

def ns62 : List Bool :=
  bs 138 0x1f7df7df7df7df7dffffc7ffc07c1ffc1f0

def ns63 : List Bool :=
  bs 154 0x3faefeabbfbfaffaaffaaaabaebaebaebaebaeb

def no351 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faefeabbfbfaffaaffaaafebaebaebaebaebaeb) 12

def no352 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3faefeabbfbfaffaaffbfaaaebaebaebaebaebaeb) 12

def no353 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x3faefeabbfbfaffaaffbfabfaebaebaebaebaebaeb) 12

def no354 : LOp :=
  .run [.go [] 0, .lev 13 my0] 12 (bs 34 0x3faefefeb) 12

def no355 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2feaaffaefeaeb) 10

def no356 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feaaffaefffaeb) 12

def no357 : LOp :=
  .far 0 (bs 51 0x3ef80fefe0f80) [4] (bs 82 0x2feaaffaeaaaffaeffaeb)

def no358 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2fffaafffebfaaeaeffaeb) 12

def no359 : LOp :=
  .far 0 (bs 79 0x3ef8fefe0f83e00fff80) [5] (bs 118 0x3faeaaaaffaeaaaefebfaaeaeffaeb)

def no360 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaefebfaaeaeffaeb) 12

def no361 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faeabfafeaaffaaaefebfaaeaeffaeb) 12

def no362 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faeabfafffaaffaaaefebfaaeaeffaeb) 12

def no363 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x2feaaffaeabffeffaaffaaaefebfaaeaeffaeb) 10

def no364 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x2feaaffaebfaafeffaaffaaaefebfaaeaeffaeb) 12

def no365 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x2feaaffaebfafefeffaaffaaaefebfaaeaeffaeb) 12

def no366 : LOp :=
  .run [.go [] 0, .ink 2 iy33] 12 (bs 56 0xbffeabfffafeab) 12

def nl13 : List LOp :=
  [no351, no352, no353, no354, no355, no356, no357, no358, no359, no360, no361, no362, no363, no364, no365, no366]

def na5 : SlowC :=
  ⟨ns60, np23, [0], ns61, ns62, 2, ns63, nl13⟩

def ns64 : List Bool :=
  bs 306 0x2abfefeffbfbfaffaaffaebbfbfebaeabfebbfbfeabfebaaffaefeffaaaeffaebabfaeaafffeb

def ny11 : Key :=
  ⟨nm0, false, ns64, 155⟩

def nc16 : Cell :=
  ⟨[], 0, (bs 38 0x2bfafeffab), [.go [0] 2, .go [] 0, .go [1] 2], .turn (bs 32 0xaaffbfab) (bs 28 0xfffaaab) [.go [] 0] [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20
    0xaaaeb) nk0⟩

def ns65 : List Bool :=
  bs 76 0xfffaafefeffaaffaaff

def ns66 : List Bool :=
  bs 70 0x1f1fff1fff01ffdfff

def ns67 : List Bool :=
  bs 70 0x2aabbfbfeabfeabfeb

def no367 : LOp :=
  .run [.go [] 0, .ink 1 iy34] 12 (bs 10 0x3eb) 13

def nl14 : List LOp :=
  [no367, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk9 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl14 1

def nc17 : Cell :=
  ⟨[2], 2, (bs 56 0xfebfefefebabab), [.go [1] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0], .turn (bs 40 0xaaffbfabab) (bs 54 0x3faafeabffebab) (List.flatten
    [[.go [] 0, .go [1] 2], gs 3]) [1] ns65 ns66 0 ns67 nk9⟩

def ns68 : List Bool :=
  bs 92 0xfffaafeabfefeffaaffbfab

def ns69 : List Bool :=
  bs 87 0x7f07ff1fff01ffc7ffdfff

def ns70 : List Bool :=
  bs 80 0xaaaeabfefeffaaffbfab

def ns71 : List Bool :=
  bs 66 0x2abfefeffaaffbfab

def nl15 : List LOp :=
  [.run [.go [] 0] 12 (bs 10 0x3eb) 13, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk10 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl15 1

def nc18 : Cell :=
  ⟨[2], 2, (bs 54 0x3faffabafeffab), (List.flatten [[.go [] 0, .go [] 0, .go [1] 3], gs 3]), .cross ns68 [1] ns69 (.go 0) ns70 [] 1000 0 ns71 (bs 14 0x2aab) nk10⟩

def no368 : LOp :=
  .far 0 (bs 27 0x3e3f83e) [1] (bs 34 0x2feabbfeb)

def nl16 : List LOp :=
  [no368]

def nk11 : Kind :=
  .fast [] nl16 (bs 34 0x2feabbfeb) 0 0 1

def nc19 : Cell :=
  ⟨[1], 0, (bs 40 0xfeafebabab), (List.flatten [[.go [] 1], gs 3, [.go [1] 2]]), .turn (bs 40 0xaaffbfabab) (bs 34 0x3faffbfab) [.go [] 0] [1] (bs 32 0xfebfefff) (bs 26
    0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ny12 : Key :=
  ⟨nm2, false, (bs 54 0x3ffeaaaeafebab), 120⟩

def ns72 : List Bool :=
  bs 68 0xffffffbfbfeabfaff

def ns73 : List Bool :=
  bs 62 0x1f01f7ffc07ff000

def ns74 : List Bool :=
  bs 94 0x2fffaaffaeaefeffaafebfeb

def no369 : LOp :=
  .run [.go [] 0, .ink 1 iy35] 12 (bs 48 0xbffeabfebfeb) 12

def nl17 : List LOp :=
  [no369, no183, no184, no185, no186, no187, no188, no189, no190, no191, no192, no193, no194, no195, no196, no197, no198, no199, no200, no201, no202, no203, no204, no205,
    no206, no207, no208, no209, no210, no211, no212, no213, no214, no215, no216, no217, no218, no219, no220, no221, no222, no223, no224, no225, no226, no227, no228,
    no229, no230, no231, no232, no233, no234, no235, no236, no237, no238, no239, no240, no241, no242, no243, no244, no245, no246, no247, no248, no249, no250, no251,
    no252, no253, no254, no255, no256, no257, no258, no259, no260, no261, no262, no263, no264, no265]

def na6 : SlowC :=
  ⟨(bs 54 0x3ffeaaaeafebab), (gs 5), [1], ns72, ns73, 4, ns74, nl17⟩

def no370 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebaafeabfebabaaaabaeb) 9

def nl18 : List LOp :=
  [no369, no183, no184, no185, no186, no187, no188, no189, no190, no191, no192, no193, no194, no195, no196, no197, no198, no199, no200, no201, no202, no370]

def ny13 : Key :=
  ⟨nm0, true, (bs 56 0xfebaafeabfebab), 138⟩

def ns75 : List Bool :=
  bs 220 0xaaaeffaebbfbfeabfebbfbfeabfebbfbfeabfaffaeabfebfafeffab

def ns76 : List Bool :=
  bs 196 0xaaaeffaebbfbfeabfebbfbfeabfebbfbfeabfaffaebffeaab

def np24 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 10, [.lev 6 my2], gs 9, [.go [1, 1, 1, 1, 1, 1] 0, .lev 6 my3], gs 14, [.go [] 1, .ink 2 iy36, .go [] 0]])

def ns77 : List Bool :=
  bs 72 0xfffafeffabfaebbfbf

def ns78 : List Bool :=
  bs 66 0x1f07ff7df7ffffc1f

def ns79 : List Bool :=
  bs 74 0x2feabaaaaaebaefeaeb

def no371 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feabaaaaaebaefffaeb) 12

def no372 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2fefffafeabaabfeffaeb) 12

def no373 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2fefffafeababfafeffaeb) 12

def no374 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2fefffafeababffefeffaeb) 12

def no375 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2fefffafebfabfbfefeffaeb) 12

def no376 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2fefffafebfbfbfbfefeffaeb) 12

def no377 : LOp :=
  .run [.go [] 0, .ink 2 iy15] 12 (bs 54 0x2fefffafffbfab) 12

def no378 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2fefffafffbffeb) 12

def no379 : LOp :=
  .run [.go [] 0, .ink 1 iy18] 12 (bs 64 0xfebaaabfaabfebab) 8

def no380 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebaaabfaabfebfeb) 12

def no381 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaaabffebfaabfeb) 12

def no382 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaaabffebffeabfeb) 12

def no383 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfffafeababfbfeabfeb) 10

def no384 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfffafeabbfbfbfeabfeb) 12

def no385 : LOp :=
  .far 0 (bs 93 0xf8fff80ffefe0f83efe0f80) [4] (bs 124 0xbfaabfebaaabbfafeababbfbfeabfeb)

def no386 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 88 0xbfaabfebaaabbfafeabfeb) 12

def no387 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 70 0x2feaaffaffaaaefeab) 12

def no388 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feaaffaffaaaefefeb) 12

def no389 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaaffaffabfaefeaeb) 12

def no390 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feaaffaffabfaefffaeb) 12

def no391 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaafffeabfbfbfeffaeb) 12

def no392 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaafffebfbfabafeffaeb) 12

def no393 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaafffebfbfabfefeffaeb) 12

def no394 : LOp :=
  .far 0 (bs 87 0x3ef80ffe3ffff83efe0f80) [4] (bs 118 0x2feaaffaeaaaefeabaaabfefeffaeb)

def no395 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feaaffaeaaaefeabafeabfefeffaeb) 12

def no396 : LOp :=
  .run [.go [] 0, .ink 2 iy6] 12 (bs 80 0xbfaabfebaaabbfbffeab) 12

def nl19 : List LOp :=
  [no371, no372, no373, no374, no375, no376, no377, no378, no379, no380, no381, no382, no383, no384, no385, no386, no387, no388, no389, no390, no391, no392, no393, no394,
    no395, no396]

def no397 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaabbfbffefeb) 12

def no398 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfebfeaababaafeaeb) 12

def no399 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfaabfebfeaababaafffaeb) 12

def no400 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfebfeaabfebafeffaeb) 12

def no401 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfebfeaabfebfefeffaeb) 12

def no402 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebfefebfaabfefeffaeb) 12

def no403 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebfefebffeabfefeffaeb) 12

def no404 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfffafefffbfeabfefeffaeb) 12

def no405 : LOp :=
  .far 0 (bs 105 0xfbe03ff8fff80ffff83efe0f80) [4] (bs 136 0xbfaabfebaaabbfaaeabfbfeabfefeffaeb)

def no406 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabfebaaabbfaaebfbfbfeabfefeffaeb) 12

def no407 : LOp :=
  .run [.go [] 0, .ink 2 iy14] 12 (bs 80 0xbfaabfebaaabbfbffeab) 12

def nl20 : List LOp :=
  [no397, no398, no399, no400, no401, no402, no403, no404, no405, no406, no407]

def nk12 : Kind :=
  .fast nl19 nl20 (bs 80 0xbfaabfebaaabbfbffeab) 0 3 1

def nc20 : Cell :=
  ⟨[], 0, ns75, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns76 np24 [1] ns77 ns78 1 ns79 nk12⟩

def ns80 : List Bool :=
  bs 224 0xaaaeffaebbfbfeabfebbfbfeabfebbfbfeabfaffaebfafefefebabab

def ns81 : List Bool :=
  bs 166 0x2afebaabfeaeaaaeaeaeaaaeaeaeaaaffbfabfeaab

def np25 : List Op :=
  (List.flatten [gs 30, [.lev 16 my23], gs 16, [.lev 9 my3], gs 3, [.ink 1 iy5], gs 4, [.ink 1 iy5, .lev 1 my3], gs 16, [.go [] 2, .lev 10 my24, .go [] 0, .go [] 0, .go
    [1] 2, .ink 1 iy2, .go [] 0]])

def nc21 : Cell :=
  ⟨[], 0, ns80, (List.flatten [[.go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1, 1, 1, 1, 1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns81 np25 [1] (bs 26 0x3ffeabf)
    (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns82 : List Bool :=
  bs 222 0x2aabbfebaefeffaaffaefeffaaffaefeffaafebfebafebfabafeffab

def ns83 : List Bool :=
  bs 190 0x2aabbfebaefeffaaffaefeffaaffaefefffefeffaafeffab

def np26 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1, 1, 1] 0], gs 4, [.ink 2 iy28, .lev 1 my3], gs 41, [.go [] 2, .lev 22 my25, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc22 : Cell :=
  ⟨[], 0, ns82, [.go [] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns83 np26 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns84 : List Bool :=
  bs 222 0x2aabbfebaefeffaaffaefeffaaffaefeffaafebfebaafffeafebabab

def ns85 : List Bool :=
  bs 202 0x2aabbfebaefeffaaffaefeffaaffaefeffaafebfebafebfbfab

def np27 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 10, [.lev 6 my2], gs 9, [.go [1, 1, 1, 1, 1, 1] 0, .lev 6 my3], gs 14, [.go [] 1, .ink 2 iy36, .go [] 0]])

def nc23 : Cell :=
  ⟨[1], 0, ns84, (gs 5), .turn (bs 40 0xaaffbfabab) ns85 np27 [1] ns77 ns78 1 ns79 nk12⟩

def ns86 : List Bool :=
  bs 166 0x2aabbfebaefeffaaffaefeffaaffaefeffaafebfeb

def np28 : List Op :=
  (List.flatten [gs 16, [.lev 9 my1, .go [] 0, .go [1] 3], gs 7, [.ink 1 iy4], gs 4, [.ink 1 iy5, .go [] 0, .go [] 0, .ink 1 iy5], gs 7, [.go [] 1, .lev 5 my2, .go [] 0,
    .go [1] 2, .go [] 0, .go [] 0, .go [] 1], gs 4, [.ink 2 iy6, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy7, .go [] 0, .go [1] 2, .go [] 0, .go [] 1, .ink 1 iy0], gs 3])

def na7 : SlowC :=
  ⟨ns1, np28, [1], (bs 36 0xffffefeff), (bs 30 0x1f01ffc0), 2, (bs 46 0x3faeffbfbfeb), nl0⟩

def np29 : List Op :=
  (gs 16)

def ns87 : List Bool :=
  bs 94 0x3fafffebbfafffaefeabbfab

def ny14 : Key :=
  ⟨nm2, false, ns87, 121⟩

def ns88 : List Bool :=
  bs 82 0x2fefebfeabfebfafeffab

def np30 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 2] 2, .lev 6 my3], gs 3])

def ns89 : List Bool :=
  bs 62 0x2fffbfffaaeffaeb

def no408 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaaffaeafebbfaaeffaeb) 9

def no409 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaafffeafeffbfaaeffaeb) 12

def no410 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2feafeaaaaaaebfbfaaeffaeb) 12

def no411 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2feafeaaaaaaffbfbfaaeffaeb) 12

def no412 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2feafeaaabfaaffbfbfaaeffaeb) 12

def no413 : LOp :=
  .run [.go [] 0, .ink 2 iy37] 12 (bs 46 0x2feafeafeaab) 12

def nl21 : List LOp :=
  [no408, no409, no410, no411, no412, no413, no90, no91, no92, no93, no94, no95, no96, no97]

def nk13 : Kind :=
  .fast nl21 nl2 (bs 16 0xbfeb) 1 0 1

def nc24 : Cell :=
  ⟨[], 0, ns88, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 58 0x2fefebfebffeaab) np30 [1] (bs 60 0xfffafeaeffbffeb) (bs 54 0x1f7c7f07df001f) 1 ns89
    nk13⟩

def ns90 : List Bool :=
  bs 86 0x2fefebfebfafefefebabab

def ns91 : List Bool :=
  bs 84 0xfeaaaaaaeaebabbffeaab

def np31 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 11, [.go [] 1, .ink 2 iy38], gs 7, [.ink 1 iy15], gs 9])

def ns92 : List Bool :=
  bs 78 0x3ffefefffbfabfaebaeb

def ns93 : List Bool :=
  bs 72 0x7df7df7dffffc007ff

def ns94 : List Bool :=
  bs 61 0xfbefbefbffff8fe

def nk14 : Kind :=
  .third ⟨bs 24 0xbfeaaa, bs 50 0x2aeffbfabfaeb, bs 49 0xfbefbffff8fe⟩ [] 4

def nc25 : Cell :=
  ⟨[], 0, ns90, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1, 2, 3] 3], gs 5]), .turn2 (bs 58 0x2feffaaffbfabab) ns91 ⟨np31, [1], ns92, ns93, 0, ns94, [0], (bs
    60 0xbfeaaaaebaebaeb)⟩ nk14⟩

def ns95 : List Bool :=
  bs 84 0xbfbfaffafebfabafeffab

def np32 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 2, 3] 3], gs 10, [.ink 2 iy39], gs 4, [.go [1] 2, .ink 1 iy6, .go [] 0, .go [1] 2, .go [] 0]])

def nc26 : Cell :=
  ⟨[], 0, ns95, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) (bs 60 0xbfbfffffefeffab) np32 [1] (bs 54 0x3ffeaafffefeff) (bs 48 0x7c07ff7f07c0) 4 ns46 nk7⟩

def ns96 : List Bool :=
  bs 84 0xbfbfaffaafffeafebabab

def ns97 : List Bool :=
  bs 64 0xbfbfaffafebfbfab

def nc27 : Cell :=
  ⟨[1], 0, ns96, (gs 5), .turn (bs 40 0xaaffbfabab) ns97 (List.flatten [gs 3, [.go [1, 1, 2] 2, .ink 1 iy7], gs 3]) [1] (bs 60 0xfffafeaeffbffeb) (bs 54 0x1f7c7f07df001f)
    1 ns89 nk13⟩

def np33 : List Op :=
  (List.flatten [gs 12, [.ink 2 iy14], gs 42, [.lev 22 my7], gs 10, [.lev 6 my3], gs 17, [.go [1] 0], gs 7, [.go [1, 1, 2] 2, .lev 14 my8], gs 6, [.ink 1 iy15, .go []
    0]])

def na8 : SlowC :=
  ⟨ns21, np33, [1], ns19, (bs 56 0x7c07f01fdf001f), 2, ns20, nl3⟩

def np34 : List Op :=
  (List.flatten [gs 12, [.ink 2 iy14], gs 42])

def nm3 : Mark :=
  ⟨bs 74 0x2abfaffaaffbfbfeaaa, bs 78 0x2abfaffaaffbfbfeaabf, bs 76 0xaafebfeabfefeffbfaa, bs 80 0xaafebfeabfefeffbfabf⟩

def ns98 : List Bool :=
  bs 120 0xbfbfaffaefeffaebafeafeffffeaab

def ny15 : Key :=
  ⟨nm3, false, ns98, 132⟩

def ns99 : List Bool :=
  bs 118 0x2feffaaffbfbfebaeabfebfafeffab

def ns100 : List Bool :=
  bs 94 0x2feffaaffbfbfebaebffeaab

def np35 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1, 2] 2], gs 26, [.lev 15 my6], gs 5, [.go [] 2], gs 19, [.go [1] 2], gs 12, [.lev 20 my15], gs 4, [.ink
    2 iy7], gs 3, [.go [] 1, .go [] 0, .go [] 0, .ink 2 iy7], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc28 : Cell :=
  ⟨[], 0, ns99, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns100 np35 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns101 : List Bool :=
  bs 122 0x2feffaaffbfbfebaebfafefefebabab

def ns102 : List Bool :=
  bs 92 0xbfbfebfafeaeafffbffeaab

def np36 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 5, [.go [1, 2] 2], gs 31])

def ns103 : List Bool :=
  bs 234 0x3ffebffffafffafebfbfbfefeaefeabfaebaebaebaebaebaebaebaebaeb

def ns104 : List Bool :=
  bs 228 0x7df7df7df7df7df7df7df7df7df7dfff7f07ff01ffc1f07c007c0001f

def ns105 : List Bool :=
  bs 225 0xfbefbefbefbefbefbefbefbefbefbffefe0ffe03ff83e0f800f83f80

def ns106 : List Bool :=
  bs 264 0xfebaafeabfffaaeffaabfaaefeffbfababaaaebaebaebaebaebaebaebaebaebaeb

def no414 : LOp :=
  .run [.go [] 0] 12 (bs 268 0xfebaafeabfffaaeffaabfaaefeffbfabababfaebaebaebaebaebaebaebaebaebaeb) 12

def no415 : LOp :=
  .run [.go [] 0] 12 (bs 272 0xfebaafeabfffaaeffaabfaaefeffbfabbfaaabaebaebaebaebaebaebaebaebaebaeb) 12

def no416 : LOp :=
  .run [.go [] 0] 12 (bs 276 0xfebaafeabfffaaeffaabfaaefeffbfabbfaafebaebaebaebaebaebaebaebaebaebaeb) 12

def no417 : LOp :=
  .run [.go [] 0, .lev 22 my15] 12 (bs 98 0x3faeabfaafffeabbfeaafefeb) 12

def no418 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faeabfaafffeabbfeafefeaeb) 12

def no419 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faeabfaafffeabbfeafefffaeb) 12

def no420 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feaaffaeafffaaefeabbfefeaeffaeb) 10

def no421 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feafeaaaaaaeaaaefeabbfefeaeffaeb) 12

def no422 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feafeaaaaaaffaaaefeabbfefeaeffaeb) 12

def no423 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x2feafeaaabfaaffaaaefeabbfefeaeffaeb) 12

def no424 : LOp :=
  .run [.go [] 0, .ink 2 iy40] 12 (bs 46 0x2feafeafeaab) 12

def nl22 : List LOp :=
  [no414, no415, no416, no417, no418, no419, no420, no421, no422, no423, no424, no90, no91, no92, no93, no94, no95, no96, no97]

def nk15 : Kind :=
  .fast nl22 nl2 (bs 16 0xbfeb) 2 0 1

def nc29 : Cell :=
  ⟨[], 0, ns101, (List.flatten [[.go [1, 1] 0], gs 8]), .turn2 (bs 58 0x2feffaaffbfabab) ns102 ⟨np36, [1], ns103, ns104, 1, ns105, [5], ns106⟩ nk15⟩

def ns107 : List Bool :=
  bs 120 0xbfbfeabfefeffaebafebfabafeffab

def ns108 : List Bool :=
  bs 92 0xbfbfebfafeaeafefefeffab

def np37 : List Op :=
  (List.flatten [gs 7, [.go [1, 2] 2, .ink 2 iy16], gs 3, [.ink 1 iy1], gs 8, [.lev 5 my2], gs 5])

def ns109 : List Bool :=
  bs 72 0xfebfefffaafeabfaeb

def ns110 : List Bool :=
  bs 66 0x1f7df7ffdfff1fc1f

def ns111 : List Bool :=
  bs 74 0x2feabbfeaabaaaebaeb

def nk16 : Kind :=
  .third ⟨bs 50 0x2feabbfeaabaa, bs 76 0xabbfaaeffaafeabfaeb, bs 75 0x3efbefffbffe3f83efe⟩ [] 2

def nc30 : Cell :=
  ⟨[], 0, ns107, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns108 np37 [1] ns109 ns110 1 ns111 nk16⟩

def ns112 : List Bool :=
  bs 120 0xbfbfeabfefeffaebaafffeafebabab

def ns113 : List Bool :=
  bs 100 0xbfbfeabfefeffaebafebfbfab

def np38 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7, .go [] 0, .go [1, 1, 2] 2], gs 26, [.lev 15 my6], gs 5, [.go [] 2], gs 19, [.go [1] 2], gs 12, [.lev 20 my15], gs 4, [.ink
    2 iy7], gs 3, [.go [] 1, .go [] 0, .go [] 0, .ink 2 iy7], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc31 : Cell :=
  ⟨[1], 0, ns112, (gs 5), .turn (bs 40 0xaaffbfabab) ns113 np38 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns114 : List Bool :=
  bs 64 0xbfbfeabfefeffaeb

def np39 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy7], gs 4, [.ink 1 iy6, .go [] 0, .go [1] 0], gs 8, [.lev 6 my3, .go [] 0, .go [1] 0], gs 4, [.ink 2 iy19], gs 16, [.lev 9 my1], gs 10,
    [.lev 6 my3, .go [] 0, .go [] 0, .lev 2 my3, .go [1, 0] 2, .go [] 0, .go [1] 2, .ink 1 iy0, .go [] 0, .go [] 0]])

def na9 : SlowC :=
  ⟨ns25, np39, [1], (bs 38 0x3ffebfaaff), (bs 32 0x7c7ffc1f), 1, (bs 40 0xbfaaeabfeb), nl6⟩

def np40 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy7], gs 4, [.ink 1 iy6, .go [] 0, .go [1] 0], gs 8])

def ns115 : List Bool :=
  bs 126 0x2abfaffbfbfebaeaabbfebfebfbffeab

def ny16 : Key :=
  ⟨nm0, false, ns115, 134⟩

def ns116 : List Bool :=
  bs 126 0x2abfefeffaefeaeffaeabfebfafeffab

def ns117 : List Bool :=
  bs 102 0x2abfefeffaefeaeffaebffeaab

def np41 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 9])

def ns118 : List Bool :=
  bs 118 0x2abfefeffaeffffffaafeabfaebaeb

def ns119 : List Bool :=
  bs 118 0x1f7df7df7ffdfff1fdf1fff07f07ff

def ns120 : List Bool :=
  bs 118 0x2fffaeaeabfebbfeaabaaaebaebaeb

def no425 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2fffaeaeabfebbfeaababfaebaebaeb) 12

def no426 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2fffaeaeabfebbfeabfaaabaebaebaeb) 12

def no427 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2fffaeaeabfebbfeabfaafebaebaebaeb) 12

def no428 : LOp :=
  .far 0 (bs 123 0x3efbefbefbefffbffe3fbf83ef80f80) [4] (bs 154 0x2feaaffaeaafffeababbfeaabaaaebaebaebaeb)

def no429 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x2feaaffaeaafffeababbfeaababfaebaebaebaeb) 12

def no430 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x2feaaffaeaafffeababbfeabfaaabaebaebaebaeb) 12

def no431 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x2feaaffaeaafffeababbfeabfaafebaebaebaebaeb) 12

def no432 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x2fffafeafeaaaefeababbfeaabaaaebaebaebaebaeb) 12

def no433 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x2fffafeafeaaaefeababbfeaababfaebaebaebaebaeb) 12

def no434 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x2fffafeafeaaaefeababbfeabfaaabaebaebaebaebaeb) 12

def no435 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x2fffafeafeaaaefeababbfeabfaafebaebaebaebaebaeb) 12

def no436 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x2fffafeafffaaaefeababbfeaabaaaebaebaebaebaebaeb) 12

def no437 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x2fffafeafffaaaefeababbfeaababfaebaebaebaebaebaeb) 12

def no438 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x2fffafeafffaaaefeababbfeabfaaabaebaebaebaebaebaeb) 12

def no439 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x2fffafeafffaaaefeababbfeabfaafebaebaebaebaebaebaeb) 12

def no440 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x2ffffeaafeffaaaefeababbfeaabaaaebaebaebaebaebaebaeb) 12

def no441 : LOp :=
  .run [.go [] 0] 12 (bs 206 0x2ffffeaafeffaaaefeababbfeaababfaebaebaebaebaebaebaeb) 12

def no442 : LOp :=
  .run [.go [] 0] 12 (bs 210 0x2ffffeaafeffaaaefeababbfeabfaaabaebaebaebaebaebaebaeb) 12

def no443 : LOp :=
  .run [.go [] 0] 12 (bs 214 0x2ffffeaafeffaaaefeababbfeabfaafebaebaebaebaebaebaebaeb) 12

def no444 : LOp :=
  .run [.go [] 0] 12 (bs 218 0x2ffffeafefeffaaaefeababbfeaabaaaebaebaebaebaebaebaebaeb) 12

def no445 : LOp :=
  .run [.go [] 0] 12 (bs 222 0x2ffffeafefeffaaaefeababbfeaababfaebaebaebaebaebaebaebaeb) 12

def no446 : LOp :=
  .run [.go [] 0] 12 (bs 226 0x2ffffeafefeffaaaefeababbfeabfaaabaebaebaebaebaebaebaebaeb) 12

def no447 : LOp :=
  .run [.go [] 0] 12 (bs 230 0x2ffffeafefeffaaaefeababbfeabfaafebaebaebaebaebaebaebaebaeb) 12

def no448 : LOp :=
  .run [.go [] 0, .lev 18 my26] 12 (bs 44 0xfebaaaaaaab) 11

def no449 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfebaaaaaafeb) 12

def no450 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfebaaabfaaaeb) 12

def no451 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebaaabfabfaeb) 12

def no452 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebaabfaaaabaeb) 12

def no453 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebaabfaaafebaeb) 12

def no454 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebaabfbfaaaebaeb) 12

def no455 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaabfbfabfaebaeb) 12

def no456 : LOp :=
  .run [.go [] 0, .lev 5 my3] 12 (bs 32 0xfebfeaab) 12

def no457 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xfebfeafeb) 12

def no458 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xfffaaaaaeb) 12

def no459 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xfffaaabfaeb) 12

def no460 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfffafeaabaeb) 12

def no461 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfffafeafebaeb) 12

def no462 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xffffeaaaaebaeb) 12

def no463 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xffffeaabfaebaeb) 12

def no464 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xffffefeaabaebaeb) 12

def no465 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xffffefeafebaebaeb) 12

def no466 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebaaafebbfeaaaaebaebaeb) 9

def no467 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebaaafebbfeaabfaebaebaeb) 12

def no468 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaafebbfefeaabaebaebaeb) 12

def no469 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaafebbfefeafebaebaebaeb) 12

def no470 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebbfafeffbfeaaaaebaebaebaeb) 12

def no471 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebbfafeffbfeaabfaebaebaebaeb) 12

def no472 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebbfafeffbfefeaabaebaebaebaeb) 12

def no473 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebbfafeffbfefeafebaebaebaebaeb) 12

def no474 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaaaababbfaaebfbfeaaaaebaebaebaebaeb) 9

def no475 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaaaababbfaaebfbfeaabfaebaebaebaebaeb) 12

def no476 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaaaababbfaaebfbfefeaabaebaebaebaebaeb) 12

def no477 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebaaaababbfaaebfbfefeafebaebaebaebaebaeb) 12

def no478 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaaaababbfaaffbfbfeaaaaebaebaebaebaebaeb) 12

def no479 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaffbfbfeaabfaebaebaebaebaebaeb) 12

def no480 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaaaababbfaaffbfbfefeaabaebaebaebaebaebaeb) 12

def no481 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaaaababbfaaffbfbfefeafebaebaebaebaebaebaeb) 12

def no482 : LOp :=
  .run [.go [] 0, .lev 14 my27] 12 (bs 52 0xfebafeaababab) 12

def no483 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebafeaababfeb) 12

def no484 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebafeabfaabfeb) 12

def no485 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebafeabffeabfeb) 12

def no486 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfffaaebfbfeabfeb) 10

def no487 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfffaaffbfbfeabfeb) 12

def no488 : LOp :=
  .far 0 (bs 81 0xf8fff80ffe3ffefe0f80) [4] (bs 112 0xbfaabfebaaababaaffbfbfeabfeb)

def no489 : LOp :=
  .run [.go [] 0, .ink 1 iy41] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl23 : List LOp :=
  [no425, no426, no427, no428, no429, no430, no431, no432, no433, no434, no435, no436, no437, no438, no439, no440, no441, no442, no443, no444, no445, no446, no447, no448,
    no449, no450, no451, no452, no453, no454, no455, no456, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470, no471,
    no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk17 : Kind :=
  .fast nl23 nl10 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def nc32 : Cell :=
  ⟨[], 0, ns116, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns117 np41 [1, 0, 3, 3] ns118 ns119 0 ns120 nk17⟩

def ns121 : List Bool :=
  bs 130 0x2abfefeffaefeaeffaebfafefefebabab

def ns122 : List Bool :=
  bs 112 0xfeaaaaaaffabffeababababfeaab

def np42 : List Op :=
  (List.flatten [gs 22, [.lev 12 my28], gs 4, [.ink 2 iy7], gs 4, [.lev 3 my29], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc33 : Cell :=
  ⟨[], 0, ns121, (List.flatten [[.go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [0, 3] 3], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns122 np42 [1] (bs 26 0x3ffeabf) (bs 20
    0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns123 : List Bool :=
  bs 128 0xaaffbfbfebbfabbfebafebfabafeffab

def ns124 : List Bool :=
  bs 112 0xfeaaaaaaeaaaababbfebaafeffab

def ns125 : List Bool :=
  bs 68 0xfffaafeabfefeaeff

def ns126 : List Bool :=
  bs 62 0x1f1fc1ffc7ffdfff

def ns127 : List Bool :=
  bs 62 0x2aabaaffbfabbfeb

def no490 : LOp :=
  .run [.go [] 0, .ink 1 iy11] 12 (bs 10 0x3eb) 13

def nl24 : List LOp :=
  [no490, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk18 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl24 1

def nc34 : Cell :=
  ⟨[], 0, ns123, [.go [] 0, .go [] 0, .go [1, 1, 1, 0, 3] 3], .turn (bs 32 0xaaffbfab) ns124 (List.flatten [gs 5, [.ink 2 iy20, .go [] 0, .ink 1 iy1], gs 4]) [1] ns125
    ns126 0 ns127 nk18⟩

def ns128 : List Bool :=
  bs 128 0xaaffbfbfebbfabbfebaafffeafebabab

def ns129 : List Bool :=
  bs 108 0xaaffbfbfebbfabbfebafebfbfab

def np43 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 9])

def nc35 : Cell :=
  ⟨[1], 0, ns128, (gs 5), .turn (bs 40 0xaaffbfabab) ns129 np43 [1, 0, 3, 3] ns118 ns119 0 ns120 nk17⟩

def ns130 : List Bool :=
  bs 72 0xaaffbfbfebbfabbfeb

def np44 : List Op :=
  (List.flatten [gs 6, [.go [1, 1, 1, 1, 1] 0], gs 3, [.ink 2 iy27], gs 24, [.lev 13 my13], gs 4, [.ink 1 iy0], gs 7, [.go [1, 2, 3] 2, .ink 2 iy28], gs 8, [.lev 5 my3],
    gs 6, [.lev 4 my3], gs 3, [.ink 1 iy1], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15], gs 5, [.go [] 1, .ink 2 iy0], gs 8, [.go [] 1], gs 6, [.go [] 1,
    .ink 2 iy29], gs 19, [.go [1] 2, .lev 11 my1], gs 3, [.go [] 1], gs 6, [.ink 2 iy15], gs 3])

def na10 : SlowC :=
  ⟨ns38, np44, [1], ns36, (bs 58 0x1f7c07f1ffffc1f), 1, ns37, nl7⟩

def np45 : List Op :=
  (List.flatten [gs 6, [.go [1, 1, 1, 1, 1] 0], gs 3, [.ink 2 iy27], gs 24])

def nm4 : Mark :=
  ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def ns131 : List Bool :=
  bs 192 0xbfabbfebfeabababafeaebffebaaaafffebfafefebaabfab

def ny17 : Key :=
  ⟨nm4, false, ns131, 130⟩

def ns132 : List Bool :=
  bs 94 0x2feffbfabbfebaebfafeffab

def ns133 : List Bool :=
  bs 66 0x2feffbffebabfaaab

def np46 : List Op :=
  (List.flatten [gs 9, [.go [2] 2], gs 3, [.go [] 1], gs 20, [.lev 18 my30, .go [] 0, .go [] 0, .ink 1 iy18], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc36 : Cell :=
  ⟨[], 0, ns132, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns133 np46 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns134 : List Bool :=
  bs 94 0x2feffbffebaabfefefebabab

def ns135 : List Bool :=
  bs 92 0xfebffffefebbfaaabffebab

def np47 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy10], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy42], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc37 : Cell :=
  ⟨[1], 0, ns134, (List.flatten [gs 3, [.go [2] 2, .go [] 0, .go [] 0]]), .turn (bs 40 0xaaffbfabab) ns135 np47 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb)
    nk0⟩

def ns136 : List Bool :=
  bs 92 0xbfbfefffaeaaffabafeffab

def ns137 : List Bool :=
  bs 84 0xbfbfeabfefeffaaffbfab

def ns138 : List Bool :=
  bs 64 0xfeaaaaafeaaaebab

def np48 : List Op :=
  (List.flatten [gs 7, [.ink 1 iy34], gs 3, [.go [1] 2, .lev 3 my3, .go [] 0]])

def nc38 : Cell :=
  ⟨[1], 0, ns136, (List.flatten [[.go [] 0, .go [] 0, .go [2] 2], gs 5, [.go [] 1]]), .turn ns137 ns138 np48 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns139 : List Bool :=
  bs 96 0xbfbfefeaeffaebfeafebabab

def ns140 : List Bool :=
  bs 72 0xbfbfefffaeaaffbfab

def np49 : List Op :=
  (List.flatten [gs 3, [.go [2] 2, .go [] 1], gs 5, [.ink 1 iy43, .go [] 0, .go [] 0, .ink 1 iy18], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc39 : Cell :=
  ⟨[1], 0, ns139, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) ns140 np49 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def np50 : List Op :=
  (List.flatten [gs 6, [.go [1] 0], gs 3, [.ink 2 iy27], gs 5, [.go [1] 0], gs 18, [.lev 13 my13], gs 4, [.ink 1 iy0], gs 9, [.ink 2 iy16], gs 5, [.ink 2 iy7], gs 8,
    [.lev 5 my2], gs 24, [.lev 13 my13, .lev 1 my3], gs 3, [.ink 1 iy18], gs 10, [.lev 6 my3], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 23])

def na11 : SlowC :=
  ⟨ns59, np50, [0, 3], ns56, ns57, 0, ns58, nl12⟩

def np51 : List Op :=
  (List.flatten [gs 6, [.go [1] 0], gs 3, [.ink 2 iy27], gs 5, [.go [1] 0], gs 18])

def ns141 : List Bool :=
  bs 214 0x2abfaffbfabababbfebaeabfefeffbffebabfaafffafefebaabfab

def ny18 : Key :=
  ⟨nm4, false, ns141, 168⟩

def np52 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 2 iy1], gs 5, [.go [1, 1] 0], gs 33, [.go [1, 1, 1, 1] 0, .lev 21 my22], gs 16, [.lev 9 my3, .go [] 0, .ink 1 iy2, .go [] 0, .go
    [1, 1] 0, .lev 3 my3], gs 3, [.ink 1 iy1], gs 7, [.go [1, 1] 0], gs 4, [.ink 2 iy32], gs 19])

def na12 : SlowC :=
  ⟨ns64, np52, [0], ns61, ns62, 2, ns63, nl13⟩

def np53 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 2 iy1], gs 5, [.go [1, 1] 0], gs 33, [.go [1, 1, 1, 1] 0]])

def nm5 : Mark :=
  ⟨bs 114 0x2aababababbfeabfefeaefebfeaaa, bs 118 0x2aababababbfeabfefeaefebfeaabf, bs 116 0xaaaeaeaeaeffaaffbfabbfaffbfaa, bs 120 0xaaaeaeaeaeffaaffbfabbfaffbfabf⟩

def ns142 : List Bool :=
  bs 186 0x2abfefeffbfbfaffaaffaebbfbfebfeababfebaaaebaaab

def ny19 : Key :=
  ⟨nm5, false, ns142, 138⟩

def ns143 : List Bool :=
  bs 66 0x2abfebaebfafeffab

def nc40 : Cell :=
  ⟨[], 0, ns143, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) (bs 38 0x2bfabfaaab) (List.flatten [gs 9, [.go [1] 2, .lev 6 my2, .go [] 0]]) [1] (bs 26
    0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns144 : List Bool :=
  bs 66 0x2bfaabfefefebabab

def ns145 : List Bool :=
  bs 78 0x2bffebfafffaffbfabab

def ns146 : List Bool :=
  bs 75 0x7f7f07ff01f001f7fff

def ns147 : List Bool :=
  bs 68 0xfebfbfeaaffbfabab

def ns148 : List Bool :=
  bs 72 0xfebfbfffaaffbfabab

def ns149 : List Bool :=
  bs 84 0xbfaabffebabaaffbfabab

def no491 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xbfaabffebfeb) 12

def no492 : LOp :=
  .far 0 (bs 41 0xf8fffe0f80) [4] (bs 72 0xbfaabfebaaabaabfeb)

def no493 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfaabfebaaabfeabfeb) 12

def no494 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebafeabfeabfeb) 12

def no495 : LOp :=
  .run [.go [] 0, .ink 1 iy10] 12 (bs 46 0x2fffaafffeab) 12

def nl25 : List LOp :=
  [no491, no492, no493, no494, no495]

def nl26 : List LOp :=
  [no322, no323, no324, no325, no326, no327, no328, no329, no330, no320, no321]

def nk19 : Kind :=
  .fast nl25 nl26 (bs 46 0x2fffaafffeab) 0 6 2

def nc41 : Cell :=
  ⟨[1], 0, ns144, (gs 3), .cross ns145 [0, 3] ns146 (.go 0) ns147 [.q 14 ns148 14, .q 14 ns149 13] 999 0 (bs 40 0xaaffbfabab) (bs 44 0xbfaabffebab) nk19⟩

def ns150 : List Bool :=
  bs 64 0xafeaaffabafeffab

def ns151 : List Bool :=
  bs 72 0xafeaafffffaaffbfab

def ns152 : List Bool :=
  bs 69 0x1fc1ffc7ffc07f7fff

def ns153 : List Bool :=
  bs 62 0x2abfaeffaaffbfab

def ns154 : List Bool :=
  bs 74 0x3faebfbfeffaaffbfab

def ns155 : List Bool :=
  bs 94 0x2feaafffeabafeffaaffbfab

def ns156 : List Bool :=
  bs 98 0x2feaafffeabfefeffaaffbfab

def ns157 : List Bool :=
  bs 98 0x3f83ff8fff80ffe3ffefe0f80

def ns158 : List Bool :=
  bs 122 0x2feaaffaeaaaeaeabfefeffaaffbfab

def no496 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl27 : List LOp :=
  [no496]

def nk20 : Kind :=
  .fast nl27 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc42 : Cell :=
  ⟨[1], 0, ns150, [.go [] 0, .go [] 0], .cross ns151 [0, 3] ns152 (.go 0) ns153 [.q 14 ns154 13, .q 14 ns155 12, .q 14 ns156 14, .f 0 ns157 4 ns158] 994 1 ns71 (bs 56
    0xbfaabfebaaabab) nk20⟩

def ns159 : List Bool :=
  bs 68 0xaaffaebfeafebabab

def nc43 : Cell :=
  ⟨[1], 0, ns159, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) (bs 44 0xafeaaffbfab) (List.flatten [gs 3, [.go [1] 2, .ink 1 iy44, .go [] 0]]) [1] (bs
    26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def na13 : SlowC :=
  ⟨([]), [], [], ([]), ([]), 0, ([]), []⟩

def nl28 : List LOp :=
  [no204, no205, no206, no207, no208, no209, no210, no211, no212, no213, no214, no215, no216, no217, no218, no219, no220, no221, no222, no223, no224, no225, no226, no227,
    no228, no229, no230, no231, no232, no233, no234, no235, no236, no237, no238, no239, no240, no241, no242, no243, no244, no245, no246, no247, no248, no249, no250,
    no251, no252, no253, no254, no255, no256, no257, no258, no259, no260, no261, no262, no263, no264, no265]

def no497 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebbfeabfffbfaeaaaaebaebaebaeb) 12

def nl29 : List LOp :=
  [no204, no205, no206, no207, no208, no209, no210, no211, no212, no213, no214, no215, no216, no217, no218, no219, no220, no221, no222, no223, no497]

def ny20 : Key :=
  ⟨nm0, true, (bs 58 0x3faeffaafffefeb), 129⟩

def ns160 : List Bool :=
  bs 78 0x2feffaaffaebfafeffab

def np54 : List Op :=
  (List.flatten [gs 8, [.go [1] 3, .ink 2 iy6], gs 9, [.ink 2 iy15, .go [] 0, .go [1] 2, .ink 1 iy18]])

def nc44 : Cell :=
  ⟨[], 0, ns160, [.go [1] 0, .go [] 0, .go [1, 1, 2] 2], .turn (bs 32 0xaaffbfab) (bs 60 0xfebfeaeaaaefeab) np54 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34
    0x2feabbfeb) nk11⟩

def ns161 : List Bool :=
  bs 88 0xfebfeaeaaaeaefefebabab

def ns162 : List Bool :=
  bs 62 0x3faffffffeaaaaab

def np55 : List Op :=
  (List.flatten [gs 7, [.go [1] 3, .lev 5 my3], gs 9, [.ink 2 iy15, .go [] 0, .go [1] 2, .ink 1 iy18]])

def nc45 : Cell :=
  ⟨[1, 1, 2], 2, ns161, (gs 8), .turn (bs 58 0x2feffaaffbfabab) ns162 np55 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns163 : List Bool :=
  bs 86 0x3faffabaaabababafeffab

def ns164 : List Bool :=
  bs 66 0x3faffababfaaaabab

def ns165 : List Bool :=
  bs 78 0x3faffbffeabfaafebaeb

def ns166 : List Bool :=
  bs 72 0x7df7df7ffdfff1fc1f

def ns167 : List Bool :=
  bs 80 0xbfaaeffaaaeaabaebaeb

def nk21 : Kind :=
  .third ⟨bs 50 0x2feabbfeaabaa, bs 76 0xabbfaaeffaafeabfaeb, bs 75 0x3efbefffbffe3f83efe⟩ [] 3

def nc46 : Cell :=
  ⟨[1, 1, 2], 2, ns163, (gs 3), .turn (bs 32 0xaaffbfab) ns164 (List.flatten [gs 3, [.ink 1 iy1], gs 7]) [1] ns165 ns166 1 ns167 nk21⟩

def ns168 : List Bool :=
  bs 80 0xbfbfeabfebfeafebabab

def ns169 : List Bool :=
  bs 66 0x3faffabaaababbfab

def ns170 : List Bool :=
  bs 76 0xfebfefffbfbfaaeaeff

def ns171 : List Bool :=
  bs 70 0x1f1fdfc1f07ff1fc1f

def ns172 : List Bool :=
  bs 78 0x2feabbfefefeababbfeb

def no498 : LOp :=
  .far 0 (bs 71 0x3e3fbf83e0ffe3f83e) [1] (bs 78 0x2feabbfefefeababbfeb)

def nl30 : List LOp :=
  [no498]

def nk22 : Kind :=
  .fast [] nl30 (bs 78 0x2feabbfefefeababbfeb) 0 0 1

def nc47 : Cell :=
  ⟨[1], 0, ns168, (List.flatten [gs 4, [.go [1, 1, 2] 2]]), .turn (bs 40 0xaaffbfabab) ns169 (gs 4) [1] ns170 ns171 1 ns172 nk22⟩

def np56 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 3], gs 7, [.ink 1 iy4], gs 4, [.ink 1 iy5, .go [] 0, .go [] 0, .ink 1 iy5], gs 7, [.go [] 1, .lev 5 my2, .go [] 0, .go [1] 2, .go []
    0, .go [] 0, .go [] 1], gs 4, [.ink 2 iy6, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy7, .go [] 0, .go [1] 2, .go [] 0, .go [] 1, .ink 1 iy0], gs 3])

def na14 : SlowC :=
  ⟨ns87, np56, [1], (bs 36 0xffffefeff), (bs 30 0x1f01ffc0), 2, (bs 46 0x3faeffbfbfeb), nl0⟩

def np57 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 3], gs 7, [.ink 1 iy4], gs 4, [.ink 1 iy5, .go [] 0, .go [] 0, .ink 1 iy5], gs 7, [.go [] 1]])

def nm6 : Mark :=
  ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩

def ny21 : Key :=
  ⟨nm6, false, (bs 34 0x3fafefeab), 120⟩

def ns173 : List Bool :=
  bs 174 0x2fefebfebbfbfaffaefefebfefeffaeabfebfafeffab

def ns174 : List Bool :=
  bs 150 0x2fefebfebbfbfaffaefefebfefeffaebffeaab

def np58 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 9, [.go [1, 1, 1, 1, 2] 2], gs 8, [.lev 10 my14], gs 25, [.go [] 1, .lev 14 my31, .go [] 0, .go [1] 2], gs 3, [.go []
    1], gs 3, [.go [] 1], gs 4, [.go [] 2, .ink 1 iy45], gs 4])

def no499 : LOp :=
  .run [.go [] 0, .ink 1 iy10] 12 (bs 10 0x3eb) 13

def nl31 : List LOp :=
  [no499, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk23 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl31 1

def nc48 : Cell :=
  ⟨[], 0, ns173, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns174 np58 [1] (bs 58 0x3ffeabfaaffaaff) (bs 52 0x7c7ffc7ffdfff) 0 (bs 52 0xaaaeabfeabfeb)
    nk23⟩

def ns175 : List Bool :=
  bs 178 0x2fefebfebbfbfaffaefefebfefeffaebfafefefebabab

def ns176 : List Bool :=
  bs 142 0x3faffabbfeaffaefeaababafeffababfeaab

def np59 : List Op :=
  (List.flatten [gs 33, [.go [1] 3], gs 19])

def ns177 : List Bool :=
  bs 362 0x3ffffbfbfefeffbfefeababbfefefebfeabfefeaeaeaeffbfabfaebaebaebaebaebaebaebaebaebaebaebaebaeb

def ns178 : List Bool :=
  bs 356 0x7df7df7df7df7df7df7df7df7df7df7df7df7df7dffffc7f7f7f07ff1fff01f07ff1fdfc1f07ffc07ff01ffc0

def ns179 : List Bool :=
  bs 372 0xfebbfefeffbfbfebfbfaaeaeffbfbfaffaaffbfabababbfeaaaaebaebaebaebaebaebaebaebaebaebaebaebaebaeb

def no500 : LOp :=
  .run [.go [] 0] 12 (bs 376 0xfebbfefeffbfbfebfbfaaeaeffbfbfaffaaffbfabababbfeaabfaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no501 : LOp :=
  .run [.go [] 0] 12 (bs 380 0xfebbfefeffbfbfebfbfaaeaeffbfbfaffaaffbfabababbfefeaabaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no502 : LOp :=
  .run [.go [] 0] 12 (bs 384 0xfebbfefeffbfbfebfbfaaeaeffbfbfaffaaffbfabababbfefeafebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no503 : LOp :=
  .run [.go [] 0] 12 (bs 388 0xfebbfefeffbfbfffbfbfaaeaeffbfbfaffaaffbfabababbfeaaaaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no504 : LOp :=
  .run [.go [] 0] 12 (bs 392 0xfebbfefeffbfbfffbfbfaaeaeffbfbfaffaaffbfabababbfeaabfaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no505 : LOp :=
  .run [.go [] 0] 12 (bs 396 0xfebbfefeffbfbfffbfbfaaeaeffbfbfaffaaffbfabababbfefeaabaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no506 : LOp :=
  .run [.go [] 0] 12 (bs 400 0xfebbfefeffbfbfffbfbfaaeaeffbfbfaffaaffbfabababbfefeafebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no507 : LOp :=
  .run [.go [] 0, .lev 32 my32] 12 (bs 92 0xfebaaaabfebafeaebffebab) 9

def no508 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebaaaabfebafeaebffebfeb) 12

def no509 : LOp :=
  .far 2 (bs 105 0xf8fffe03f8fe3fbffefefe0f80) [4] (bs 136 0xbfaabfebaaababababfaebfbfeffaabfeb)

def no510 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabfebaaababababfaebfbfefffeabfeb) 12

def no511 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 122 0x2feaaffaeaaaeaefeaaaffbffefebab) 12

def no512 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feaaffaeaaaeaefeaaaffbffefebfeb) 12

def no513 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feaaffaeaaaeaefebfaaffaafefebfeb) 12

def no514 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feaaffaeaaaeaefebfaaffafefefebfeb) 12

def no515 : LOp :=
  .run [.go [] 0, .ink 1 iy5] 12 (bs 104 0xbfaabfebfeaababbfaaebfaaab) 12

def no516 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebfeaababbfaaebfaafeb) 12

def no517 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfebfeaababbfbffeabaaaeb) 12

def no518 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfaabfebfeaababbfbffeababfaeb) 12

def no519 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfebfeaababbfbffebfaaabaeb) 12

def no520 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfaabfebfeaababbfbffebfaafebaeb) 12

def no521 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfaabfffafefeababfebaaabaaaebaeb) 12

def no522 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbfaabfffafefeababfebaaababfaebaeb) 12

def no523 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbfaabfffafefeababfebaabfaaabaebaeb) 12

def no524 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabfffafefeababfebaabfaafebaebaeb) 12

def no525 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfaabfffafefeababfebfeaabaaaebaebaeb) 12

def no526 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbfaabfffafefeababfebfeaababfaebaebaeb) 12

def no527 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xbfaabfffafefeababfebfeabfaaabaebaebaeb) 12

def no528 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbfaabfffafefeababfebfeabfaafebaebaebaeb) 12

def no529 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbfaabfffafefebfabfaabfeaabaaaebaebaebaeb) 12

def no530 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xbfaabfffafefebfabfaabfeaababfaebaebaebaeb) 12

def no531 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xbfaabfffafefebfabfaabfeabfaaabaebaebaebaeb) 12

def no532 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xbfaabfffafefebfabfaabfeabfaafebaebaebaebaeb) 12

def no533 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xbfaabfffafefebfabffeabfeaabaaaebaebaebaebaeb) 12

def no534 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xbfaabfffafefebfabffeabfeaababfaebaebaebaebaeb) 12

def no535 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xbfaabfffafefebfabffeabfeabfaaabaebaebaebaebaeb) 12

def no536 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xbfaabfffafefebfabffeabfeabfaafebaebaebaebaebaeb) 12

def no537 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xbfaabfffafefffaabfbfeabfeaabaaaebaebaebaebaebaeb) 12

def no538 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xbfaabfffafefffaabfbfeabfeaababfaebaebaebaebaebaeb) 12

def no539 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xbfaabfffafefffaabfbfeabfeabfaaabaebaebaebaebaebaeb) 12

def no540 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xbfaabfffafefffaabfbfeabfeabfaafebaebaebaebaebaebaeb) 12

def no541 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xbfaabfffafefffabfbfbfeabfeaabaaaebaebaebaebaebaebaeb) 12

def no542 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xbfaabfffafefffabfbfbfeabfeaababfaebaebaebaebaebaebaeb) 12

def no543 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xbfaabfffafefffabfbfbfeabfeabfaaabaebaebaebaebaebaebaeb) 12

def no544 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xbfaabfffafefffabfbfbfeabfeabfaafebaebaebaebaebaebaebaeb) 12

def no545 : LOp :=
  .far 0 (bs 213 0xfbefbefbefbefbefbefbefbffefff8fff80ffeffffff83efe0f80) [4] (bs 244 0xbfaabfebaaabbfaaeaaaaabbfbfeabfeaabaaaebaebaebaebaebaebaebaeb)

def no546 : LOp :=
  .run [.go [] 0] 12 (bs 248 0xbfaabfebaaabbfaaeaaaaabbfbfeabfeaababfaebaebaebaebaebaebaebaeb) 12

def no547 : LOp :=
  .run [.go [] 0] 12 (bs 252 0xbfaabfebaaabbfaaeaaaaabbfbfeabfeabfaaabaebaebaebaebaebaebaebaeb) 12

def no548 : LOp :=
  .run [.go [] 0] 12 (bs 256 0xbfaabfebaaabbfaaeaaaaabbfbfeabfeabfaafebaebaebaebaebaebaebaebaeb) 12

def no549 : LOp :=
  .run [.go [] 0, .lev 18 my33] 12 (bs 96 0xbfaabfebaaabbfaaeaaaafeb) 12

def no550 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfebaaabbfaaeabfaaaeb) 12

def no551 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebaaabbfaaeabfabfaeb) 12

def no552 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebaaabbfaaebfaaaabaeb) 12

def no553 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfebaaabbfaaebfaaafebaeb) 12

def no554 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfaabfebaaabbfaaebfbfaaaebaeb) 12

def no555 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfebaaabbfaaebfbfabfaebaeb) 12

def no556 : LOp :=
  .run [.go [] 0, .lev 5 my3] 12 (bs 80 0xbfaabfebaaabbfbffeab) 12

def nl32 : List LOp :=
  [no500, no501, no502, no503, no504, no505, no506, no507, no508, no509, no510, no511, no512, no513, no514, no515, no516, no517, no518, no519, no520, no521, no522, no523,
    no524, no525, no526, no527, no528, no529, no530, no531, no532, no533, no534, no535, no536, no537, no538, no539, no540, no541, no542, no543, no544, no545, no546,
    no547, no548, no549, no550, no551, no552, no553, no554, no555, no556]

def nk24 : Kind :=
  .fast nl32 nl20 (bs 80 0xbfaabfebaaabbfbffeab) 3 3 1

def nc49 : Cell :=
  ⟨[], 0, ns175, (List.flatten [[.go [1, 1] 0, .go [] 0, .go [] 0, .go [1, 1, 1, 1, 1, 2] 2], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns176 np59 [1] ns177 ns178 2 ns179
    nk24⟩

def ns180 : List Bool :=
  bs 176 0xbfbfaffaefefebfebbfbfaffbfbfebafebfabafeffab

def ns181 : List Bool :=
  bs 142 0x3faffabbfeaeaeffabfebabfbfebaafeffab

def np60 : List Op :=
  (List.flatten [gs 5, [.ink 2 iy20], gs 6, [.ink 1 iy46], gs 3, [.ink 1 iy7, .go [] 0]])

def no557 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebabfaefeabbfeb) 9

def no558 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfffabfbfefeabbfeb) 12

def no559 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfabfaaaaaabafefeabbfeb) 12

def no560 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfabfaaaaaabfefefeabbfeb) 12

def no561 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfabfaaaafeabfefefeabbfeb) 12

def no562 : LOp :=
  .run [.go [] 0, .ink 1 iy37] 12 (bs 46 0x2feafeafeaab) 12

def nl33 : List LOp :=
  [no557, no558, no559, no560, no561, no562, no90, no91, no92, no93, no94, no95, no96, no97]

def nk25 : Kind :=
  .fast nl33 nl2 (bs 16 0xbfeb) 1 0 1

def nc50 : Cell :=
  ⟨[], 0, ns180, [.go [] 0, .go [] 0, .go [1, 1, 1, 1, 1, 1, 1, 2] 2], .turn (bs 32 0xaaffbfab) ns181 np60 [1] (bs 54 0x3ffebfabbfefff) (bs 48 0x7c7f07df001f) 1 (bs 56
    0xbffefffeabbfeb) nk25⟩

def ns182 : List Bool :=
  bs 176 0xbfbfaffaefefebfebbfbfaffbfbfebaafffeafebabab

def ns183 : List Bool :=
  bs 156 0xbfbfaffaefefebfebbfbfaffbfbfebafebfbfab

def np61 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 9, [.go [1, 1, 1, 1, 2] 2], gs 8, [.lev 10 my14], gs 25, [.go [] 1, .lev 14 my31, .go [] 0, .go [1] 2], gs 3, [.go []
    1], gs 3, [.go [] 1], gs 4, [.go [] 2, .ink 1 iy45], gs 4])

def nc51 : Cell :=
  ⟨[1], 0, ns182, (gs 5), .turn (bs 40 0xaaffbfabab) ns183 np61 [1] (bs 58 0x3ffeabfaaffaaff) (bs 52 0x7c7ffc7ffdfff) 0 (bs 52 0xaaaeabfeabfeb) nk23⟩

def ns184 : List Bool :=
  bs 120 0xbfbfaffaefefebfebbfbfaffbfbfeb

def np62 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 17, [.go [1] 0], gs 7, [.go [1, 1, 2] 2, .lev 14 my8], gs 6, [.ink 1 iy15, .go [] 0]])

def na15 : SlowC :=
  ⟨ns98, np62, [1], ns19, (bs 56 0x7c07f01fdf001f), 2, ns20, nl3⟩

def ns185 : List Bool :=
  bs 110 0x2fefebfebbfbfebaffaaaabfeaab

def ny22 : Key :=
  ⟨nm0, false, ns185, 133⟩

def ns186 : List Bool :=
  bs 98 0x2abfaffaaffbfbfebfafeffab

def ns187 : List Bool :=
  bs 74 0x2abfaffafebfabfeaab

def np63 : List Op :=
  (List.flatten [gs 17, [.go [1, 1] 0, .lev 10 my31], gs 3, [.go [] 1, .go [1] 3], gs 3])

def ns188 : List Bool :=
  bs 84 0xfffaafeabfefefeabbfeb

def ns189 : List Bool :=
  bs 78 0x1f7c7f07c1ffc7ffdfff

def ns190 : List Bool :=
  bs 78 0x2aabaaffbfbfaaeffaeb

def no563 : LOp :=
  .run [.go [] 0, .ink 2 iy37] 12 (bs 10 0x3eb) 13

def nl34 : List LOp :=
  [no563, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk26 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl34 1

def nc52 : Cell :=
  ⟨[], 0, ns186, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns187 np63 [1] ns188 ns189 0 ns190 nk26⟩

def ns191 : List Bool :=
  bs 102 0x2abfaffafebfabafefefebabab

def ns192 : List Bool :=
  bs 76 0xafeaaaabfabfeafeaab

def np64 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0], gs 9, [.ink 2 iy15], gs 10, [.lev 6 my3, .go [] 0, .go [1] 2], gs 3, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy15,
    .go [] 0]])

def nc53 : Cell :=
  ⟨[], 0, ns191, (List.flatten [[.go [1] 0], gs 8]), .turn2 (bs 58 0x2feffaaffbfabab) ns192 ⟨np64, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0],
    (bs 16 0xbfeb)⟩ nk3⟩

def ns193 : List Bool :=
  bs 100 0xaafebfebfafeaebfabafeffab

def ns194 : List Bool :=
  bs 80 0xfebffebaebfabafeffab

def np65 : List Op :=
  (List.flatten [gs 3, [.go [1] 2, .go [] 0, .go [] 1, .ink 2 iy1], gs 12, [.go [1] 2, .ink 1 iy47, .go [] 0]])

def nc54 : Cell :=
  ⟨[], 0, ns193, [.go [] 0, .go [] 0, .go [1, 1, 0] 3], .turn (bs 32 0xaaffbfab) ns194 np65 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns195 : List Bool :=
  bs 100 0xaafebfeabfefefffeafebabab

def ns196 : List Bool :=
  bs 80 0xaafebfebfafeaebfbfab

def np66 : List Op :=
  (List.flatten [gs 5, [.go [1, 1] 0, .ink 1 iy48], gs 3, [.go [] 1, .go [1] 3], gs 3])

def nc55 : Cell :=
  ⟨[1], 0, ns195, (gs 5), .turn (bs 40 0xaaffbfabab) ns196 np66 [1] ns188 ns189 0 ns190 nk26⟩

def np67 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 4, [.ink 2 iy19], gs 16, [.lev 9 my1], gs 10, [.lev 6 my3, .go [] 0, .go [] 0, .lev 2 my3, .go [1, 0] 2, .go [] 0, .go [1] 2,
    .ink 1 iy0, .go [] 0, .go [] 0]])

def na16 : SlowC :=
  ⟨ns115, np67, [1], (bs 38 0x3ffebfaaff), (bs 32 0x7c7ffc1f), 1, (bs 40 0xbfaaeabfeb), nl6⟩

def np68 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 4, [.ink 2 iy19], gs 16])

def ns197 : List Bool :=
  bs 70 0x2abfaffbfbffffeaab

def ny23 : Key :=
  ⟨nm2, false, ns197, 142⟩

def ns198 : List Bool :=
  bs 94 0x2abfaffbfbfebaebfafeffab

def ns199 : List Bool :=
  bs 66 0x2abffebfababfaaab

def np69 : List Op :=
  (List.flatten [gs 18, [.lev 10 my14], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc56 : Cell :=
  ⟨[], 0, ns198, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns199 np69 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns200 : List Bool :=
  bs 94 0x2abffebfabaabfefefebabab

def ns201 : List Bool :=
  bs 78 0x2abffffabfaaabffebab

def np70 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy10], gs 6, [.ink 2 iy7], gs 3, [.go [0] 2, .go [] 0, .go [] 0, .ink 2 iy7, .go [] 0, .go [1] 2, .go [] 0, .go [1] 2, .go [] 0]])

def ns202 : List Bool :=
  bs 86 0x2feaaffaeaaaeaefeffaeb

def no564 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl35 : List LOp :=
  [no564]

def nk27 : Kind :=
  .fast nl35 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc57 : Cell :=
  ⟨[1], 0, ns200, (gs 6), .turn (bs 40 0xaaffbfabab) ns201 np70 [1] (bs 60 0xfffaabfffbfbfeb) (bs 54 0x1f7c07ff7f07c0) 4 ns202 nk27⟩

def ns203 : List Bool :=
  bs 92 0xaafffafeaeaaffabafeffab

def np71 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc58 : Cell :=
  ⟨[1], 0, ns203, (gs 9), .turn ns137 (bs 44 0xafeaaafeaab) np71 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns204 : List Bool :=
  bs 96 0xaafebfefeffaebfeafebabab

def ns205 : List Bool :=
  bs 72 0xaafffafeaeaaffbfab

def np72 : List Op :=
  (List.flatten [gs 6, [.ink 1 iy49], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc59 : Cell :=
  ⟨[1], 0, ns204, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) ns205 np72 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def np73 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy0], gs 7, [.go [1, 2, 3] 2, .ink 2 iy28], gs 8, [.lev 5 my3], gs 6, [.lev 4 my3], gs 3, [.ink 1 iy1], gs 4, [.ink 1 iy0], gs 3, [.ink 1
    iy1], gs 7, [.ink 1 iy15], gs 5, [.go [] 1, .ink 2 iy0], gs 8, [.go [] 1], gs 6, [.go [] 1, .ink 2 iy29], gs 19, [.go [1] 2, .lev 11 my1], gs 3, [.go [] 1], gs 6,
    [.ink 2 iy15], gs 3])

def na17 : SlowC :=
  ⟨ns131, np73, [1], ns36, (bs 58 0x1f7c07f1ffffc1f), 1, ns37, nl7⟩

def np74 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy0], gs 7, [.go [1, 2, 3] 2, .ink 2 iy28], gs 8])

def ns206 : List Bool :=
  bs 168 0xfffabfafeffaeffaaaeaeffaaffbfbfeaaaeafeaab

def ny24 : Key :=
  ⟨nm0, false, ns206, 133⟩

def ns207 : List Bool :=
  bs 134 0x2abfaffaaffaebbfbfebbfbfebfafeffab

def ns208 : List Bool :=
  bs 102 0x2abfaffafeaafffebababfeaab

def np75 : List Op :=
  (List.flatten [gs 9, [.go [1] 0], gs 3, [.go [0] 2], gs 12, [.lev 14 my13, .go [] 0, .go [1] 2], gs 3, [.ink 1 iy10], gs 4, [.ink 2 iy7], gs 3, [.ink 1 iy2, .go [] 0]])

def nc60 : Cell :=
  ⟨[], 0, ns207, [.go [1, 1, 1] 0, .go [] 0, .go [] 0], .turn2 (bs 32 0xaaffbfab) ns208 ⟨np75, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs 16
    0xbfeb)⟩ nk3⟩

def ns209 : List Bool :=
  bs 130 0x2abfaffafeaafffebababafefefebabab

def ns210 : List Bool :=
  bs 108 0xaafebfebfabfaaaabfaafefeaab

def np76 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .lev 2 my3], gs 4, [.lev 3 my2], gs 7, [.go [1, 1] 0, .lev 5 my2], gs 3, [.go [] 1, .go [1] 3], gs 3])

def nc61 : Cell :=
  ⟨[1, 1], 0, ns209, (gs 9), .turn (bs 58 0x2feffaaffbfabab) ns210 np76 [1] ns188 ns189 0 ns190 nk26⟩

def ns211 : List Bool :=
  bs 128 0xaafebfebfaabfffaeaeaebfabafeffab

def ns212 : List Bool :=
  bs 108 0xaafebfebfabfaaaafebfbfeffab

def np77 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy5], gs 9, [.go [1, 1] 0, .ink 2 iy26, .go [] 0, .go [0] 2]])

def no565 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaaafebabababbfeb) 10

def no566 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebbfafeffabababbfeb) 12

def no567 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaaababbfaaebfabababbfeb) 9

def no568 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaababbfaaffbfabababbfeb) 12

def no569 : LOp :=
  .run [.go [] 0, .ink 1 iy50] 12 (bs 52 0xfebafeaababab) 12

def nl36 : List LOp :=
  [no565, no566, no567, no568, no569, no483, no484, no485, no486, no487, no488, no489]

def nk28 : Kind :=
  .fast nl36 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc62 : Cell :=
  ⟨[1, 1], 0, ns211, (gs 3), .turn (bs 32 0xaaffbfab) ns212 np77 [2, 3] (bs 48 0xfeabafffaeff) (bs 56 0x7c7f07f7f7dfff) 0 (bs 56 0xaaaebfebabbfeb) nk28⟩

def ns213 : List Bool :=
  bs 136 0xaafebfeabfebaefeffaefefffeafebabab

def ns214 : List Bool :=
  bs 108 0xaafebfebfaabfffaeaeaebfbfab

def np78 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [0] 2], gs 3, [.ink 1 iy27, .go [] 0, .go [1] 2], gs 3, [.ink 1 iy10], gs 4, [.ink 2 iy7], gs 3, [.ink 1 iy2, .go [] 0]])

def nc63 : Cell :=
  ⟨[1], 0, ns213, (List.flatten [[.go [1, 1] 0], gs 4]), .turn2 (bs 40 0xaaffbfabab) ns214 ⟨np78, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs
    16 0xbfeb)⟩ nk3⟩

def ns215 : List Bool :=
  bs 78 0x2abfaffaaffaebbfbfeb

def np79 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy0], gs 9, [.ink 2 iy16], gs 5, [.ink 2 iy7], gs 8, [.lev 5 my2], gs 24, [.lev 13 my13, .lev 1 my3], gs 3, [.ink 1 iy18], gs 10, [.lev 6
    my3], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 23])

def na18 : SlowC :=
  ⟨ns141, np79, [0, 3], ns56, ns57, 0, ns58, nl12⟩

def np80 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy0], gs 9, [.ink 2 iy16], gs 5, [.ink 2 iy7], gs 8])

def ns216 : List Bool :=
  bs 158 0x2abfaffbfabababbfebaebffffaafeabaaffaaab

def ny25 : Key :=
  ⟨nm6, false, ns216, 175⟩

def ns217 : List Bool :=
  bs 164 0xbfabbfebaefeffaaffaebbfbfebbfbfebfafeffab

def ns218 : List Bool :=
  bs 132 0xbfabbfebaefeffafeaafffebababfeaab

def np81 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0], gs 16, [.lev 14 my13, .go [] 0, .go [1] 0], gs 3, [.ink 1 iy10], gs 3, [.go [1] 0, .ink 2 iy18, .go [] 0, .go [] 0, .go [0] 2, .ink
    2 iy1], gs 5, [.go [] 2, .ink 1 iy16, .go [] 0, .go [1] 2, .go [] 0, .go [1] 2, .go [] 0, .go [] 1], gs 3, [.ink 2 iy51], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc64 : Cell :=
  ⟨[], 0, ns217, [.go [1, 1, 1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns218 np81 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns219 : List Bool :=
  bs 160 0xbfabbfebaefeffafeaafffebababafefefebabab

def ns220 : List Bool :=
  bs 138 0x2feaeffaebbfbfebfabfaaaabfaafefeaab

def np82 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .lev 2 my3], gs 4, [.lev 3 my2], gs 7, [.go [1, 1] 0, .lev 5 my2, .go [] 0, .go [2, 3] 2], gs 7, [.ink 2 iy15], gs 3, [.ink 1 iy1],
    gs 5, [.ink 1 iy0], gs 3])

def ns221 : List Bool :=
  bs 70 0x3fffffeffffffbffeb

def ns222 : List Bool :=
  bs 64 0x7df001fffffff000

def ns223 : List Bool :=
  bs 96 0xbffeabfebabaabfaaaeffaeb

def no570 : LOp :=
  .run [.go [] 0, .ink 2 iy18] 12 (bs 64 0xbffeabfebabfeaab) 12

def no571 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbffeabfebabfeafeb) 12

def no572 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbffeabfebbfaaaaaeb) 12

def no573 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbffeabfebbfaaabfaeb) 12

def no574 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffeabfebbfafeaabaeb) 12

def no575 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffeabfebbfafeafebaeb) 12

def no576 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffeabfebbffeaaaaebaeb) 12

def no577 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffeabfebbffeaabfaebaeb) 12

def no578 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffeabfebbffefeaabaebaeb) 12

def no579 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbffeabfebbffefeafebaebaeb) 12

def no580 : LOp :=
  .far 0 (bs 93 0xfbefbefbffff80fe00fff80) [5] (bs 132 0xfebaaaabfebaaabfebbfeaaaaebaebaeb)

def no581 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaaaabfebaaabfebbfeaabfaebaebaeb) 12

def no582 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaaaabfebaaabfebbfefeaabaebaebaeb) 12

def no583 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaaaabfebaaabfebbfefeafebaebaebaeb) 12

def no584 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaafeabfffafeababbfeaaaaebaebaebaeb) 12

def no585 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaafeabfffafeababbfeaabfaebaebaebaeb) 12

def no586 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaafeabfffafeababbfefeaabaebaebaebaeb) 12

def no587 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaafeabfffafeababbfefeafebaebaebaebaeb) 12

def no588 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xbfaabfebabffeabbfafeababbfeaaaaebaebaebaebaeb) 10

def no589 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xbfaabfebabffeabbfafeababbfeaabfaebaebaebaebaeb) 12

def no590 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xbfaabfebabffeabbfafeababbfefeaabaebaebaebaebaeb) 12

def no591 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xbfaabfebabffeabbfafeababbfefeafebaebaebaebaebaeb) 12

def no592 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xbfabfaaaaaabaaabbfafeababbfeaaaaebaebaebaebaebaeb) 12

def no593 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xbfabfaaaaaabaaabbfafeababbfeaabfaebaebaebaebaebaeb) 12

def no594 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xbfabfaaaaaabaaabbfafeababbfefeaabaebaebaebaebaebaeb) 12

def no595 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xbfabfaaaaaabaaabbfafeababbfefeafebaebaebaebaebaebaeb) 12

def no596 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xbfabfaaaaaabfeaabbfafeababbfeaaaaebaebaebaebaebaebaeb) 12

def no597 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xbfabfaaaaaabfeaabbfafeababbfeaabfaebaebaebaebaebaebaeb) 12

def no598 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xbfabfaaaaaabfeaabbfafeababbfefeaabaebaebaebaebaebaebaeb) 12

def no599 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xbfabfaaaaaabfeaabbfafeababbfefeafebaebaebaebaebaebaebaeb) 12

def no600 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xbfabfaaaafeabfeaabbfafeababbfeaaaaebaebaebaebaebaebaebaeb) 12

def no601 : LOp :=
  .run [.go [] 0] 12 (bs 232 0xbfabfaaaafeabfeaabbfafeababbfeaabfaebaebaebaebaebaebaebaeb) 12

def no602 : LOp :=
  .run [.go [] 0] 12 (bs 236 0xbfabfaaaafeabfeaabbfafeababbfefeaabaebaebaebaebaebaebaebaeb) 12

def no603 : LOp :=
  .run [.go [] 0] 12 (bs 240 0xbfabfaaaafeabfeaabbfafeababbfefeafebaebaebaebaebaebaebaebaeb) 12

def no604 : LOp :=
  .run [.go [] 0, .lev 18 my34] 12 (bs 46 0x2feafeafeaab) 12

def nl37 : List LOp :=
  [no570, no571, no572, no573, no574, no575, no576, no577, no578, no579, no580, no581, no582, no583, no584, no585, no586, no587, no588, no589, no590, no591, no592, no593,
    no594, no595, no596, no597, no598, no599, no600, no601, no602, no603, no604, no90, no91, no92, no93, no94, no95, no96, no97]

def nk29 : Kind :=
  .fast nl37 nl2 (bs 16 0xbfeb) 2 0 1

def nc65 : Cell :=
  ⟨[1, 1], 0, ns219, (gs 9), .turn (bs 58 0x2feffaaffbfabab) ns220 np82 [1] ns221 ns222 4 ns223 nk29⟩

def ns224 : List Bool :=
  bs 158 0x2feaeffaebbfbfebfaabfffaeaeaebfabafeffab

def ns225 : List Bool :=
  bs 138 0x2feaeffaebbfbfebfabfaaaafebfbfeffab

def np83 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy5], gs 9, [.go [1, 1] 0, .ink 2 iy26, .go [] 0, .go [2, 3] 2], gs 4, [.ink 1 iy0], gs 3])

def ns226 : List Bool :=
  bs 102 0x3fffffeabfaafffabfbfffaaff

def ns227 : List Bool :=
  bs 96 0x7c7ffc1fc1ffc07ffdfff000

def ns228 : List Bool :=
  bs 128 0xbffeabfebabaaaebfbfefffaeaeabfeb

def no605 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 110 0x2fffaaffaeaeaabafeffbffebfeb) 12

def no606 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2fffaaffaeaeafffbffefebaabfeb) 12

def no607 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2fffaaffaeaeafffbffefebfeabfeb) 12

def no608 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2fffaaffaefeafeffaafefebfeabfeb) 12

def no609 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2fffaaffaefeafeffafefefebfeabfeb) 12

def no610 : LOp :=
  .far 0 (bs 119 0x3e3ffe03e0ffefffe0ffefe00fff80) [5] (bs 158 0x3faeaaaaffaeaaaeaeaefeaeaaaefefebfeabfeb)

def no611 : LOp :=
  .run [.go [] 0, .ink 1 iy20] 12 (bs 112 0xfebaaaabfebaaabababbfabaafeb) 12

def no612 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaabfebaaabababbffebaaaeb) 12

def no613 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaabfebaaabababbffebabfaeb) 12

def no614 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaaabfebaaabababbffffaaabaeb) 12

def no615 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaaabfebaaabababbffffaafebaeb) 12

def no616 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaaaabfebfeabffeabfebabaaaebaeb) 12

def no617 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaaaabfebfeabffeabfebababfaebaeb) 12

def no618 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaaaabfebfeabffeabfebbfaaabaebaeb) 12

def no619 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaaaabfebfeabffeabfebbfaafebaebaeb) 12

def no620 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaafebfabfaabfabaaabababaaaebaebaeb) 12

def no621 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaafebfabfaabfabaaababababfaebaebaeb) 12

def no622 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaafebfabfaabfabaaababbfaaabaebaebaeb) 12

def no623 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaafebfabfaabfabaaababbfaafebaebaebaeb) 12

def no624 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebaafebfabfaabfabfeaabababaaaebaebaebaeb) 12

def no625 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaafebfabfaabfabfeaababababfaebaebaebaeb) 12

def no626 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaafebfabfaabfabfeaababbfaaabaebaebaebaeb) 12

def no627 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaafebfabfaabfabfeaababbfaafebaebaebaebaeb) 12

def no628 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaafebfabfabfaaabfeaabababaaaebaebaebaebaeb) 12

def no629 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebaafebfabfabfaaabfeaababababfaebaebaebaebaeb) 12

def no630 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebaafebfabfabfaaabfeaababbfaaabaebaebaebaebaeb) 12

def no631 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebaafebfabfabfaaabfeaababbfaafebaebaebaebaebaeb) 12

def no632 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebaafebfabfabfafeabfeaabababaaaebaebaebaebaebaeb) 12

def no633 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebaafebfabfabfafeabfeaababababfaebaebaebaebaebaeb) 12

def no634 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xfebaafebfabfabfafeabfeaababbfaaabaebaebaebaebaebaeb) 12

def no635 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xfebaafebfabfabfafeabfeaababbfaafebaebaebaebaebaebaeb) 12

def no636 : LOp :=
  .run [.go [] 0, .lev 14 my35] 12 (bs 74 0x3faeabfafefeaaafeab) 12

def no637 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeabfafefeaaafefeb) 12

def no638 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeabfafefeaafefeaeb) 12

def no639 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeabfafefeaafefffaeb) 12

def no640 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faeabfafefefefeaeffaeb) 12

def no641 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 72 0xbfaabfebaafeabbfab) 10

def no642 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfaabfebaafeabbffeb) 12

def no643 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffeabfebaafefebbfeb) 12

def no644 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffeabfebfefeaeffbfeb) 12

def no645 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffeabfebfefffaebfbfeb) 12

def no646 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffeabfebfefffaffbfbfeb) 12

def no647 : LOp :=
  .far 0 (bs 85 0xf80ffe03e3f83e00fff80) [5] (bs 124 0xfebaaaabfebaaabbfbfaeaaffbfbfeb)

def no648 : LOp :=
  .run [.go [] 0, .ink 1 iy52] 12 (bs 60 0xfebaaaabfebaaab) 12

def no649 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebaaaabfebaafeb) 12

def no650 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebaafeabfebaaaeb) 12

def nl38 : List LOp :=
  [no605, no606, no607, no608, no609, no610, no611, no612, no613, no614, no615, no616, no617, no618, no619, no620, no621, no622, no623, no624, no625, no626, no627, no628,
    no629, no630, no631, no632, no633, no634, no635, no636, no637, no638, no639, no640, no641, no642, no643, no644, no645, no646, no647, no648, no649, no650, no70, no71,
    no72, no73, no74, no75, no76, no77, no78, no79, no80, no81, no82, no83, no84, no85, no86, no87, no88, no89, no90, no91, no92, no93, no94, no95, no96, no97]

def nk30 : Kind :=
  .fast nl38 nl2 (bs 16 0xbfeb) 3 0 1

def nc66 : Cell :=
  ⟨[1, 1], 0, ns224, (gs 3), .turn (bs 32 0xaaffbfab) ns225 np83 [1] ns226 ns227 4 ns228 nk30⟩

def ns229 : List Bool :=
  bs 166 0x2feaeffaebbfbfeabfebaefeffaefefffeafebabab

def ns230 : List Bool :=
  bs 138 0x2feaeffaebbfbfebfaabfffaeaeaebfbfab

def np84 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0], gs 4, [.ink 1 iy27, .go [] 0, .go [1] 0], gs 3, [.ink 1 iy10], gs 3, [.go [1] 0, .ink 2 iy18, .go [] 0, .go [] 0, .go [0] 2, .ink 2
    iy1], gs 5, [.go [] 2, .ink 1 iy16, .go [] 0, .go [1] 2, .go [] 0, .go [1] 2, .go [] 0, .go [] 1], gs 3, [.ink 2 iy51], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc67 : Cell :=
  ⟨[1], 0, ns229, (List.flatten [[.go [1, 1] 0], gs 4]), .turn (bs 40 0xaaffbfabab) ns230 np84 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns231 : List Bool :=
  bs 108 0xbfabbfebaefeffaaffaebbfbfeb

def np85 : List Op :=
  (List.flatten [gs 16, [.lev 9 my3, .go [] 0, .ink 1 iy2, .go [] 0, .go [1, 1] 0, .lev 3 my3], gs 3, [.ink 1 iy1], gs 7, [.go [1, 1] 0], gs 4, [.ink 2 iy32], gs 19])

def na19 : SlowC :=
  ⟨ns142, np85, [0], ns61, ns62, 2, ns63, nl13⟩

def ns232 : List Bool :=
  bs 182 0x2abfefeffbfbfaffaaffaebbfbfebfffbfaaaebaafebab

def ny26 : Key :=
  ⟨nm0, false, ns232, 143⟩

def ns233 : List Bool :=
  bs 138 0x2aababababbfeabfefeaefebfebfafeffab

def ns234 : List Bool :=
  bs 114 0x2aababababbfeabfefeaeffffeaab

def np86 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 9, [.go [1] 0], gs 24, [.lev 18 my8], gs 3, [.go [1] 0], gs 3, [.ink 1 iy15, .go [] 0, .go [] 1, .lev 2 my3, .go [] 0, .go [] 1],
    gs 17])

def ns235 : List Bool :=
  bs 124 0xfffbfbffeabfefeafebaebaebaebaeb

def ns236 : List Bool :=
  bs 118 0x1f7df7df7df7df7dffffc7ffc007ff

def ns237 : List Bool :=
  bs 107 0x3efbefbefbefbefbffff8fff8fe

def ns238 : List Bool :=
  bs 106 0x2ffaaffaaaabaebaebaebaebaeb

def nk31 : Kind :=
  .third ⟨bs 40 0xbfeabfeaaa, bs 66 0x2aeffaaffbfabfaeb, bs 65 0xfbefbffff8fff8fe⟩ [] 9

def nc68 : Cell :=
  ⟨[], 0, ns233, [.go [1] 0, .go [] 0, .go [] 0], .turn2 (bs 32 0xaaffbfab) ns234 ⟨np86, [1], ns235, ns236, 0, ns237, [0], ns238⟩ nk31⟩

def ns239 : List Bool :=
  bs 142 0x2aababababbfeabfefeaefffafefefebabab

def ns240 : List Bool :=
  bs 112 0xaaaeaeaffaffafefeaebbfbffeab

def nc69 : Cell :=
  ⟨[], 0, ns239, (List.flatten [[.go [1, 1] 0], gs 8]), .calm (bs 58 0x2feffaaffbfabab) ns240 (List.flatten [gs 10, [.go [1, 1] 0, .ink 2 iy53]])⟩

def ns241 : List Bool :=
  bs 140 0xaaaeaeaeaeffaaffbfabbffebfabafeffab

def ns242 : List Bool :=
  bs 112 0xaaaeaeaffaeaafeabbfffaafebab

def np87 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .ink 1 iy2], gs 8, [.go [1] 0], gs 7, [.go [1] 2, .ink 1 iy54, .go [] 0]])

def nc70 : Cell :=
  ⟨[], 0, ns241, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns242 np87 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns243 : List Bool :=
  bs 140 0xaaaeaeaeaeffaaffbfabbfafffeafebabab

def ns244 : List Bool :=
  bs 120 0xaaaeaeaeaeffaaffbfabbffebfbfab

def np88 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy7], gs 9, [.go [1] 0], gs 24, [.lev 18 my8], gs 3, [.go [1] 0], gs 3, [.ink 1 iy15, .go [] 0, .go [] 1, .lev 2 my3, .go [] 0, .go [] 1],
    gs 17])

def nc71 : Cell :=
  ⟨[1], 0, ns243, (gs 5), .turn2 (bs 40 0xaaffbfabab) ns244 ⟨np88, [1], ns235, ns236, 0, ns237, [0], ns238⟩ nk31⟩

def nl39 : List LOp :=
  [no225, no226, no227, no228, no229, no230, no231, no232, no233, no234, no235, no236, no237, no238, no239, no240, no241, no242, no243, no244, no245, no246, no247, no248,
    no249, no250, no251, no252, no253, no254, no255, no256, no257, no258, no259, no260, no261, no262, no263, no264, no265]

def no651 : LOp :=
  .run [.go [] 0] 12 (bs 222 0x2fffaafffebfaaefeffaaffaaaeaeaabaebaebaebaebaebaebaebaeb) 12

def nl40 : List LOp :=
  [no225, no226, no227, no228, no229, no230, no231, no232, no233, no234, no235, no236, no237, no238, no239, no240, no241, no242, no243, no244, no245, no246, no247, no248,
    no249, no250, no251, no252, no253, no254, no255, no256, no257, no258, no259, no260, no261, no262, no263, no264, no651]

def nm7 : Mark :=
  ⟨bs 64 0xbfbfeabfeaababaa, bs 68 0xbfbfeabfeaabababf, bs 66 0x2feffaaffaaaefeaa, bs 70 0x2feffaaffaaaefeabf⟩

def ny27 : Key :=
  ⟨nm7, true, (bs 56 0xbffeabfffafeab), 120⟩

def ns245 : List Bool :=
  bs 122 0x2abfebaafebfebbfbfebaebfafeffab

def ns246 : List Bool :=
  bs 86 0x2abfebafeffabababfaaab

def np89 : List Op :=
  (List.flatten [gs 9, [.go [1] 0], gs 7, [.go [1] 2], gs 23, [.go [] 1], gs 8, [.lev 26 my36], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc72 : Cell :=
  ⟨[], 0, ns245, [.go [1] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns246 np89 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns247 : List Bool :=
  bs 114 0x2abfebafeffababaabfefefebabab

def ns248 : List Bool :=
  bs 98 0x2abfebafeffbfbfaaabffebab

def np90 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy10], gs 11, [.ink 2 iy27, .go [] 0, .go [] 0]])

def ns249 : List Bool :=
  bs 62 0x3fbffffafebfaaff

def ns250 : List Bool :=
  bs 70 0x1f1fff07c1f7f7dfff

def ns251 : List Bool :=
  bs 70 0x2aabaefebfaaeabfeb

def no652 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 52 0xaaaebbfafefeb) 12

def no653 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xaaaebbffefeaeb) 12

def no654 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xaaaebbffefffaeb) 12

def no655 : LOp :=
  .run [.go [] 0, .ink 2 iy18] 12 (bs 36 0xbfaaabaeb) 11

def no656 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xbfaafebaeb) 12

def no657 : LOp :=
  .far 0 (bs 33 0xfbefbffe) [0] (bs 32 0xaaaebaeb)

def nl41 : List LOp :=
  [no652, no653, no654, no655, no656, no657]

def nk32 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl41 2

def nc73 : Cell :=
  ⟨[1, 1, 1], 0, ns247, (gs 6), .turn (bs 40 0xaaffbfabab) ns248 np90 [2, 3] ns249 ns250 0 ns251 nk32⟩

def ns252 : List Bool :=
  bs 112 0xaaffaebfbfeaeaeaaffabafeffab

def ns253 : List Bool :=
  bs 148 0xaafffebffffaaeffbfbfeabfefeffaaffbfab

def ns254 : List Bool :=
  bs 149 0x1fc1ffc7ffc07ff1fff01ffc7f07dfc7f01fff

def ns255 : List Bool :=
  bs 142 0x2bfbfeffbfaaeffbfbfeabfefeffaaffbfab

def ns256 : List Bool :=
  bs 146 0x3fbfbfebfbfaaeffbfbfeabfefeffaaffbfab

def ns257 : List Bool :=
  bs 150 0x3fbfbfffbfbfaaeffbfbfeabfefeffaaffbfab

def ns258 : List Bool :=
  bs 170 0x2feafebffebabbfbfaaeffbfbfeabfefeffaaffbfab

def ns259 : List Bool :=
  bs 120 0xbfbfaaeffbfbfeabfefeffaaffbfab

def no658 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2feafebffebfeb) 12

def no659 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faebfafeffaabfeb) 11

def no660 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faebfafefffeabfeb) 12

def no661 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 52 0xfebfeabffebab) 12

def no662 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebfeabffebfeb) 12

def no663 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfabffebfaaabaabfeb) 10

def no664 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfabffebfaaabfeabfeb) 12

def no665 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfabffebfafeabfeabfeb) 12

def no666 : LOp :=
  .run [.go [] 0, .ink 1 iy10] 12 (bs 58 0x3faffaaaeaafeab) 11

def no667 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3faffaaaeaafefeb) 12

def no668 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faffaaaeafefeaeb) 12

def no669 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faffaaaeafefffaeb) 12

def no670 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 36 0xfebfeafeb) 12

def nl42 : List LOp :=
  [no658, no659, no660, no661, no662, no663, no664, no665, no666, no667, no668, no669, no670, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468,
    no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk33 : Kind :=
  .fast nl42 nl10 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def nc74 : Cell :=
  ⟨[1, 1, 1], 0, ns252, (gs 9), .cross ns253 [1, 0, 3, 3] ns254 (.go 0) ns255 [.q 14 ns256 14, .q 14 ns257 14, .q 14 ns258 12] 998 0 ns259 (bs 50 0x2feafebffebab) nk33⟩

def ns260 : List Bool :=
  bs 124 0xaaffaeabfaffaefeffaebfeafebabab

def ns261 : List Bool :=
  bs 92 0xaaffaebfbfeaeaeaaffbfab

def np91 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [1] 2], gs 5, [.go [] 1, .go [] 0, .go [] 0, .ink 1 iy55], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc75 : Cell :=
  ⟨[1], 0, ns260, (List.flatten [gs 4, [.go [1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns261 np91 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns262 : List Bool :=
  bs 84 0xaaffaeabfaffaefeffaeb

def np92 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 2, .go [] 0, .go [] 0, .go [] 1], gs 4, [.ink 2 iy6, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy7, .go [] 0, .go [1] 2, .go [] 0, .go []
    1, .ink 1 iy0], gs 3])

def na20 : SlowC :=
  ⟨(bs 34 0x3fafefeab), np92, [1], (bs 36 0xffffefeff), (bs 30 0x1f01ffc0), 2, (bs 46 0x3faeffbfbfeb), nl0⟩

def no671 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaaaabaaaabaebaeb) 11

def nl43 : List LOp :=
  [no0, no1, no2, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no671]

def ny28 : Key :=
  ⟨nm0, true, (bs 32 0xfebaaaab), 133⟩

def ns263 : List Bool :=
  bs 266 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfebbfabbfebaaffbfbfebaeafebafeffab

def ns264 : List Bool :=
  bs 230 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfebbfabbfebafebfababfaaab

def np93 : List Op :=
  (List.flatten [gs 17, [.go [1] 0, .lev 10 my14], gs 9, [.go [1, 1] 0], gs 36, [.lev 24 my37], gs 4, [.lev 3 my3, .go [] 0, .go [1, 1] 0, .ink 1 iy18, .ink 2 iy0, .ink 1
    iy2]])

def nc76 : Cell :=
  ⟨[], 0, ns263, (List.flatten [gs 3, [.go [1] 0]]), .calm (bs 48 0xaaffaaffbfab) ns264 np93⟩

def ns265 : List Bool :=
  bs 270 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfebbfabbfebaaffbfbfebaebfaaafebabab

def ns266 : List Bool :=
  bs 242 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfebbfabbfebaaffbfbfffaffbfab

def np94 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1] 0], gs 3, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy56], gs 6, [.ink 2 iy0], gs 7, [.ink 1 iy16], gs 8, [.lev 5 my3], gs 4,
    [.lev 3 my3], gs 5, [.go [1, 1] 0, .ink 1 iy57, .ink 2 iy0, .ink 1 iy2]])

def nc77 : Cell :=
  ⟨[], 0, ns265, (List.flatten [gs 3, [.go [1] 0]]), .calm (bs 40 0xaaffbfabab) ns266 np94⟩

def ns267 : List Bool :=
  bs 268 0xaafebfebbfbfebaeaababbfefeffaefeffaefeaeffaeabfefeffaebaafffafeffab

def ns268 : List Bool :=
  bs 244 0xaafebfebbfbfebaeaababbfefeffaefeffaefeaeffaeabfefeffaffbffeab

def np95 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 4, [.ink 2 iy0, .go [] 0, .go [] 0, .go [1, 1, 1, 1] 0, .ink 1 iy1], gs 4, [.ink 2 iy18], gs 36, [.lev 19 my38], gs 7, [.ink 2
    iy0], gs 5, [.go [1, 1, 1] 0, .ink 2 iy0], gs 4, [.ink 1 iy1], gs 7, [.ink 1 iy16], gs 10, [.lev 6 my3], gs 9, [.go [1] 2], gs 12, [.lev 12 my39], gs 7, [.ink 1
    iy16], gs 11])

def ns269 : List Bool :=
  bs 124 0xffffefeaefebffebfaaffaaffbfbfeb

def ns270 : List Bool :=
  bs 118 0x1f7c07ff1fff1fff07c007dfc1ffc0

def ns271 : List Bool :=
  bs 158 0x3faeaaaaeaeffbffebbfeaaaeabfeabfefeffaeb

def no672 : LOp :=
  .run [.go [] 0, .ink 2 iy58] 12 (bs 100 0xfebaaaababbfefffaeffaafeb) 12

def no673 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaafebfaabfabaeaeffaaaeb) 12

def no674 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaafebfaabfabaeaeffabfaeb) 12

def no675 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaafebfaabfabaffaeaaaabaeb) 12

def no676 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaafebfaabfabaffaeaaafebaeb) 12

def no677 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaafebfaabfabaffaebfaaaebaeb) 12

def no678 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaafebfaabfabaffaebfabfaebaeb) 12

def no679 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaafebfaabfabaffaffaaaabaebaeb) 12

def no680 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaafebfaabfabaffaffaaafebaebaeb) 12

def no681 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaafebfaabfabaffaffbfaaaebaebaeb) 12

def no682 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaafebfaabfabaffaffbfabfaebaebaeb) 12

def no683 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaafebfaabfffffeaaffaaaabaebaebaeb) 12

def no684 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaafebfaabfffffeaaffaaafebaebaebaeb) 12

def no685 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaafebfaabfffffeaaffbfaaaebaebaebaeb) 12

def no686 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaafebfaabfffffeaaffbfabfaebaebaebaeb) 12

def no687 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaafebfaabfffffffaaffaaaabaebaebaebaeb) 12

def no688 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebaafebfaabfffffffaaffaaafebaebaebaebaeb) 12

def no689 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaafebfaabfffffffaaffbfaaaebaebaebaebaeb) 12

def no690 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaafebfaabfffffffaaffbfabfaebaebaebaebaeb) 12

def no691 : LOp :=
  .run [.go [] 0, .lev 11 my1] 12 (bs 96 0xbffeabfffafeaeaaaabaebab) 10

def no692 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbffeabfffafeaeaaaabaebfeb) 12

def no693 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbffeabfffafeaeaaafebfebfeb) 12

def no694 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbffeabfffafeaebfaafffaabfeb) 12

def no695 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbffeabfffafeaebfaaffffeabfeb) 12

def no696 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 94 0x2fffaafffebffffbffefebab) 12

def no697 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2fffaafffebffffbffefebfeb) 12

def no698 : LOp :=
  .far 0 (bs 91 0x3e03e0ffff80003e00fff80) [5] (bs 130 0x3faeaaaafffeaabfbfeffabaafefebfeb)

def no699 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faeaaaafffeaabfbfeffabafefefebfeb) 12

def no700 : LOp :=
  .run [.go [] 0, .ink 1 iy5] 12 (bs 104 0xfebaaaabfffaaafeffbffffeab) 12

def no701 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaaabfffaaafeffbffffefeb) 12

def no702 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaabfffaafefeffaaaafeaeb) 12

def no703 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaabfffaafefeffaaaafffaeb) 12

def no704 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaabfffaafefeffabfafeffaeb) 12

def no705 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaaabfffaafefeffabffefeffaeb) 12

def no706 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaaabfffafefeaeaabfbfefeffaeb) 12

def no707 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaaaabfffafefeaeabfbfbfefeffaeb) 12

def no708 : LOp :=
  .run [.go [] 0, .ink 2 iy15] 12 (bs 88 0xfebaaaabfffafefffaeaab) 12

def no709 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebaaaabfffafefffaeafeb) 12

def no710 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebaaaabfffafeffffeaaaeb) 12

def no711 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebaaaabfffafeffffeabfaeb) 12

def no712 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaabfabfafeffaeaeaabaeb) 12

def no713 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaabfabfafeffaeaeafebaeb) 12

def no714 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaabfabfafeffaefeaaaebaeb) 12

def no715 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaabfabfafeffaefeabfaebaeb) 12

def no716 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaabfbfaafffaeaeaeaabaebaeb) 12

def no717 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaabfbfaafffaeaeaeafebaebaeb) 12

def no718 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaabfbfaafffaeaefeaaaebaebaeb) 12

def no719 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaaabfbfaafffaeaefeabfaebaebaeb) 12

def no720 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaabfbffffbfaeaeaeaeaabaebaebaeb) 12

def no721 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaabfbffffbfaeaeaeaeafebaebaebaeb) 12

def no722 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaabfbffffbfaeaeaefeaaaebaebaebaeb) 12

def no723 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaabfbffffbfaeaeaefeabfaebaebaebaeb) 12

def no724 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebfeaabafeaabbfeaeaeaeaabaebaebaebaeb) 12

def no725 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebfeaabafeaabbfeaeaeaeafebaebaebaebaeb) 12

def no726 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebfeaabafeaabbfeaeaefeaaaebaebaebaebaeb) 12

def no727 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebfeaabafeaabbfeaeaefeabfaebaebaebaebaeb) 12

def no728 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebfeaabafeafebafeaeaeaeaabaebaebaebaebaeb) 12

def no729 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebfeaabafeafebafeaeaeaeafebaebaebaebaebaeb) 12

def no730 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebfeaabafeafebafeaeaefeaaaebaebaebaebaebaeb) 12

def no731 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebfeaabafeafebafeaeaefeabfaebaebaebaebaebaeb) 12

def no732 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebfeaabafeafebfefeaeaeaeaabaebaebaebaebaebaeb) 12

def no733 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebfeaabafeafebfefeaeaeaeafebaebaebaebaebaebaeb) 12

def no734 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebfeaabafeafebfefeaeaefeaaaebaebaebaebaebaebaeb) 12

def no735 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebfeaabafeafebfefeaeaefeabfaebaebaebaebaebaebaeb) 12

def no736 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebfeaabfeaaafebfefeaeaeaeaabaebaebaebaebaebaebaeb) 12

def no737 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xfebfeaabfeaaafebfefeaeaeaeafebaebaebaebaebaebaebaeb) 12

def no738 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xfebfeaabfeaaafebfefeaeaefeaaaebaebaebaebaebaebaebaeb) 12

def no739 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xfebfeaabfeaaafebfefeaeaefeabfaebaebaebaebaebaebaebaeb) 12

def no740 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xfebfeaabfebfaafebfefeaeaeaeaabaebaebaebaebaebaebaebaeb) 12

def no741 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xfebfeaabfebfaafebfefeaeaeaeafebaebaebaebaebaebaebaebaeb) 12

def no742 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xfebfeaabfebfaafebfefeaeaefeaaaebaebaebaebaebaebaebaebaeb) 12

def no743 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xfebfeaabfebfaafebfefeaeaefeabfaebaebaebaebaebaebaebaebaeb) 12

def no744 : LOp :=
  .run [.go [] 0, .lev 19 my40] 12 (bs 52 0xfebfefebfaaab) 12

def no745 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebfefebfaafeb) 12

def no746 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfffafefeabaaaeb) 12

def no747 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfffafefeababfaeb) 12

def no748 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfffafefebfaaabaeb) 12

def no749 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfffafefebfaafebaeb) 12

def no750 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xffffefefeabaaaebaeb) 12

def no751 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xffffefefeababfaebaeb) 12

def no752 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xffffefefebfaaabaebaeb) 12

def no753 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xffffefefebfaafebaebaeb) 12

def no754 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaafebbfefefeabaaaebaebaeb) 9

def no755 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaafebbfefefeababfaebaebaeb) 12

def no756 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaafebbfefefebfaaabaebaebaeb) 12

def no757 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaafebbfefefebfaafebaebaebaeb) 12

def no758 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebbfafeffbfefefeabaaaebaebaebaeb) 12

def no759 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebbfafeffbfefefeababfaebaebaebaeb) 12

def no760 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebbfafeffbfefefebfaaabaebaebaebaeb) 12

def no761 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebbfafeffbfefefebfaafebaebaebaebaeb) 12

def no762 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaebfbfefefeabaaaebaebaebaebaeb) 9

def no763 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaaaababbfaaebfbfefefeababfaebaebaebaebaeb) 12

def no764 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaaaababbfaaebfbfefefebfaaabaebaebaebaebaeb) 12

def no765 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebaaaababbfaaebfbfefefebfaafebaebaebaebaebaeb) 12

def no766 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebaaaababbfaaffbfbfefefeabaaaebaebaebaebaebaeb) 12

def no767 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebaaaababbfaaffbfbfefefeababfaebaebaebaebaebaeb) 12

def no768 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebaaaababbfaaffbfbfefefebfaaabaebaebaebaebaebaeb) 12

def no769 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebaaaababbfaaffbfbfefefebfaafebaebaebaebaebaebaeb) 12

def no770 : LOp :=
  .run [.go [] 0, .lev 14 my41] 12 (bs 52 0xfebafeaababab) 12

def nl44 : List LOp :=
  [no672, no673, no674, no675, no676, no677, no678, no679, no680, no681, no682, no683, no684, no685, no686, no687, no688, no689, no690, no691, no692, no693, no694, no695,
    no696, no697, no698, no699, no700, no701, no702, no703, no704, no705, no706, no707, no708, no709, no710, no711, no712, no713, no714, no715, no716, no717, no718,
    no719, no720, no721, no722, no723, no724, no725, no726, no727, no728, no729, no730, no731, no732, no733, no734, no735, no736, no737, no738, no739, no740, no741,
    no742, no743, no744, no745, no746, no747, no748, no749, no750, no751, no752, no753, no754, no755, no756, no757, no758, no759, no760, no761, no762, no763, no764,
    no765, no766, no767, no768, no769, no770, no483, no484, no485, no486, no487, no488, no489]

def nk34 : Kind :=
  .fast nl44 nl10 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def nc78 : Cell :=
  ⟨[], 0, ns267, (List.flatten [[.go [1, 1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns268 np95 [1] ns269 ns270 5 ns271 nk34⟩

def ns272 : List Bool :=
  bs 268 0xaafebfebbfbfebaeaababbfefeffaefeffaefeaeffaeabfefeffaebabffefebabab

def ns273 : List Bool :=
  bs 110 0x2feaeffaafeabbfeabfaffbfabab

def ns274 : List Bool :=
  bs 190 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfebbffebabfaaab

def np96 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0], gs 36, [.lev 24 my37], gs 4, [.lev 3 my3, .go [] 0, .go [1, 1] 0, .ink 1 iy18, .ink 2 iy0, .ink 1 iy2]])

def nc79 : Cell :=
  ⟨[1], 0, ns272, (List.flatten [[.go [1] 0], gs 8, [.go [1] 0]]), .calm ns273 ns274 np96⟩

def ns275 : List Bool :=
  bs 220 0xaafebfebbfbfebaeaababbfefeffaefeffaefeaeffaeabfefeffaeb

def np97 : List Op :=
  (List.flatten [gs 17, [.go [1] 0], gs 7, [.go [1, 1, 2] 2, .lev 14 my8], gs 6, [.ink 1 iy15, .go [] 0]])

def na21 : SlowC :=
  ⟨ns185, np97, [1], ns19, (bs 56 0x7c07f01fdf001f), 2, ns20, nl3⟩

def np98 : List Op :=
  (List.flatten [gs 17, [.go [1] 0], gs 7, [.go [1, 1, 2] 2]])

def nm8 : Mark :=
  ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩

def ns276 : List Bool :=
  bs 82 0x3faffabbfeaeaeaaabfab

def ny29 : Key :=
  ⟨nm8, false, ns276, 120⟩

def np99 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3, .go [] 0, .go [] 0, .lev 2 my3, .go [1, 0] 2, .go [] 0, .go [1] 2, .ink 1 iy0, .go [] 0, .go [] 0]])

def na22 : SlowC :=
  ⟨ns197, np99, [1], (bs 38 0x3ffebfaaff), (bs 32 0x7c7ffc1f), 1, (bs 40 0xbfaaeabfeb), nl6⟩

def ny30 : Key :=
  ⟨nm0, false, (bs 60 0xaafffafeaefeaab), 133⟩

def nc80 : Cell :=
  ⟨[], 0, (bs 54 0x2abfebfafeffab), [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 30 0x2bffeaab) (List.flatten [gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])
    [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def no771 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x3faeffaaaabfaeb) 12

def no772 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3faeffaafeaabaeb) 12

def no773 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeffaafeafebaeb) 12

def no774 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeffafeaaaaebaeb) 12

def no775 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeffafeaabfaebaeb) 12

def no776 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeffafefeaabaebaeb) 12

def no777 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeffafefeafebaebaeb) 12

def no778 : LOp :=
  .run [.go [] 0, .lev 6 my3] 12 (bs 60 0xfebaaaabfebaaab) 9

def nl45 : List LOp :=
  [no771, no772, no773, no774, no775, no776, no777, no778, no649, no650, no70, no71, no72, no73, no74, no75, no76, no77, no78, no79, no80, no81, no82, no83, no84, no85,
    no86, no87, no88, no89, no90, no91, no92, no93, no94, no95, no96, no97]

def nk35 : Kind :=
  .fast nl45 nl2 (bs 16 0xbfeb) 3 0 1

def nc81 : Cell :=
  ⟨[], 0, (bs 58 0x2bfafefefebabab), (List.flatten [[.go [0, 3] 2], gs 8]), .turn (bs 58 0x2feffaaffbfabab) (bs 46 0x3ffffbffeaab) [.go [] 0] [1] (bs 44 0xffffefffabf)
    (bs 38 0x1f7fffffc0) 2 (bs 54 0x3faeffaaaaaaeb) nk35⟩

def nc82 : Cell :=
  ⟨[], 0, (bs 56 0xafebfabafeffab), [.go [] 0, .go [] 0, .go [0, 3] 2], .turn (bs 32 0xaaffbfab) (bs 46 0x3ffefefeffab) (List.flatten [[.go [] 0, .go [] 1, .go [] 0, .go
    [] 1], gs 4, [.ink 2 iy16, .go [] 0]]) [1] (bs 42 0x3ffeabfaaff) (bs 36 0x7c7ffdfff) 0 (bs 36 0xaaaeabfeb) nk4⟩

def nc83 : Cell :=
  ⟨[1], 0, (bs 56 0xaafffeafebabab), (gs 5), .turn (bs 40 0xaaffbfabab) (bs 36 0xafebfbfab) (List.flatten [gs 3, [.go [1] 2, .ink 1 iy7, .go [] 0]]) [1] (bs 26 0x3ffeabf)
    (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def np100 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 3, [.ink 1 iy1], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15], gs 5, [.go [] 1, .ink 2 iy0], gs 8, [.go [] 1], gs
    6, [.go [] 1, .ink 2 iy29], gs 19, [.go [1] 2, .lev 11 my1], gs 3, [.go [] 1], gs 6, [.ink 2 iy15], gs 3])

def na23 : SlowC :=
  ⟨ns206, np100, [1], ns36, (bs 58 0x1f7c07f1ffffc1f), 1, ns37, nl7⟩

def ns277 : List Bool :=
  bs 154 0x3ffeafebfbfebbfeaababbfeabfefefffeaabab

def ny31 : Key :=
  ⟨nm0, false, ns277, 120⟩

def np101 : List Op :=
  (List.flatten [gs 24, [.lev 13 my13, .lev 1 my3], gs 3, [.ink 1 iy18], gs 10, [.lev 6 my3], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 23])

def na24 : SlowC :=
  ⟨ns216, np101, [0, 3], ns56, ns57, 0, ns58, nl12⟩

def np102 : List Op :=
  (gs 24)

def ns278 : List Bool :=
  bs 144 0xaafebfefeaeaeaeffaebaffffffbfabaaaab

def ny32 : Key :=
  ⟨nm4, false, ns278, 162⟩

def nc84 : Cell :=
  ⟨[], 0, (bs 46 0x2afebafeffab), [.go [] 1, .go [] 0, .go [] 0, .go [1] 2], .turn (bs 48 0xaaffaaffbfab) (bs 28 0xfffaaab) [.go [] 0] [1] (bs 26 0x3ffeabf) (bs 20
    0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def nc85 : Cell :=
  ⟨[], 0, (bs 50 0x2bfaaafebabab), (List.flatten [gs 3, [.go [1] 2]]), .turn (bs 40 0xaaffbfabab) (bs 34 0x3faffbfab) [.go [] 0] [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f)
    1 (bs 34 0x2feabbfeb) nk11⟩

def nc86 : Cell :=
  ⟨[], 0, (bs 48 0xaafffafeffab), (List.flatten [[.go [1, 0] 2], gs 3]), .turn (bs 32 0xaaffbfab) (bs 30 0x3fbffeab) [.go [] 0, .go [1] 2, .go [] 0, .go [1] 2, .go [] 0]
    [1] (bs 60 0xfffaabfffbfbfeb) (bs 54 0x1f7c07ff7f07c0) 4 ns202 nk27⟩

def ns279 : List Bool :=
  bs 82 0x3faffbffeabfaffbfabab

def ns280 : List Bool :=
  bs 77 0x1fdfc1ffc07dfff1fc1f

def ns281 : List Bool :=
  bs 78 0x2feabbfeabfaffbfabab

def ns282 : List Bool :=
  bs 78 0x3fbf83ff80fbffe3f83e

def nc87 : Cell :=
  ⟨[1], 0, (bs 48 0xabffefebabab), (List.flatten [[.go [2] 2], gs 4]), .loop ns279 [1] ns280 (.go 1) ns281 (.f 0 ns282 1 ns281)⟩

def np103 : List Op :=
  (List.flatten [[.go [] 0, .ink 1 iy2, .go [] 0, .go [1, 1] 0, .lev 3 my3], gs 3, [.ink 1 iy1], gs 7, [.go [1, 1] 0], gs 4, [.ink 2 iy32], gs 19])

def na25 : SlowC :=
  ⟨ns232, np103, [0], ns61, ns62, 2, ns63, nl13⟩

def ns283 : List Bool :=
  bs 122 0x2abfefeffbfbfaffafeaaffbfaaabab

def ny33 : Key :=
  ⟨nm0, false, ns283, 127⟩

def ns284 : List Bool :=
  bs 70 0x2abfaffaebfafeffab

def nc88 : Cell :=
  ⟨[], 0, ns284, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) (bs 38 0x2bfbfefeab) (List.flatten [gs 3, [.go [] 1, .go [1] 3], gs 3]) [1] ns188 ns189 0
    ns190 nk26⟩

def ns285 : List Bool :=
  bs 66 0x2bfbfeaefefebabab

def ns286 : List Bool :=
  bs 92 0xfffabfbfebbfffaffbfabab

def ns287 : List Bool :=
  bs 87 0x7f7f07ff01f007f07f07ff

def ns288 : List Bool :=
  bs 76 0xfefe0ffe03efef80f80

def ns289 : List Bool :=
  bs 100 0xbfaabfebaabfebbfaffbfabab

def ns290 : List Bool :=
  bs 104 0xbffebfabfaaababbfaffbfabab

def ns291 : List Bool :=
  bs 108 0xbffebfabffeaababbfaffbfabab

def ns292 : List Bool :=
  bs 112 0xbffffaabfbfeaababbfaffbfabab

def ns293 : List Bool :=
  bs 116 0xbffffabfbfbfeaababbfaffbfabab

def ns294 : List Bool :=
  bs 128 0xfebaaaaaaabbfbfeaababbfaffbfabab

def ns295 : List Bool :=
  bs 84 0xbfbfeaababbfaffbfabab

def nl46 : List LOp :=
  [no449, no450, no451, no452, no453, no454, no455, no456, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470, no471, no472,
    no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk36 : Kind :=
  .fast nl46 nl10 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def nc89 : Cell :=
  ⟨[1, 1], 0, ns285, [.go [2] 2, .go [] 0, .go [] 0], .cross ns286 [1] ns287 (.turn 0 ns288 4) ns289 [.q 14 ns290 14, .q 14 ns291 14, .q 14 ns292 14, .q 14 ns293 14, .q
    14 ns294 13] 999 0 ns295 (bs 44 0xfebaaaaaaab) nk36⟩

def ns296 : List Bool :=
  bs 64 0xafeffababafeffab

def np104 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1, .go [] 0, .go [2] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 1 iy19], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc90 : Cell :=
  ⟨[1, 1], 0, ns296, [.go [] 0, .go [] 0, .go [0] 2], .turn (bs 32 0xaaffbfab) (bs 46 0x3faaefeaabab) np104 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns297 : List Bool :=
  bs 72 0xaafebfebfeafebabab

def nc91 : Cell :=
  ⟨[1], 0, ns297, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) (bs 44 0xafeffabbfab) [.go [] 0, .go [0] 2] [2, 3] (bs 48 0xfeabafffaeff) (bs 56
    0x7c7f07f7f7dfff) 0 (bs 56 0xaaaebfebabbfeb) nk28⟩

def no779 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xbffeabfffafefeb) 12

def no780 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbffeabffffefeaeb) 12

def no781 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbffeabffffefffaeb) 12

def no782 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbffebfabfaaaeffaeb) 12

def no783 : LOp :=
  .run [.go [] 0, .ink 2 iy18] 12 (bs 40 0xbffffaaaab) 12

def no784 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffeabfebfebaaaabaebaeb) 12

def nl47 : List LOp :=
  [no779, no780, no781, no782, no783, no175, no176, no177, no178, no179, no180, no181, no784]

def ny34 : Key :=
  ⟨nm0, true, (bs 48 0xbffeabfebfeb), 136⟩

def ns298 : List Bool :=
  bs 124 0xaaaeffaebbfbfeabfeaabfebafeffab

def ns299 : List Bool :=
  bs 104 0xaaaeffaebbfbfebfaffffeabab

def np105 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1] 0, .ink 1 iy1], gs 8, [.ink 2 iy16], gs 3, [.go [] 1], gs 8, [.lev 7 my1, .go [] 0, .go [] 1], gs 6, [.ink 2 iy15, .go [] 0, .go []
    0, .go [1] 2, .ink 1 iy7, .go [] 0]])

def nc92 : Cell :=
  ⟨[], 0, ns298, (gs 3), .turn (bs 32 0xaaffbfab) ns299 np105 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns300 : List Bool :=
  bs 128 0xaaaeffaebbfbfeabfeafebaaafebabab

def ns301 : List Bool :=
  bs 104 0xaaaeffaebbfbfebfbfaaaebfab

def np106 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy0], gs 10, [.lev 6 my3, .go [] 0, .go [1, 1] 0], gs 7, [.ink 2 iy15, .go [] 0, .go [] 1], gs 7, [.go [] 1], gs 12, [.lev 12 my27], gs 8,
    [.go [] 1, .ink 2 iy15], gs 3, [.go [1] 2, .ink 2 iy18]])

def nc93 : Cell :=
  ⟨[], 0, ns300, (gs 4), .turn (bs 40 0xaaffbfabab) ns301 np106 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns302 : List Bool :=
  bs 126 0x2aabbfebaefeffaaffaaaefffafeffab

def ns303 : List Bool :=
  bs 106 0x2aabbfebaefeffafeaaafebfeab

def np107 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy0, .go [] 0, .go [] 0, .ink 1 iy1], gs 6, [.ink 2 iy7], gs 4, [.lev 3 my3], gs 7, [.go [] 2, .lev 5
    my2, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc94 : Cell :=
  ⟨[], 0, ns302, (List.flatten [[.go [1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns303 np107 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns304 : List Bool :=
  bs 126 0x2aabbfebaefeffaaffaaafffefebabab

def ns305 : List Bool :=
  bs 100 0xaaaeffaebbfbfeabfebffeaab

def np108 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 1] 0, .lev 6 my3], gs 8, [.go [] 1, .ink 2 iy6, .go [] 0]])

def nc95 : Cell :=
  ⟨[1], 0, ns304, (gs 6), .turn (bs 50 0x2abfaffbfabab) ns305 np108 [1] ns77 ns78 1 ns79 nk12⟩

def no785 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xfebaaafeb) 12

def no786 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12

def no787 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xfebbfabfaeb) 12

def no788 : LOp :=
  .run [.go [] 0, .lev 3 my3] 12 (bs 32 0xbfaabfeb) 10

def nl48 : List LOp :=
  [no785, no786, no787, no788, no21]

def no789 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbfaabfebaaaabaeb) 10

def nl49 : List LOp :=
  [no785, no786, no787, no789]

def ny35 : Key :=
  ⟨nm0, true, (bs 32 0xbfaabfeb), 120⟩

def na26 : SlowC :=
  ⟨ns276, (List.flatten [gs 6, [.ink 1 iy15, .go [] 0]]), [1], ns19, (bs 56 0x7c07f01fdf001f), 2, ns20, nl3⟩

def no790 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 64 0xbffebffeaabaaaab) 12

def nl50 : List LOp :=
  [no98, no99, no100, no101, no102, no103, no104, no105, no106, no107, no108, no109, no110, no111, no112, no113, no114, no115, no116, no117, no118, no119, no120, no121,
    no122, no123, no124, no125, no126, no127, no128, no129, no130, no131, no790]

def ny36 : Key :=
  ⟨nm0, true, (bs 44 0xbffebffeaab), 133⟩

def ns306 : List Bool :=
  bs 348 0xbfbfeabfebaaffaebbfbfefeffaebbfbfeabfefeffaefeffaaffbfbfebbfbfefeffaefeffbfbfebfafeffab

def ns307 : List Bool :=
  bs 316 0xbfbfeabfebaaffaebbfbfefeffaebbfbfeabfefeffaefeffafebffebababafffaeaeaebfabfeaab

def np109 : List Op :=
  (List.flatten [gs 26, [.lev 14 my42], gs 5, [.ink 1 iy0], gs 6, [.lev 4 my3, .go [] 0, .go [] 0, .ink 1 iy18], gs 7, [.go [1, 1] 0, .lev 5 my3], gs 3, [.go [1, 1, 1]
    0], gs 12, [.go [1, 1, 1, 2] 2, .ink 2 iy59], gs 3, [.go [1] 3, .ink 1 iy2], gs 6, [.ink 2 iy60], gs 4, [.ink 1 iy1, .go [] 0, .go [] 0, .ink 1 iy1], gs 4, [.lev 3
    my43], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc96 : Cell :=
  ⟨[], 0, ns306, [.go [1, 1, 1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns307 np109 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns308 : List Bool :=
  bs 344 0xbfbfeabfebaaffaebbfbfefeffaebbfbfeabfefeffaefeffafebffebababafffaeaeaebfabafefefebabab

def ns309 : List Bool :=
  bs 322 0x2feffaaffaeabfebaefeffbfbfebaefeffaaffbfbfebbfbfebfafffaeaeaffaaabffefefffeafeaab

def np110 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy1], gs 4, [.ink 1 iy0], gs 4, [.ink 1 iy10], gs 5, [.go [1, 1] 0], gs 16, [.lev 12 my44], gs 3,
    [.go [1, 1, 1] 0], gs 38, [.lev 22 my45], gs 8, [.ink 2 iy58], gs 7, [.ink 2 iy6], gs 8, [.go [1] 0, .ink 2 iy34], gs 8, [.lev 5 my3, .go [] 0, .go [1, 1, 2] 2], gs
    8, [.go [1] 3, .ink 2 iy14], gs 9, [.ink 2 iy15, .go [] 0, .go [1] 2, .ink 1 iy18]])

def nc97 : Cell :=
  ⟨[1, 1], 0, ns308, (gs 9), .turn (bs 58 0x2feffaaffbfabab) ns309 np110 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns310 : List Bool :=
  bs 342 0x2feffaaffaeabfebaefeffbfbfebaefeffaaffbfbfebbfbfebfafffaeaeaebffebababafeaebfabafeffab

def ns311 : List Bool :=
  bs 322 0x2feffaaffaeabfebaefeffbfbfebaefeffaaffbfbfebbfbfebfafffaeaeaffafeabfbffeabafeffab

def np111 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy1, .go [] 0, .go [1, 1] 0], gs 3, [.ink 1 iy10], gs 6, [.ink 2 iy0], gs 5, [.ink 1 iy6], gs 26, [.lev 14 my13], gs 4, [.ink 2 iy7], gs 5,
    [.go [1, 1, 1] 0], gs 8, [.lev 8 my46], gs 4, [.ink 1 iy1], gs 7, [.ink 2 iy6], gs 5, [.ink 1 iy0], gs 5, [.ink 2 iy7], gs 10, [.ink 1 iy26, .go [] 0, .go [1] 0], gs
    6, [.ink 2 iy15, .go [] 0, .go [] 0, .go [1, 2] 2, .ink 1 iy18, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 2 iy15, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.go [1]
    3], gs 15])

def nc98 : Cell :=
  ⟨[1, 1], 0, ns310, (gs 3), .turn (bs 32 0xaaffbfab) ns311 np111 [1] ns49 ns50 0 ns51 nk8⟩

def ns312 : List Bool :=
  bs 350 0x2feffaaffaeabfebaefeffbfbfebaefeffaaffbfbfebbfbfeabfefeffaefeffbfbfebbfbfefefffeafebabab

def ns313 : List Bool :=
  bs 322 0x2feffaaffaeabfebaefeffbfbfebaefeffaaffbfbfebbfbfebfafffaeaeaebffebababafeaebfbfab

def np112 : List Op :=
  (List.flatten [gs 8, [.ink 1 iy61], gs 5, [.ink 1 iy0], gs 6, [.lev 4 my3, .go [] 0, .go [] 0, .ink 1 iy18], gs 7, [.go [1, 1] 0, .lev 5 my3], gs 3, [.go [1, 1, 1] 0],
    gs 12, [.go [1, 1, 1, 2] 2, .ink 2 iy59], gs 3, [.go [1] 3, .ink 1 iy2], gs 6, [.ink 2 iy60], gs 4, [.ink 1 iy1, .go [] 0, .go [] 0, .ink 1 iy1], gs 4, [.lev 3 my43],
    gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc99 : Cell :=
  ⟨[1], 0, ns312, (List.flatten [[.go [1, 1] 0], gs 4]), .turn (bs 40 0xaaffbfabab) ns313 np112 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns314 : List Bool :=
  bs 274 0x2feffaaffaeabfebaefeffbfbfebaefeffaaffbfbfebbfbfeabfefeffaefeffbfbfeb

def na27 : SlowC :=
  ⟨(bs 60 0xaafffafeaefeaab), [.go [] 0, .go [] 0, .lev 2 my3, .go [1, 0] 2, .go [] 0, .go [1] 2, .ink 1 iy0, .go [] 0, .go [] 0], [1], (bs 38 0x3ffebfaaff), (bs 32
    0x7c7ffc1f), 1, (bs 40 0xbfaaeabfeb), nl6⟩

def ny37 : Key :=
  ⟨nm0, false, (bs 42 0x2abffebffeb), 120⟩

def np113 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15], gs 5, [.go [] 1, .ink 2 iy0], gs 8, [.go [] 1], gs 6, [.go [] 1, .ink 2
    iy29], gs 19, [.go [1] 2, .lev 11 my1], gs 3, [.go [] 1], gs 6, [.ink 2 iy15], gs 3])

def na28 : SlowC :=
  ⟨ns277, np113, [1], ns36, (bs 58 0x1f7c07f1ffffc1f), 1, ns37, nl7⟩

def np114 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15], gs 5, [.go [] 1, .ink 2 iy0], gs 8, [.go [] 1], gs 6, [.go [] 1, .ink 2
    iy29], gs 19, [.go [1] 2]])

def ny38 : Key :=
  ⟨nm2, false, (bs 60 0xfffaabfbfaefeab), 120⟩

def ns315 : List Bool :=
  bs 298 0x2feffbfbfaffaaffbfbfefefebfebaefeffaebbfbfefeffaeabfebbfbfebaaffaebfafeffab

def ns316 : List Bool :=
  bs 266 0x2feffbfbfaffaaffbfbfefefebfebaefeffaebbfbfefeffaeabfebbfbfffaaefeab

def np115 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0], gs 5, [.ink 2 iy19], gs 4, [.lev 3 my3, .go [] 0, .go [1, 1] 0], gs 5, [.ink 1 iy19], gs 4, [.lev 3 my3], gs 24, [.lev 13 my47], gs
    25, [.go [1, 1, 2] 2, .lev 14 my48], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy62], gs 3, [.ink 1 iy1], gs 3, [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7,
    .go [] 0]])

def nc100 : Cell :=
  ⟨[], 0, ns315, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns316 np115 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns317 : List Bool :=
  bs 294 0x2feffbfbfaffaaffbfbfefefebfebaefeffaebbfbfefeffaeabfebbfbfffaaeaefefebabab

def ns318 : List Bool :=
  bs 256 0xbfbfefefebfeabfefeffbfbfaffaebbfbfebaefeffbfbfffaaeafffeaaaaaaab

def np116 : List Op :=
  (List.flatten [gs 8, [.lev 5 my3, .go [] 0, .go [] 0, .lev 2 my3, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .ink 1 iy1], gs 26, [.lev 14 my6], gs 8, [.ink 2 iy6], gs 37,
    [.go [1, 1, 2] 2, .lev 20 my15], gs 24, [.lev 13 my13], gs 6, [.lev 4 my3], gs 6, [.ink 2 iy7], gs 5])

def ns319 : List Bool :=
  bs 124 0xfffaaaabfbfbfebfebfbfbfbfabfaeb

def ns320 : List Bool :=
  bs 118 0x1f7df7ffff07ff07c7fff7f7ffdfff

def ns321 : List Bool :=
  bs 118 0x2aabaaaeaeafeaaaefeaeaaaaebaeb

def no791 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2aabaaaeaeafeaaaefeaeaabfaebaeb) 12

def no792 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2aabaaaeaeafeaaaefeaefeaabaebaeb) 12

def no793 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2aabaaaeaeafeaaaefeaefeafebaebaeb) 12

def no794 : LOp :=
  .run [.go [] 0, .lev 6 my3] 12 (bs 84 0xaaaeaabababfaaabbffeb) 12

def no795 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xaaaeaabababffeafebbfeb) 12

def no796 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xaaaeaababbfaaaafeffbfeb) 12

def no797 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xaaaeaababbfabfaaaebfbfeb) 12

def no798 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xaaaeaababbfabfaaaffbfbfeb) 12

def no799 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xaaaeaababbfabfbfaaffbfbfeb) 12

def no800 : LOp :=
  .run [.go [] 0, .ink 1 iy6] 12 (bs 68 0xaaaeaababbfbfbfab) 12

def no801 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xaaaeaababbfbfbffeb) 12

def no802 : LOp :=
  .run [.go [] 0, .ink 1 iy63] 12 (bs 30 0x2feaaaeb) 11

def nl51 : List LOp :=
  [no791, no792, no793, no794, no795, no796, no797, no798, no799, no800, no801, no802, no267, no268]

def nk37 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl51 1

def nc101 : Cell :=
  ⟨[1, 1], 0, ns317, (List.flatten [[.go [1, 1, 1] 0], gs 7]), .turn (bs 58 0x2feffaaffbfabab) ns318 np116 [1] ns319 ns320 0 ns321 nk37⟩

def ns322 : List Bool :=
  bs 292 0xbfbfefefebfeabfefeffbfbfaffaebbfbfebaefeffbfbfebaaffaefefffeabababafeffab

def ns323 : List Bool :=
  bs 272 0xbfbfefefebfeabfefeffbfbfaffaebbfbfebaefeffbfbfebaaffaefefffffaaaabab

def np117 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .go [1, 1, 1] 0, .ink 1 iy1], gs 9, [.go [1, 1, 1] 0], gs 16, [.lev 14 my44], gs 3, [.ink 1 iy1], gs 15, [.ink 1 iy64], gs 6, [.ink
    1 iy16], gs 7, [.ink 1 iy6], gs 5, [.go [1, 2] 2, .ink 2 iy6], gs 6, [.ink 2 iy5], gs 6, [.ink 2 iy7], gs 9, [.ink 2 iy6], gs 21])

def ns324 : List Bool :=
  bs 164 0xfebfefffbfabbfefeaeffbfabfaebaebaebaebaeb

def ns325 : List Bool :=
  bs 158 0x1f7df7df7df7df7df7ffff1fc1ffc7f07ff1fc1f

def ns326 : List Bool :=
  bs 166 0x2feabbfefeaeffbfabbfeaaaaebaebaebaebaebaeb

def nk38 : Kind :=
  .third ⟨bs 94 0x2feabbfefeaeffbfabbfeaaa, bs 120 0xabbfaaeffbfabbfefeaeffbfabfaeb, bs 119 0x3efbeffffe3f83ff8fe0ffe3f83efe⟩ [] 10

def nc102 : Cell :=
  ⟨[1, 1], 0, ns322, (gs 3), .turn (bs 32 0xaaffbfab) ns323 np117 [1] ns324 ns325 1 ns326 nk38⟩

def ns327 : List Bool :=
  bs 300 0xbfbfefefebfeabfefeffbfbfaffaebbfbfebaefeffbfbfebaaffaefeffaeabfebfeafebabab

def ns328 : List Bool :=
  bs 272 0xbfbfefefebfeabfefeffbfbfaffaebbfbfebaefeffbfbfebaaffaefefffeababbfab

def np118 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1, 1] 0], gs 4, [.ink 1 iy65], gs 3, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 6, [.lev 4 my3], gs 34, [.lev 18 my49], gs 25,
    [.go [1, 1, 2] 2, .lev 14 my48], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy62], gs 3, [.ink 1 iy1], gs 3, [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go
    [] 0]])

def nc103 : Cell :=
  ⟨[1], 0, ns327, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns328 np118 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns329 : List Bool :=
  bs 260 0xbfbfefefebfeabfefeffbfbfaffaebbfbfebaefeffbfbfebaaffaefeffaeabfeb

def np119 : List Op :=
  (List.flatten [[.lev 1 my3], gs 3, [.ink 1 iy18], gs 10, [.lev 6 my3], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 23])

def na29 : SlowC :=
  ⟨ns278, np119, [0, 3], ns56, ns57, 0, ns58, nl12⟩

def ns330 : List Bool :=
  bs 124 0xaafebfefeaeaeaeffaebaffffffbfab

def ny39 : Key :=
  ⟨nm0, false, ns330, 152⟩

def ns331 : List Bool :=
  bs 76 0xfebfefffbfabfaebaeb

def ns332 : List Bool :=
  bs 70 0x1f7df7df7ffff1fc1f

def ns333 : List Bool :=
  bs 78 0x2feabbfeaaaaebaebaeb

def nk39 : Kind :=
  .third ⟨bs 42 0x2feabbfeaaa, bs 68 0xabbfaaeffbfabfaeb, bs 67 0x3efbeffffe3f83efe⟩ [] 4

def nc104 : Cell :=
  ⟨[], 0, (bs 56 0xbfbfebfafeffab), [.go [1, 2] 2, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 46 0x3faffabfeaab) (gs 9) [1] ns331 ns332 1 ns333 nk39⟩

def ns334 : List Bool :=
  bs 74 0x3faffabafefefebabab

def ns335 : List Bool :=
  bs 66 0x3fabfafebfbfefeab

def np120 : List Op :=
  (List.flatten [gs 4, [.go [] 1, .go [] 0, .go [] 1, .go [] 0, .go [1] 2, .ink 2 iy37, .go [] 0, .go [1] 2, .go [] 0, .go [] 1], gs 3, [.ink 1 iy51], gs 5, [.go [1] 2,
    .lev 4 my3, .go [] 0]])

def nc105 : Cell :=
  ⟨[2], 2, ns334, (List.flatten [[.go [1] 3], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns335 np120 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns336 : List Bool :=
  bs 72 0xfebfeaebfabafeffab

def ns337 : List Bool :=
  bs 66 0x3faabfabfaebfebab

def np121 : List Op :=
  (List.flatten [gs 3, [.go [] 1], gs 6, [.go [] 1, .ink 1 iy9], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc106 : Cell :=
  ⟨[2], 2, ns336, [.go [] 0, .go [] 0, .go [1] 3], .turn (bs 32 0xaaffbfab) ns337 np121 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def no803 : LOp :=
  .far 0 (bs 53 0xf8fe0ffe3f83e) [1] (bs 60 0xbfaaeffbfabbfeb)

def nl52 : List LOp :=
  [no803]

def nk40 : Kind :=
  .fast [] nl52 (bs 60 0xbfaaeffbfabbfeb) 0 0 1

def nc107 : Cell :=
  ⟨[1], 0, (bs 58 0x2fefffeafebabab), (List.flatten [[.go [2] 2], gs 4]), .turn (bs 40 0xaaffbfabab) (bs 52 0xfebfeaebfbfab) (gs 3) [1] (bs 58 0x3faffbffefeaeff) (bs 52
    0x7c7f07ff1fc1f) 1 (bs 60 0xbfaaeffbfabbfeb) nk40⟩

def np122 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 7, [.go [1, 1] 0], gs 4, [.ink 2 iy32], gs 19])

def na30 : SlowC :=
  ⟨ns283, np122, [0], ns61, ns62, 2, ns63, nl13⟩

def no804 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x3faefefebbfbfaffaaffaaaabaebaebaebaebaebaeb) 12

def nl53 : List LOp :=
  [no351, no352, no353, no804]

def ny40 : Key :=
  ⟨nm1, true, (bs 34 0x3faefefeb), 120⟩

def ns338 : List Bool :=
  bs 132 0xaafebfeabfefeffaebaaffaebfafeffab

def ns339 : List Bool :=
  bs 100 0xaafebfeabfefeffaffaaefeab

def ns340 : List Bool :=
  bs 68 0xfebffebaebffebfeb

def ns341 : List Bool :=
  bs 70 0x1f7c7fff007fff07ff

def ns342 : List Bool :=
  bs 70 0x2fefeaaaeaeaaffaeb

def no805 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2fefeaaaeaffaaffaeb) 12

def no806 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2fefeaafeaaffaaffaeb) 12

def no807 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2fefeaafffaaffaaffaeb) 12

def no808 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2fefffafeffaaffaaffaeb) 12

def no809 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feffffefeffaaffaaffaeb) 12

def no810 : LOp :=
  .run [.go [] 0, .ink 2 iy34] 12 (bs 64 0xfebaaabfaabfebab) 8

def nl54 : List LOp :=
  [no805, no806, no807, no808, no809, no810, no380, no381, no382, no383, no384, no385, no386, no387, no388, no389, no390, no391, no392, no393, no394, no395, no396]

def nk41 : Kind :=
  .fast nl54 nl20 (bs 80 0xbfaabfebaaabbfbffeab) 0 3 1

def nc108 : Cell :=
  ⟨[], 0, ns338, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns339 (List.flatten [gs 3, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy4, .go [] 0, .go [1,
    0] 3, .go [] 0]]) [1, 3] ns340 ns341 0 ns342 nk41⟩

def ns343 : List Bool :=
  bs 128 0xaafebfeabfefeffaffaaeaefefebabab

def ns344 : List Bool :=
  bs 98 0x2abfaffafebfabfebfbfaaaab

def np123 : List Op :=
  (List.flatten [gs 4, [.lev 3 my3], gs 4, [.go [1, 1] 0, .ink 1 iy66], gs 3, [.go [] 1, .go [1] 3], gs 3])

def nc109 : Cell :=
  ⟨[1, 1], 0, ns343, (List.flatten [[.go [1] 0], gs 7]), .turn (bs 58 0x2feffaaffbfabab) ns344 np123 [1] ns188 ns189 0 ns190 nk26⟩

def ns345 : List Bool :=
  bs 126 0x2abfaffaaffbfbfebfeabababafeffab

def ns346 : List Bool :=
  bs 106 0x2abfaffaaffbfbfebfffaaaabab

def np124 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .go [1] 0, .ink 1 iy1], gs 15, [.go [1, 1] 0, .lev 9 my50], gs 3, [.go [] 1, .go [1] 3], gs 3])

def nc110 : Cell :=
  ⟨[1, 1], 0, ns345, (gs 3), .turn (bs 32 0xaaffbfab) ns346 np124 [1] ns188 ns189 0 ns190 nk26⟩

def ns347 : List Bool :=
  bs 134 0x2abfaffaaffbfbfebaeabfebfeafebabab

def ns348 : List Bool :=
  bs 106 0x2abfaffaaffbfbfebfeababbfab

def np125 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 4, [.go [1, 1] 0, .ink 1 iy67], gs 3, [.go [] 1, .go [1] 3], gs 3])

def nc111 : Cell :=
  ⟨[1], 0, ns347, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns348 np125 [1] ns188 ns189 0 ns190 nk26⟩

def ns349 : List Bool :=
  bs 94 0x2abfaffaaffbfbfebaeabfeb

def nl55 : List LOp :=
  [no183, no184, no185, no186, no187, no188, no189, no190, no191, no192, no193, no194, no195, no196, no197, no198, no199, no200, no201, no202, no203, no204, no205, no206,
    no207, no208, no209, no210, no211, no212, no213, no214, no215, no216, no217, no218, no219, no220, no221, no222, no223, no224, no225, no226, no227, no228, no229,
    no230, no231, no232, no233, no234, no235, no236, no237, no238, no239, no240, no241, no242, no243, no244, no245, no246, no247, no248, no249, no250, no251, no252,
    no253, no254, no255, no256, no257, no258, no259, no260, no261, no262, no263, no264, no265]

def nl56 : List LOp :=
  [no183, no184, no185, no186, no187, no188, no189, no190, no191, no192, no193, no194, no195, no196, no197, no198, no199, no200, no201, no202, no370]

def ns350 : List Bool :=
  bs 154 0x2aabbfebaefeffaaffaefeffaaffaebfafeffab

def ns351 : List Bool :=
  bs 110 0x2afebaabfeaeaaaeaeaeaaaefeab

def np126 : List Op :=
  (List.flatten [gs 9, [.ink 2 iy6], gs 16, [.lev 9 my3], gs 3, [.ink 1 iy5], gs 4, [.ink 1 iy5], gs 10, [.lev 6 my3, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 3, [.go
    [1, 3] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.ink 1 iy1, .go [] 0, .go [] 1], gs 3, [.go [] 1, .ink 1 iy6], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc112 : Cell :=
  ⟨[], 0, ns350, [.go [1] 0, .go [] 0, .go [1, 1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns351 np126 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns352 : List Bool :=
  bs 138 0x2afebaabfeaeaaaeaeaeaaaeaefefebabab

def ns353 : List Bool :=
  bs 112 0xabfaeaaffabaaababffffeaaaaab

def np127 : List Op :=
  (List.flatten [gs 8, [.lev 5 my3], gs 16, [.lev 9 my3], gs 3, [.ink 1 iy5], gs 4, [.ink 1 iy5], gs 10, [.lev 6 my3, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 3, [.go
    [1, 3] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.ink 1 iy1, .go [] 0, .go [] 1], gs 3, [.go [] 1, .ink 1 iy6], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc113 : Cell :=
  ⟨[1, 1, 1, 1, 1], 0, ns352, (gs 8), .turn (bs 58 0x2feffaaffbfabab) ns353 np127 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns354 : List Bool :=
  bs 136 0xabfaeaaffabaaabababaaabababafeffab

def ns355 : List Bool :=
  bs 116 0xabfaeaaffabaaababababfaaaabab

def np128 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 27, [.go [] 2, .lev 15 my51, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc114 : Cell :=
  ⟨[1, 1, 1, 1, 1], 0, ns354, (gs 3), .turn (bs 32 0xaaffbfab) ns355 np128 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns356 : List Bool :=
  bs 156 0xaaaeffaebbfbfeabfebbfbfeabfebfeafebabab

def ns357 : List Bool :=
  bs 116 0xabfaeaaffabaaabababaaababbfab

def np129 : List Op :=
  (List.flatten [gs 9, [.go [] 2, .ink 1 iy68, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc115 : Cell :=
  ⟨[1], 0, ns356, (List.flatten [gs 4, [.go [1, 1, 1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns357 np129 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns358 : List Bool :=
  bs 116 0xaaaeffaebbfbfeabfebbfbfeabfeb

def nl57 : List LOp :=
  [no21]

def no811 : LOp :=
  .far 0 (bs 29 0xf8fff80) [2] (bs 44 0xfebbfeabfeb)

def no812 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaaaababbfeabfeb) 9

def no813 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebafeaababbfeabfeb) 12

def no814 : LOp :=
  .run [.go [] 0, .ink 1 iy69] 12 (bs 42 0x2feaafffeab) 10

def nl58 : List LOp :=
  [no21, no811, no812, no813, no814, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no671]

def ns359 : List Bool :=
  bs 154 0x2abfaffaefeffaebaaaeaeffaaffaebfafeffab

def ns360 : List Bool :=
  bs 122 0x2abfaffaefeffaebaaaffaeaaaefeab

def np130 : List Op :=
  (List.flatten [gs 8, [.go [1, 1, 1] 0, .ink 2 iy6], gs 24, [.lev 13 my13, .go [] 0, .go [] 0, .ink 1 iy18], gs 9, [.go [0] 2, .lev 6 my3], gs 5, [.go [1] 2, .ink 2 iy0,
    .go [] 0, .ink 1 iy5, .go [] 0]])

def nc116 : Cell :=
  ⟨[], 0, ns359, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns360 np130 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns361 : List Bool :=
  bs 150 0x2abfaffaefeffaebaaaffaeaaaeaefefebabab

def ns362 : List Bool :=
  bs 124 0xaafebfebbfbfebaefeabffffeaaaaab

def np131 : List Op :=
  (List.flatten [gs 7, [.go [1, 1, 1] 0, .lev 5 my3], gs 24, [.lev 13 my13, .go [] 0, .go [] 0, .ink 1 iy18], gs 9, [.go [0] 2, .lev 6 my3], gs 5, [.go [1] 2, .ink 2 iy0,
    .go [] 0, .ink 1 iy5, .go [] 0]])

def nc117 : Cell :=
  ⟨[1, 1], 0, ns361, (gs 8), .turn (bs 58 0x2feffaaffbfabab) ns362 np131 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns363 : List Bool :=
  bs 148 0xaafebfebbfbfebaeaabfebaaabababafeffab

def ns364 : List Bool :=
  bs 128 0xaafebfebbfbfebaeaabfebabfaaaabab

def np132 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 7, [.go [1, 1, 1] 0], gs 24, [.lev 17 my52], gs 3, [.go [1] 2, .ink 1 iy10], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy27], gs
    3, [.ink 1 iy1], gs 3, [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc118 : Cell :=
  ⟨[1, 1], 0, ns363, (gs 3), .turn (bs 32 0xaaffbfab) ns364 np132 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns365 : List Bool :=
  bs 156 0xaafebfebbfbfebaeaababbfeabfebfeafebabab

def ns366 : List Bool :=
  bs 128 0xaafebfebbfbfebaeaabfebaaababbfab

def np133 : List Op :=
  (List.flatten [gs 4, [.go [1, 1, 1] 0], gs 6, [.ink 1 iy70], gs 3, [.go [1] 2, .ink 1 iy10], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy27], gs 3, [.ink 1 iy1], gs 3,
    [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc119 : Cell :=
  ⟨[1], 0, ns365, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns366 np133 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns367 : List Bool :=
  bs 116 0xaafebfebbfbfebaeaababbfeabfeb

def nl59 : List LOp :=
  [no133, no134, no135, no136, no137, no138, no139, no140, no141, no142, no143, no144, no145, no146, no147, no148, no149, no150, no151, no152, no153, no154, no155, no156,
    no157, no158, no159, no160, no161, no162, no163, no164, no165, no166, no167, no168, no169, no170, no171, no172, no173, no174, no175, no176, no177, no178, no179,
    no180, no181, no182, no183, no184, no185, no186, no187, no188, no189, no190, no191, no192, no193, no194, no195, no196, no197, no198, no199, no200, no201, no202,
    no203, no204, no205, no206, no207, no208, no209, no210, no211, no212, no213, no214, no215, no216, no217, no218, no219, no220, no221, no222, no223, no224, no225,
    no226, no227, no228, no229, no230, no231, no232, no233, no234, no235, no236, no237, no238, no239, no240, no241, no242, no243, no244, no245, no246, no247, no248,
    no249, no250, no251, no252, no253, no254, no255, no256, no257, no258, no259, no260, no261, no262, no263, no264, no265]

def no815 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbffeabfebbfbfaeaaaaebaebaebaeb) 12

def nl60 : List LOp :=
  [no133, no134, no135, no136, no137, no138, no139, no140, no141, no142, no143, no144, no145, no815]

def ny41 : Key :=
  ⟨nm0, true, (bs 58 0x2fffaaffaefefeb), 120⟩

def na31 : SlowC :=
  ⟨(bs 42 0x2abffebffeb), [.go [1, 0] 2, .go [] 0, .go [1] 2, .ink 1 iy0, .go [] 0, .go [] 0], [1], (bs 38 0x3ffebfaaff), (bs 32 0x7c7ffc1f), 1, (bs 40 0xbfaaeabfeb),
    nl6⟩

def nl61 : List LOp :=
  [no270, no271, no272, no273, no274, no21, no811, no812, no813, no814, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19,
    no671]

def ns368 : List Bool :=
  bs 254 0x2abfaffaefeffaebaaaeaeffaaffaeabfaaeaeffaebaaffaefeffaebfafeffab

def ns369 : List Bool :=
  bs 218 0x2abfaffaefeffaebaaaeaeffaaffaeabfaaeaeffaffaaeaffaefeab

def np134 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 iy71, .go [] 0, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy72], gs 4, [.ink 1
    iy5], gs 3, [.go [1, 1, 1] 0, .lev 3 my1], gs 7, [.go [] 1, .go [1] 3], gs 3])

def ns370 : List Bool :=
  bs 146 0x3ffeabfaaffbfbfaaeffbfbfeabfefeffaaff

def ns371 : List Bool :=
  bs 140 0x7c7ffc07ff1fff01ffc7f07c1ffc7ffdfff

def ns372 : List Bool :=
  bs 140 0xaaaeabfefefeabbfefeffaaffbfbfeabfeb

def no816 : LOp :=
  .run [.go [] 0, .ink 1 iy73] 12 (bs 10 0x3eb) 13

def nl62 : List LOp :=
  [no816, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk42 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl62 1

def nc120 : Cell :=
  ⟨[], 0, ns368, [.go [1] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns369 np134 [1] ns370 ns371 0 ns372 nk42⟩

def ns373 : List Bool :=
  bs 246 0x2abfaffaefeffaebaaaeaeffaaffaeabfaaeaeffaffaaeaffaeaefefebabab

def ns374 : List Bool :=
  bs 220 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebfebfbfabfaaaab

def np135 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .lev 3 my3, .lev 1 my3], gs 9, [.go [1] 0], gs 3, [.go [1, 1] 0], gs 31, [.go [1, 1, 1] 0], gs 24, [.lev 36 my53], gs 3, [.go [1] 2,
    .ink 1 iy10], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy27], gs 3, [.ink 1 iy1], gs 3, [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc121 : Cell :=
  ⟨[1, 1, 1], 0, ns373, (gs 8), .turn (bs 58 0x2feffaaffbfabab) ns374 np135 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns375 : List Bool :=
  bs 244 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebfeababfebababafeffab

def ns376 : List Bool :=
  bs 224 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebfeabbfaaaaaabab

def np136 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 6, [.lev 4 my3, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy4, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy10], gs 8, [.go
    [1, 1, 1] 0, .ink 2 iy6], gs 24, [.lev 13 my13, .go [] 0, .go [] 0, .ink 1 iy18], gs 9, [.go [0] 2, .lev 6 my3], gs 5, [.go [1] 2, .ink 2 iy0, .go [] 0, .ink 1 iy5,
    .go [] 0]])

def nc122 : Cell :=
  ⟨[1, 1, 1], 0, ns375, (gs 3), .turn (bs 32 0xaaffbfab) ns376 np136 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns377 : List Bool :=
  bs 256 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebaeabfebbfbfebfeafebabab

def ns378 : List Bool :=
  bs 224 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebfeababfebabbfab

def np137 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy72], gs 6, [.ink 2 iy7], gs 5, [.go [1, 1] 0, .lev 4 my3], gs 4, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy72], gs 4, [.ink 1 iy5], gs
    3, [.go [1, 1, 1] 0, .lev 3 my1], gs 7, [.go [] 1, .go [1] 3], gs 3])

def nc123 : Cell :=
  ⟨[1], 0, ns377, (List.flatten [gs 4, [.go [1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns378 np137 [1] ns370 ns371 0 ns372 nk42⟩

def ns379 : List Bool :=
  bs 216 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebaeabfebbfbfeb

def np138 : List Op :=
  (List.flatten [gs 3, [.go [] 1], gs 6, [.ink 2 iy15], gs 3])

def na32 : SlowC :=
  ⟨(bs 60 0xfffaabfbfaefeab), np138, [1], ns36, (bs 58 0x1f7c07f1ffffc1f), 1, ns37, nl7⟩

def nl63 : List LOp :=
  [no275, no276, no277, no278, no279, no280, no281, no282, no283, no284, no285, no286, no287, no288, no289, no290, no291, no292, no293, no294, no13, no14, no15, no16,
    no17, no18, no19, no671]

def ns380 : List Bool :=
  bs 276 0xaafebfefeffaaffbfbfafeababbfebaefeffbfbfebaefeffbfbfebaeabfebfafeffab

def ns381 : List Bool :=
  bs 252 0xaafebfefeffaaffbfbfafeababbfebaefeffbfbfebaefeffbfbfebaebffeaab

def np139 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1, 1] 0], gs 26, [.lev 15 my6], gs 8, [.ink 2 iy6], gs 13, [.go [1] 0], gs 20, [.lev 18 my15, .go [] 0,
    .go [] 0, .ink 1 iy1, .go [] 0, .go [] 0, .go [1] 0, .ink 1 iy1], gs 20, [.lev 11 my54], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy74], gs 6, [.lev 4 my3], gs 9, [.go [1]
    2, .lev 6 my3, .go [] 0]])

def nc124 : Cell :=
  ⟨[], 0, ns380, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns381 np139 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns382 : List Bool :=
  bs 280 0xaafebfefeffaaffbfbfafeababbfebaefeffbfbfebaefeffbfbfebaebfafefefebabab

def ns383 : List Bool :=
  bs 242 0x2abfaffbfbfeabfefefebfaaffaeaaffabafeaeaaffabafeaeafffbffeaab

def np140 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 13, [.go [1] 0], gs 20, [.lev 18 my15, .go [] 0, .go [] 0, .ink 1 iy1, .go [] 0, .go [] 0, .go [1] 0, .ink 1 iy1], gs 24, [.lev
    13 my55], gs 4, [.go [1] 0, .go [] 0, .go [] 0, .ink 1 iy15], gs 7, [.ink 2 iy0], gs 3])

def ns384 : List Bool :=
  bs 126 0x2abffebfababfbfffffeaaffffebffeb

def ns385 : List Bool :=
  bs 126 0x1f7c007c1fc1f07f7c7f07ffc1f7dfff

def ns386 : List Bool :=
  bs 126 0x2aabfeabfefeaeffaefefebbffeffaeb

def no817 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feabfeabfefeaeffaefeaebaafeffaeb) 12

def no818 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feabfeabfefeaeffaefeaebafefeffaeb) 12

def no819 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 108 0xbfaaffaaffbfabbfebbffebfeab) 12

def no820 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaaffaaffbfabbfebbffebfefeb) 12

def no821 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfaaffaaffbfabbfebbffffafeaeb) 12

def no822 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaaffaaffbfabbfebbffffafffaeb) 12

def no823 : LOp :=
  .far 0 (bs 113 0xfbe003e000fe00fe0ffe3ffe3ffe) [1] (bs 120 0xfebafffaafefebfeabfebbffeffaeb)

def no824 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebafffafefefebfeabfebaafeffaeb) 12

def no825 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebafffafefefebfeabfebafefeffaeb) 12

def no826 : LOp :=
  .far 2 (bs 137 0xfbe03ff83ef8fff80f83ffbfff80fe0f80) [4] (bs 168 0xbfaabfebaafebbfeaaaefefebfeabfffaaefeffaeb)

def no827 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 142 0x2feaaffaeabfaeffaaabbfbfaffaafffefeb) 12

def no828 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x2feaaffaeabfaeffaaabbfbfaffafeaafeaeb) 12

def no829 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x2feaaffaeabfaeffaaabbfbfaffafeaafffaeb) 12

def no830 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x2feaaffaeabfaeffaaabbfbfaffafffafeffaeb) 12

def no831 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x2feaaffaeabfaeffaaabbfbfaffaffffefeffaeb) 12

def no832 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 132 0xbffeabfebafeffbfebfbfeaeaaaafebab) 12

def no833 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbffeabfebafeffbfebfbfeaeaaaafebfeb) 12

def no834 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbffeabfebafeffbfebfbfeaeabfaafebfeb) 12

def no835 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 112 0xbffeabfebafeffbfebfbfffaeaab) 12

def no836 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbffeabfebafeffbfebfbfffaeafeb) 12

def no837 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbffeabfebafeffbfebfbffffeaaaeb) 12

def no838 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbffeabfebafeffbfebfbffffeabfaeb) 12

def no839 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbffeabfebfefefffebfbfebbfeaabaeb) 12

def no840 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbffeabfebfefefffebfbfebbfeafebaeb) 12

def no841 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbffeabfebfefefffffbfbfebaaaaaebaeb) 12

def no842 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbffeabfebfefefffffbfbfebaaabfaebaeb) 12

def no843 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbffeabfebfefefffffbfbfebafeaabaebaeb) 12

def no844 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbffeabfebfefefffffbfbfebafeafebaebaeb) 12

def no845 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xbffeabfebfefefffffbfbfebfeaaaaebaebaeb) 12

def no846 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbffeabfebfefefffffbfbfebfeaabfaebaebaeb) 12

def no847 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbffeabfebfefefffffbfbfebfefeaabaebaebaeb) 12

def no848 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xbffeabfebfefefffffbfbfebfefeafebaebaebaeb) 12

def no849 : LOp :=
  .far 0 (bs 157 0xfbefbefbefbffff80f80ffe00003ff80f8fff80) [2] (bs 172 0xfebbfffaabfaafeffaebfabaabfeaaaaebaebaebaeb)

def no850 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebbfffaabfaafeffaebfabaabfeaabfaebaebaebaeb) 12

def no851 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebbfffaabfaafeffaebfabaabfefeaabaebaebaebaeb) 12

def no852 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebbfffaabfaafeffaebfabaabfefeafebaebaebaebaeb) 12

def no853 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebbfffaabfaafeffaebfabfeabfeaaaaebaebaebaebaeb) 12

def no854 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebbfffaabfaafeffaebfabfeabfeaabfaebaebaebaebaeb) 12

def no855 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebbfffaabfaafeffaebfabfeabfefeaabaebaebaebaebaeb) 12

def no856 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebbfffaabfaafeffaebfabfeabfefeafebaebaebaebaebaeb) 12

def no857 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xfebbfffaabfaafeffaffaaabfeabfeaaaaebaebaebaebaebaeb) 12

def no858 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xfebbfffaabfaafeffaffaaabfeabfeaabfaebaebaebaebaebaeb) 12

def no859 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xfebbfffaabfaafeffaffaaabfeabfefeaabaebaebaebaebaebaeb) 12

def no860 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xfebbfffaabfaafeffaffaaabfeabfefeafebaebaebaebaebaebaeb) 12

def no861 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xfebbfffaabfaafeffaffafeabfeabfeaaaaebaebaebaebaebaebaeb) 12

def no862 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xfebbfffaabfaafeffaffafeabfeabfeaabfaebaebaebaebaebaebaeb) 12

def no863 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xfebbfffaabfaafeffaffafeabfeabfefeaabaebaebaebaebaebaebaeb) 12

def no864 : LOp :=
  .run [.go [] 0] 12 (bs 232 0xfebbfffaabfaafeffaffafeabfeabfefeafebaebaebaebaebaebaebaeb) 12

def no865 : LOp :=
  .run [.go [] 0, .lev 16 my6] 12 (bs 94 0x3faefffeaafffbfababfaaab) 12

def no866 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faefffeaafffbfababfaafeb) 12

def no867 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faefffeaafffbfbfaaabaaaeb) 12

def no868 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faefffeaafffbfbfaaababfaeb) 12

def no869 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x3faefffeaafffbfbfaabfaaabaeb) 12

def no870 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x3faefffeaafffbfbfaabfaafebaeb) 12

def no871 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x3faefffeaafffbfbffeaabaaaebaeb) 12

def no872 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x3faefffeaafffbfbffeaababfaebaeb) 12

def no873 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faefffeaafffbfbffeabfaaabaebaeb) 12

def no874 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faefffeaafffbfbffeabfaafebaebaeb) 12

def no875 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x2feaaffaeafebaaffaeaaaebfabbfeaabaaaebaebaeb) 7

def no876 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x2feaaffaeafebaaffaeaaaebfabbfeaababfaebaebaeb) 12

def no877 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeafebaaffaeaaaebfabbfeabfaaabaebaebaeb) 12

def no878 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x2feaaffaeafebaaffaeaaaebfabbfeabfaafebaebaebaeb) 12

def no879 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x2feaaffaeafebaaffaeaaaffbfabbfeaabaaaebaebaebaeb) 12

def no880 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x2feaaffaeafebaaffaeaaaffbfabbfeaababfaebaebaebaeb) 12

def no881 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x2feaaffaeafebaaffaeaaaffbfabbfeabfaaabaebaebaebaeb) 12

def no882 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x2feaaffaeafebaaffaeaaaffbfabbfeabfaafebaebaebaebaeb) 12

def no883 : LOp :=
  .run [.go [] 0] 12 (bs 206 0x2feaaffaeafebaaffaebfaaffbfabbfeaabaaaebaebaebaebaeb) 12

def no884 : LOp :=
  .run [.go [] 0] 12 (bs 210 0x2feaaffaeafebaaffaebfaaffbfabbfeaababfaebaebaebaebaeb) 12

def no885 : LOp :=
  .run [.go [] 0] 12 (bs 214 0x2feaaffaeafebaaffaebfaaffbfabbfeabfaaabaebaebaebaebaeb) 12

def no886 : LOp :=
  .run [.go [] 0] 12 (bs 218 0x2feaaffaeafebaaffaebfaaffbfabbfeabfaafebaebaebaebaebaeb) 12

def no887 : LOp :=
  .run [.go [] 0, .lev 12 my56] 12 (bs 86 0x2feaafffeaaaebaafffeab) 12

def no888 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaafffeaaaebaafffefeb) 12

def no889 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaafffeaaaebafeaafeaeb) 12

def no890 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2feaafffeaaaebafeaafffaeb) 12

def no891 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2feaafffeaaaebafffafeffaeb) 12

def no892 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2feaafffeaaaebaffffefeffaeb) 12

def no893 : LOp :=
  .far 0 (bs 99 0x3ef80ffe0fe000fbffefe0f80) [4] (bs 130 0x2feaaffaeaaaffaebfbfffaeaefeffaeb)

def no894 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 104 0xbfaabfebaaabfebafefffebfeb) 12

def no895 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebaaabfffafffaefebfeb) 12

def no896 : LOp :=
  .far 0 (bs 101 0xf80fbf83f80fe0f83e00fff80) [5] (bs 140 0xfebaaaabfebaafebaafeaeffbfeaefebfeb)

def no897 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaaaabfebaafebafefeaeffafeaefebfeb) 12

def no898 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaaaabfebaafebafefeaefffefeaefebfeb) 12

def no899 : LOp :=
  .run [.go [] 0, .ink 1 iy75] 12 (bs 110 0x3faeabfaaffaefebfaafebbfebab) 12

def no900 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x3faeabfaaffaefebfaafebbfebfeb) 12

def no901 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feaaffaeafffaaeaefeabfefeffaabfeb) 10

def no902 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x2feaaffaeafffaaeaefeabfefefffeabfeb) 12

def no903 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 120 0xbfabfaaaaaabaaabababafebffebab) 12

def no904 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfabfaaaaaabaaabababafebffebfeb) 12

def no905 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfabfaaaaaababfaaaabbffeffaabfeb) 12

def no906 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbfabfaaaaaababfaaaabbffefffeabfeb) 12

def no907 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 114 0x2feafeaaaaaaeafefeaabaeafebab) 12

def no908 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2feafeaaaaaaeafefeaabaeafebfeb) 12

def no909 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feafeaaaaaaeafefeaabfeaafebfeb) 12

def no910 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feafeaaaaaaeafefeaabfffaafebfeb) 12

def no911 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 98 0x2feafeaaaaafeaaaefefeabab) 12

def no912 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2feafeaaaaafeaaaefefeabfeb) 12

def no913 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 84 0xbfabfaaaaabfaafebbfab) 12

def no914 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfabfaaaaabfaafebbffeb) 12

def no915 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfabfaaafeaabfefeffbfeb) 12

def no916 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfabfaaafeabfafeaebfbfeb) 12

def no917 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfabfaaafeabfafeaffbfbfeb) 12

def no918 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfabfaaafeabffeaaaffbfbfeb) 12

def no919 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfabfaaafeabffebfaaffbfbfeb) 12

def no920 : LOp :=
  .run [.go [] 0, .ink 1 iy6] 12 (bs 72 0xbfabfbfabffeabaaab) 12

def no921 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfabfbfabffeabaafeb) 12

def no922 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfabfbfabffefebaaaeb) 12

def no923 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfabfbfabffefebabfaeb) 12

def no924 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfabfbfabffefffaaabaeb) 12

def no925 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfabfbfabffefffaafebaeb) 12

def no926 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaaabbfabaaaeffaaaebaeb) 11

def no927 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaaabbfabaaaeffabfaebaeb) 12

def no928 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaabbfababfaeaaaabaebaeb) 12

def no929 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaabbfababfaeaaafebaebaeb) 12

def no930 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaabbfababfaebfaaaebaebaeb) 12

def no931 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaaabbfababfaebfabfaebaebaeb) 12

def no932 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaaabbfababfaffaaaabaebaebaeb) 12

def no933 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaaaabbfababfaffaaafebaebaebaeb) 12

def no934 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaaaabbfababfaffbfaaaebaebaebaeb) 12

def no935 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaaaabbfababfaffbfabfaebaebaebaeb) 12

def no936 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaaaabbfbfaabfaffaaaabaebaebaebaeb) 12

def no937 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaaaabbfbfaabfaffaaafebaebaebaebaeb) 12

def no938 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaaaabbfbfaabfaffbfaaaebaebaebaebaeb) 12

def no939 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaaaabbfbfaabfaffbfabfaebaebaebaebaeb) 12

def no940 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaaaabbfbffeabfaffaaaabaebaebaebaebaeb) 12

def no941 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebaaaabbfbffeabfaffaaafebaebaebaebaebaeb) 12

def no942 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaaaabbfbffeabfaffbfaaaebaebaebaebaebaeb) 12

def no943 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaaabbfbffeabfaffbfabfaebaebaebaebaebaeb) 12

def no944 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebbfafeffabbfeabfaffaaaabaebaebaebaebaebaeb) 12

def no945 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebbfafeffabbfeabfaffaaafebaebaebaebaebaebaeb) 12

def no946 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebbfafeffabbfeabfaffbfaaaebaebaebaebaebaebaeb) 12

def no947 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebbfafeffabbfeabfaffbfabfaebaebaebaebaebaebaeb) 12

def no948 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xfebaaaababbfaaebfabbfeabfaffaaaabaebaebaebaebaebaebaeb) 9

def no949 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xfebaaaababbfaaebfabbfeabfaffaaafebaebaebaebaebaebaebaeb) 12

def no950 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xfebaaaababbfaaebfabbfeabfaffbfaaaebaebaebaebaebaebaebaeb) 12

def no951 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xfebaaaababbfaaebfabbfeabfaffbfabfaebaebaebaebaebaebaebaeb) 12

def no952 : LOp :=
  .run [.go [] 0] 12 (bs 232 0xfebaaaababbfaaffbfabbfeabfaffaaaabaebaebaebaebaebaebaebaeb) 12

def no953 : LOp :=
  .run [.go [] 0] 12 (bs 236 0xfebaaaababbfaaffbfabbfeabfaffaaafebaebaebaebaebaebaebaebaeb) 12

def no954 : LOp :=
  .run [.go [] 0] 12 (bs 240 0xfebaaaababbfaaffbfabbfeabfaffbfaaaebaebaebaebaebaebaebaebaeb) 12

def no955 : LOp :=
  .run [.go [] 0] 12 (bs 244 0xfebaaaababbfaaffbfabbfeabfaffbfabfaebaebaebaebaebaebaebaebaeb) 12

def no956 : LOp :=
  .run [.go [] 0, .lev 19 my57] 12 (bs 52 0xfebafeaababab) 12

def nl64 : List LOp :=
  [no817, no818, no819, no820, no821, no822, no823, no824, no825, no826, no827, no828, no829, no830, no831, no832, no833, no834, no835, no836, no837, no838, no839, no840,
    no841, no842, no843, no844, no845, no846, no847, no848, no849, no850, no851, no852, no853, no854, no855, no856, no857, no858, no859, no860, no861, no862, no863,
    no864, no865, no866, no867, no868, no869, no870, no871, no872, no873, no874, no875, no876, no877, no878, no879, no880, no881, no882, no883, no884, no885, no886,
    no887, no888, no889, no890, no891, no892, no893, no894, no895, no896, no897, no898, no899, no900, no901, no902, no903, no904, no905, no906, no907, no908, no909,
    no910, no911, no912, no913, no914, no915, no916, no917, no918, no919, no920, no921, no922, no923, no924, no925, no926, no927, no928, no929, no930, no931, no932,
    no933, no934, no935, no936, no937, no938, no939, no940, no941, no942, no943, no944, no945, no946, no947, no948, no949, no950, no951, no952, no953, no954, no955,
    no956, no483, no484, no485, no486, no487, no488, no489]

def nk43 : Kind :=
  .fast nl64 nl10 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def nc125 : Cell :=
  ⟨[], 0, ns382, (List.flatten [[.go [1, 1, 1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns383 np140 [1, 0, 3, 3] ns384 ns385 0 ns386 nk43⟩

def ns387 : List Bool :=
  bs 278 0x2abfaffbfbfeabfefefebfaaeaeffaebbfbfefeffaebbfbfefeffaebafebfabafeffab

def ns388 : List Bool :=
  bs 242 0x2abfaffbfbfeabfefefebfaaffaeaaffabafeaeaaffabafeaeafefefeffab

def np141 : List Op :=
  (List.flatten [gs 8, [.ink 2 iy16], gs 3, [.ink 1 iy1], gs 8, [.lev 5 my2], gs 4, [.lev 3 my3], gs 23, [.go [1] 0], gs 3, [.go [1] 0], gs 19, [.go [1] 0], gs 23, [.go
    [1, 0] 2, .lev 37 my58], gs 7, [.ink 1 iy15, .go [] 0, .go [] 0, .lev 2 my3, .go [2] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 1 iy19], gs 5, [.go [1]
    2, .lev 4 my3, .go [] 0]])

def nc126 : Cell :=
  ⟨[], 0, ns387, [.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns388 np141 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns389 : List Bool :=
  bs 278 0x2abfaffbfbfeabfefefebfaaeaeffaebbfbfefeffaebbfbfefeffaebaafffeafebabab

def ns390 : List Bool :=
  bs 258 0x2abfaffbfbfeabfefefebfaaeaeffaebbfbfefeffaebbfbfefeffaebafebfbfab

def np142 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7, .go [] 0, .go [1, 1, 1] 0], gs 26, [.lev 15 my6], gs 8, [.ink 2 iy6], gs 13, [.go [1] 0], gs 20, [.lev 18 my15, .go [] 0,
    .go [] 0, .ink 1 iy1, .go [] 0, .go [] 0, .go [1] 0, .ink 1 iy1], gs 20, [.lev 11 my54], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy74], gs 6, [.lev 4 my3], gs 9, [.go [1]
    2, .lev 6 my3, .go [] 0]])

def nc127 : Cell :=
  ⟨[1], 0, ns389, (gs 5), .turn (bs 40 0xaaffbfabab) ns390 np142 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns391 : List Bool :=
  bs 222 0x2abfaffbfbfeabfefefebfaaeaeffaebbfbfefeffaebbfbfefeffaeb

def np143 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy18], gs 10, [.lev 6 my3], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 23])

def na33 : SlowC :=
  ⟨ns330, np143, [0, 3], ns56, ns57, 0, ns58, nl12⟩

def np144 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy18], gs 10])

def ns392 : List Bool :=
  bs 96 0xaafebfefeaeaeaefffeaaaab

def ny42 : Key :=
  ⟨nm0, false, ns392, 142⟩

def ns393 : List Bool :=
  bs 68 0xaaaeffaebfafeffab

def ns394 : List Bool :=
  bs 80 0xfffaabfeabffffbfbfeb

def ns395 : List Bool :=
  bs 74 0x1f7c07ff07f07c7ffc0

def ns396 : List Bool :=
  bs 90 0x3faeffafeabfaeaefeffaeb

def no957 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 64 0xfebbfebfaafebfeb) 12

def no958 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 60 0xfebaaaabfebaaab) 9

def nl65 : List LOp :=
  [no957, no958, no649, no650, no70, no71, no72, no73, no74, no75, no76, no77, no78, no79, no80, no81, no82, no83, no84, no85, no86, no87, no88, no89, no90, no91, no92,
    no93, no94, no95, no96, no97]

def nk44 : Kind :=
  .fast nl65 nl2 (bs 16 0xbfeb) 2 0 1

def nc128 : Cell :=
  ⟨[], 0, ns393, [.go [1] 0, .go [] 0, .go [1] 1], .turn (bs 32 0xaaffbfab) (bs 46 0x3faaabaefeab) (List.flatten [gs 3, [.go [1, 3] 2, .go [] 0, .go [] 0]]) [1] ns394
    ns395 2 ns396 nk44⟩

def ns397 : List Bool :=
  bs 74 0x3faaabaeaefefebabab

def ns398 : List Bool :=
  bs 70 0x3faaaaaabaaaffaaab

def np145 : List Op :=
  (List.flatten [gs 24, [.lev 13 my13], gs 6, [.go [1] 2, .ink 2 iy0], gs 3, [.go [1] 2, .go [] 0]])

def ns399 : List Bool :=
  bs 84 0xfffaabfffbfbfeaabbfeb

def ns400 : List Bool :=
  bs 78 0x1f7c7f7ffc07ff7f07c0

def ns401 : List Bool :=
  bs 110 0x2feaaffaeaaaeaefeffaaaeffaeb

def no959 : LOp :=
  .run [.go [] 0, .ink 2 iy76] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl66 : List LOp :=
  [no959]

def nk45 : Kind :=
  .fast nl66 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc129 : Cell :=
  ⟨[1], 1, ns397, (List.flatten [[.go [1, 3] 2], gs 4, [.go [] 1, .go [] 0, .go [] 0]]), .turn (bs 58 0x2feffaaffbfabab) ns398 np145 [1] ns399 ns400 4 ns401 nk45⟩

def ns402 : List Bool :=
  bs 72 0xfeaaaebababafeffab

def np146 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 9, [.go [] 1, .lev 6 my3], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc130 : Cell :=
  ⟨[1], 1, ns402, (gs 3), .turn (bs 32 0xaaffbfab) (bs 52 0xfeaafeaaaabab) np146 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns403 : List Bool :=
  bs 70 0x2aabbfebfeafebabab

def ns404 : List Bool :=
  bs 78 0x3ffebfaaffffebfefeff

def ns405 : List Bool :=
  bs 72 0x7c07ff01f0007ffc1f

def ns406 : List Bool :=
  bs 80 0xbfbffefebbfaffbfbfeb

def no960 : LOp :=
  .far 0 (bs 73 0xf80ffe03efe003fffe) [1] (bs 80 0xfebaaaeffbfaffbfbfeb)

def no961 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebabfaebfbfaffbfbfeb) 12

def no962 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebabfaffbfbfaffbfbfeb) 12

def no963 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfffaabfaffbfbfaffbfbfeb) 12

def no964 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xffffeabfaffbfbfaffbfbfeb) 12

def no965 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaafebbfeabfaffbfbfaffbfbfeb) 9

def no966 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebbfafeffbfeabfaffbfbfaffbfbfeb) 12

def no967 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaaaababbfaaebfbfeabfaffbfbfaffbfbfeb) 9

def no968 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaaaababbfaaffbfbfeabfaffbfbfaffbfbfeb) 12

def no969 : LOp :=
  .run [.go [] 0, .ink 1 iy77] 12 (bs 52 0xfebafeaababab) 12

def nl67 : List LOp :=
  [no960, no961, no962, no963, no964, no965, no966, no967, no968, no969, no483, no484, no485, no486, no487, no488, no489]

def nk46 : Kind :=
  .fast nl67 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc131 : Cell :=
  ⟨[1], 0, ns403, (List.flatten [gs 4, [.go [1] 1]]), .turn (bs 40 0xaaffbfabab) (bs 52 0xfeaaaebabbfab) (List.flatten [[.go [] 0, .go [] 0, .go [1] 2], gs 3]) [1] ns404
    ns405 1 ns406 nk46⟩

def nl68 : List LOp :=
  [no355, no356, no357, no358, no359, no360, no361, no362, no363, no364, no365, no366]

def nl69 : List LOp :=
  [no355, no356, no357, no358, no359, no360, no361, no362, no363, no364, no365, no366, no779, no780, no781, no782, no783, no175, no176, no177, no178, no179, no180, no181,
    no784]

def ns407 : List Bool :=
  bs 224 0xaaaeffaebbfbfeabfeaabbfafeababbfebaefefebfeabfebfafeffab

def ns408 : List Bool :=
  bs 200 0xaaaeffaebbfbfeabfeaabbfafeababbfebaefefebfebffeaab

def np147 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 1] 0, .lev 6 my3], gs 10, [.ink 2 iy37], gs 3, [.go [1] 0, .lev 3 my2, .lev 1 my59, .ink 2 iy18]])

def nc132 : Cell :=
  ⟨[], 0, ns407, [.go [1] 0, .go [] 0, .go [] 0], .calm (bs 32 0xaaffbfab) ns408 np147⟩

def ns409 : List Bool :=
  bs 228 0xaaaeffaebbfbfeabfeaabbfafeababbfebaefefebfebfafefefebabab

def ns410 : List Bool :=
  bs 190 0x2aabbfebaefeffaaffaaaefeabafeafeaaaeaebabbffeaab

def np148 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 12, [.ink 2 iy38], gs 6, [.ink 1 iy6, .go [] 0, .go [1] 0, .lev 2 my2, .lev 1 my60, .ink 2 iy18]])

def nc133 : Cell :=
  ⟨[], 0, ns409, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1, 1, 1] 0], gs 5]), .calm (bs 58 0x2feffaaffbfabab) ns410 np148⟩

def ns411 : List Bool :=
  bs 226 0x2aabbfebaefeffaaffaaaefebfaaeaeffaebbfbfaffafebfabafeffab

def ns412 : List Bool :=
  bs 202 0x2aabbfebaefeffaaffaaaefebfaaeaeffaebbfbfffffefeffab

def np149 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1, 1] 0], gs 10, [.ink 2 iy39], gs 3, [.go [1] 0], gs 5, [.go [1, 1] 0], gs 8, [.ink 1 iy78], gs 10, [.lev 6 my3], gs 5, [.go [] 1],
    gs 8, [.lev 8 my61, .go [] 0, .go [1, 3] 2, .go [] 0, .go [] 0]])

def ns413 : List Bool :=
  bs 74 0x3ffeaaffaaffffefeff

def ns414 : List Bool :=
  bs 68 0x7c07ff07f07c7ffc0

def ns415 : List Bool :=
  bs 84 0xfebbfebfaafebabbfbfeb

def no970 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 64 0xfebbfebfaafebfeb) 12

def nl70 : List LOp :=
  [no970, no958, no649, no650, no70, no71, no72, no73, no74, no75, no76, no77, no78, no79, no80, no81, no82, no83, no84, no85, no86, no87, no88, no89, no90, no91, no92,
    no93, no94, no95, no96, no97]

def nk47 : Kind :=
  .fast nl70 nl2 (bs 16 0xbfeb) 2 0 1

def nc134 : Cell :=
  ⟨[], 0, ns411, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns412 np149 [1] ns413 ns414 2 ns415 nk47⟩

def ns416 : List Bool :=
  bs 226 0x2aabbfebaefeffaaffaaaefebfaaeaeffaebbfbfaffaafffeafebabab

def ns417 : List Bool :=
  bs 206 0x2aabbfebaefeffaaffaaaefebfaaeaeffaebbfbfaffafebfbfab

def np150 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1] 0, .ink 1 iy7], gs 10, [.ink 2 iy37], gs 3, [.go [1] 0, .lev 3 my2, .lev 1 my59, .ink 2 iy18]])

def nc135 : Cell :=
  ⟨[1], 0, ns416, (gs 5), .calm (bs 40 0xaaffbfabab) ns417 np150⟩

def ns418 : List Bool :=
  bs 142 0x2aabbfebaefeffaaffaaaefebfaaeaeffaeb

def nl71 : List LOp :=
  [no147, no148, no149, no150, no151, no152, no153, no154, no155, no156, no157, no158, no159, no160, no161, no162, no163, no164, no165, no166, no167, no168, no169, no170,
    no171, no172, no173, no174, no175, no176, no177, no178, no179, no180, no181, no182, no183, no184, no185, no186, no187, no188, no189, no190, no191, no192, no193,
    no194, no195, no196, no197, no198, no199, no200, no201, no202, no203, no204, no205, no206, no207, no208, no209, no210, no211, no212, no213, no214, no215, no216,
    no217, no218, no219, no220, no221, no222, no223, no224, no225, no226, no227, no228, no229, no230, no231, no232, no233, no234, no235, no236, no237, no238, no239,
    no240, no241, no242, no243, no244, no245, no246, no247, no248, no249, no250, no251, no252, no253, no254, no255, no256, no257, no258, no259, no260, no261, no262,
    no263, no264, no265]

def nl72 : List LOp :=
  [no147, no148, no149, no150, no151, no152, no153, no154, no155, no156, no157, no158, no159, no160, no161, no162, no163, no164, no165, no166, no167, no168, no169, no170,
    no171, no172, no173, no174, no175, no176, no177, no178, no179, no180, no181, no784]

def ns419 : List Bool :=
  bs 256 0xaafebfebbfbfebaeabfaffaeabfebbfbfefefeabbfafeababbfebaebfafeffab

def ns420 : List Bool :=
  bs 228 0xaafebfebbfbfebaeabfaffaeabfebbfbfefefeabbfafeabfebabfaaab

def np151 : List Op :=
  (List.flatten [gs 9, [.go [1] 0], gs 3, [.go [1] 0], gs 19, [.go [1] 0], gs 3, [.go [1] 0], gs 19, [.go [1, 1, 1] 0, .lev 30 my62], gs 3, [.go [1, 1, 1] 0, .go [1, 1,
    1] 0, .go [] 0, .ink 2 iy79, .go [0] 2], gs 7, [.ink 2 iy46, .go [] 0]])

def nc136 : Cell :=
  ⟨[], 0, ns419, [.go [1] 0, .go [] 0, .go [1] 0], .turn2 (bs 32 0xaaffbfab) ns420 ⟨np151, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs 16
    0xbfeb)⟩ nk3⟩

def ns421 : List Bool :=
  bs 256 0xaafebfebbfbfebaeabfaffaeabfebbfbfefefeabbfafeabfebaabfefefebabab

def ns422 : List Bool :=
  bs 236 0xaafebfebbfbfebaeabfaffaeabfebbfbfefefeabbfaaebfbfaaabffebab

def np152 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy10], gs 12, [.ink 2 iy27], gs 4, [.ink 2 iy7, .go [1, 1] 0], gs 8, [.lev 6 my3], gs 17, [.go [1, 1] 0], gs 3, [.go [1] 0], gs
    3, [.go [1, 1, 1, 0] 2], gs 36, [.lev 32 my63], gs 8, [.lev 5 my3], gs 4, [.ink 1 iy2, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 5, [.go [1] 2, .lev 4 my3, .go []
    0]])

def nc137 : Cell :=
  ⟨[1], 0, ns421, (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0]]), .turn (bs 40 0xaaffbfabab) ns422 np152 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb)
    nk0⟩

def ns423 : List Bool :=
  bs 254 0x2abfaffaefeffaebaafebfebaaffaefeffbfbfaaefebfaaffaeaaffabafeffab

def ns424 : List Bool :=
  bs 166 0x2feffbfbfaaefebfaaeffbfbfeabfefeffaaffbfab

def ns425 : List Bool :=
  bs 116 0xaafebfebbfbfebaeabfaffaeabfeb

def nc138 : Cell :=
  ⟨[1], 0, ns423, (List.flatten [[.go [] 0, .go [] 0, .go [1] 0], gs 5, [.go [1] 0]]), .calm ns424 ns425 [.ink 1 iy1, .ink 1 iy2, .ink 2 iy0, .ink 1 iy2]⟩

def ns426 : List Bool :=
  bs 258 0x2abfaffaefeffaebaafebfebaaffaefeffbfbfaaefebfaaeaeffaebfeafebabab

def ns427 : List Bool :=
  bs 234 0x2abfaffaefeffaebaafebfebaaffaefeffbfbfaaefebfaaffaeaaffbfab

def np153 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [1] 0], gs 4, [.go [1] 0, .go [1] 0], gs 4, [.go [1, 1, 1] 0, .ink 1 iy80], gs 3, [.go [1, 1, 1] 0, .go [1, 1, 1] 0, .go [] 0, .ink
    2 iy79, .go [0] 2], gs 7, [.ink 2 iy46, .go [] 0]])

def nc139 : Cell :=
  ⟨[1], 0, ns426, (List.flatten [gs 4, [.go [1] 0]]), .turn2 (bs 40 0xaaffbfabab) ns427 ⟨np153, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs
    16 0xbfeb)⟩ nk3⟩

def ns428 : List Bool :=
  bs 218 0x2abfaffaefeffaebaafebfebaaffaefeffbfbfaaefebfaaeaeffaeb

def np154 : List Op :=
  (List.flatten [gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 23])

def na34 : SlowC :=
  ⟨ns392, np154, [0, 3], ns56, ns57, 0, ns58, nl12⟩

def no971 : LOp :=
  .run [.go [] 0] 12 (bs 234 0x2abfaeabfaffaaffaaaeaeffaaaabaebaebaebaebaebaebaebaebaebaeb) 12

def nl73 : List LOp :=
  [no335, no336, no337, no971]

def nm9 : Mark :=
  ⟨bs 88 0xaafebfeabfeaababbfeaaa, bs 92 0xaafebfeabfeaababbfeaabf, bs 90 0x2abfaffaaffaaaeaeffbfaa, bs 94 0x2abfaffaaffaaaeaeffbfabf⟩

def ny43 : Key :=
  ⟨nm9, true, (bs 20 0xaafeb), 129⟩

def nl74 : List LOp :=
  [.run [.go [] 0] 12 (bs 32 0xfebaaaeb) 11, no339, no340, no341, no342, no343, no344, no345, no346, no347, no348, no349, no350, no3, no4, no5, no6, no7, no8, no9, no10,
    no11, no12, no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def no972 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfffaaeaababaaaebaebaebaeb) 10

def nl75 : List LOp :=
  [.run [.go [] 0] 12 (bs 32 0xfebaaaeb) 11, no339, no340, no341, no342, no343, no344, no345, no346, no347, no348, no349, no972]

def nm10 : Mark :=
  ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩

def ny44 : Key :=
  ⟨nm10, true, (bs 42 0x2feaafffeab), 136⟩

def ns429 : List Bool :=
  bs 112 0xaafebfeabfeaababbfebfafeffab

def ns430 : List Bool :=
  bs 88 0xaafebfeabfeaabfebfeaab

def np155 : List Op :=
  (List.flatten [gs 13, [.go [1] 0], gs 11, [.go [1, 0] 2], gs 20, [.lev 24 my64], gs 9, [.go [] 1, .lev 6 my3], gs 5, [.go [] 1]])

def ns431 : List Bool :=
  bs 76 0xffffefeffaeffbfbfeb

def ns432 : List Bool :=
  bs 70 0x1f7c07ff1fc001ffc0

def ns433 : List Bool :=
  bs 102 0x2feaaffaebffebabbfefeffaeb

def no973 : LOp :=
  .far 0 (bs 95 0x3ef80ffe3fbf83f8000fff80) [5] (bs 134 0x3faeabfaaffaebfbfeffababbfefeffaeb)

def no974 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faeabfaaffaffbfbfebfababbfefeffaeb) 12

def no975 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faeabfaaffaffbfbfffbfababbfefeffaeb) 12

def no976 : LOp :=
  .run [.go [] 0, .ink 2 iy81] 12 (bs 98 0x2feaaffaeaabafeafebffebab) 10

def no977 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2feaaffaeaabafeafebffebfeb) 12

def no978 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2feaaffaeaabfebfafeffaabfeb) 12

def no979 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2feaaffaeaabfebfafefffeabfeb) 12

def no980 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 92 0xbfaabfebaaafffeabffebab) 12

def no981 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfebaaafffeabffebfeb) 12

def no982 : LOp :=
  .far 0 (bs 89 0xf80f80fffbf83efefe0f80) [4] (bs 120 0xbfaabfebaaababbfaafffeabaabfeb)

def no983 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfaabfebaaababbfaafffeabfeabfeb) 12

def no984 : LOp :=
  .run [.go [] 0, .ink 1 iy10] 12 (bs 90 0x2feaaffaffaaaeafffeabab) 12

def no985 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaaffaffaaaeafffeabfeb) 12

def no986 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 76 0xbfaabfebfebfaaaabab) 12

def no987 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebfebfaaaabfeb) 12

def no988 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebfebfaafeabfeb) 12

def no989 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 66 0x2fffafeafeaaaeaab) 12

def no990 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2fffafeafeaaaeafeb) 12

def no991 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2fffafeafeaafeaaaeb) 12

def no992 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2fffafeafeaafeabfaeb) 12

def no993 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2fffafeafffaaaeaabaeb) 12

def no994 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2fffafeafffaaaeafebaeb) 12

def no995 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2fffafeafffaafeaaaebaeb) 12

def no996 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2fffafeafffaafeabfaebaeb) 12

def no997 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2ffffeaafeffaaaeaabaebaeb) 12

def no998 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2ffffeaafeffaaaeafebaebaeb) 12

def no999 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2ffffeaafeffaafeaaaebaebaeb) 12

def no1000 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2ffffeaafeffaafeabfaebaebaeb) 12

def no1001 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2ffffeafefeffaaaeaabaebaebaeb) 12

def no1002 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2ffffeafefeffaaaeafebaebaebaeb) 12

def no1003 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2ffffeafefeffaafeaaaebaebaebaeb) 12

def no1004 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2ffffeafefeffaafeabfaebaebaebaeb) 12

def no1005 : LOp :=
  .run [.go [] 0, .lev 9 my65] 12 (bs 44 0xfebaaaaaaab) 11

def nl76 : List LOp :=
  [no973, no974, no975, no976, no977, no978, no979, no980, no981, no982, no983, no984, no985, no986, no987, no988, no989, no990, no991, no992, no993, no994, no995, no996,
    no997, no998, no999, no1000, no1001, no1002, no1003, no1004, no1005, no449, no450, no451, no452, no453, no454, no455, no456, no457, no458, no459, no460, no461, no462,
    no463, no464, no465, no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485,
    no486, no487, no488, no489]

def nk48 : Kind :=
  .fast nl76 nl10 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def nc140 : Cell :=
  ⟨[], 0, ns429, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns430 np155 [1] ns431 ns432 4 ns433 nk48⟩

def ns434 : List Bool :=
  bs 116 0xaafebfeabfeaabfebafefefebabab

def ns435 : List Bool :=
  bs 90 0x2abfffffefeffbfafefeaab

def ns436 : List Bool :=
  bs 82 0x2bffeabfbfaefefebbfeb

def ns437 : List Bool :=
  bs 78 0x1f7c7f1fdfc7ffff7fff

def ns438 : List Bool :=
  bs 78 0x2aaaeaaaffabbfeffaeb

def no1006 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2aaaeaaafffebafeffaeb) 12

def no1007 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2aaaeaaafffebfefeffaeb) 12

def no1008 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2abffebfaaefebfefeffaeb) 12

def no1009 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2feaafffeabaabfaaefebfefeffaeb) 9

def no1010 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feaafffeabfeabfaaefebfefeffaeb) 12

def no1011 : LOp :=
  .far 0 (bs 115 0x3ef80ffe03efe0fbffe3ffefe0f80) [4] (bs 146 0x2feaaffaeaaaeaeabfeabfaaefebfefeffaeb)

def no1012 : LOp :=
  .run [.go [] 0, .ink 2 iy82] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl77 : List LOp :=
  [no1006, no1007, no1008, no1009, no1010, no1011, no1012]

def nk49 : Kind :=
  .fast nl77 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc141 : Cell :=
  ⟨[], 0, ns434, (List.flatten [gs 3, [.go [1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns435 (List.flatten [[.go [] 0, .go [] 0, .lev 2 my3], gs 4]) [0, 3] ns436
    ns437 0 ns438 nk49⟩

def ns439 : List Bool :=
  bs 114 0x2abfaffaaffaaaffaebfabafeffab

def ns440 : List Bool :=
  bs 94 0x2abfaffafffafeaabbfeffab

def np156 : List Op :=
  (List.flatten [gs 7, [.go [1] 0], gs 3, [.ink 2 iy83], gs 5, [.go [0] 2, .ink 2 iy0, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy1, .go [] 0]])

def no1013 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xbfabbfbfbfeb) 12

def no1014 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 36 0xfebbfabab) 11

def no1015 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xfebbfabfeb) 12

def no1016 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xbfaabfebaaabfeb) 10

def nl78 : List LOp :=
  [no1013, no1014, no1015, no1016]

def nk50 : Kind :=
  .fast nl78 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc142 : Cell :=
  ⟨[], 0, ns439, (gs 3), .turn (bs 32 0xaaffbfab) ns440 np156 [1] (bs 50 0x3ffeafeffafff) (bs 44 0x7c07fff07ff) 0 (bs 44 0xbfababfbfeb) nk50⟩

def ns441 : List Bool :=
  bs 114 0x2abfaffaaffaaaeaefffeafebabab

def ns442 : List Bool :=
  bs 94 0x2abfaffaaffaaaffaebfbfab

def np157 : List Op :=
  (List.flatten [gs 4, [.go [1] 0, .go [] 0, .go [] 0, .go [1, 0] 2], gs 5, [.ink 1 iy23], gs 9, [.go [] 1, .lev 6 my3], gs 5, [.go [] 1]])

def nc143 : Cell :=
  ⟨[1], 0, ns441, (gs 5), .turn (bs 40 0xaaffbfabab) ns442 np157 [1] ns431 ns432 4 ns433 nk48⟩

def nl79 : List LOp :=
  [no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def nl80 : List LOp :=
  [no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no671]

def ns443 : List Bool :=
  bs 116 0xaafebfebbfbfebaeaabfebafeffab

def ns444 : List Bool :=
  bs 84 0xafeffababaabffffeabab

def nc144 : Cell :=
  ⟨[], 0, ns443, [.go [] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns444 (List.flatten [gs 7, [.go [] 1, .go [1] 3], gs 3]) [1] ns370 ns371 0 ns372 nk42⟩

def ns445 : List Bool :=
  bs 120 0xaafebfebbfbfebaeafebaaafebabab

def ns446 : List Bool :=
  bs 96 0xaafebfebbfbfffaaaaaebfab

def np158 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy0], gs 9, [.go [1, 1] 0, .lev 6 my3], gs 5, [.ink 2 iy7], gs 9, [.go [0] 2], gs 3])

def ns447 : List Bool :=
  bs 104 0xfeabafffaeffbfabfaebaebaeb

def ns448 : List Bool :=
  bs 112 0x7df7df7df7dffffc7f07f7f7dfff

def ns449 : List Bool :=
  bs 112 0xaaaebfebabbfeaaaaebaebaebaeb

def no1017 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xaaaebfebabbfeaabfaebaebaebaeb) 12

def no1018 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xaaaebfebabbfefeaabaebaebaebaeb) 12

def no1019 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xaaaebfebabbfefeafebaebaebaebaeb) 12

def no1020 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaaafebabababbfeaaaaebaebaebaebaeb) 10

def no1021 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaaafebabababbfeaabfaebaebaebaebaeb) 12

def no1022 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaaafebabababbfefeaabaebaebaebaebaeb) 12

def no1023 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaaafebabababbfefeafebaebaebaebaebaeb) 12

def no1024 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebbfafeffabababbfeaaaaebaebaebaebaebaeb) 12

def no1025 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebbfafeffabababbfeaabfaebaebaebaebaebaeb) 12

def no1026 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebbfafeffabababbfefeaabaebaebaebaebaebaeb) 12

def no1027 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebbfafeffabababbfefeafebaebaebaebaebaebaeb) 12

def no1028 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebaaaababbfaaebfabababbfeaaaaebaebaebaebaebaebaeb) 9

def no1029 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xfebaaaababbfaaebfabababbfeaabfaebaebaebaebaebaebaeb) 12

def no1030 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xfebaaaababbfaaebfabababbfefeaabaebaebaebaebaebaebaeb) 12

def no1031 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xfebaaaababbfaaebfabababbfefeafebaebaebaebaebaebaebaeb) 12

def no1032 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xfebaaaababbfaaffbfabababbfeaaaaebaebaebaebaebaebaebaeb) 12

def no1033 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xfebaaaababbfaaffbfabababbfeaabfaebaebaebaebaebaebaebaeb) 12

def no1034 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xfebaaaababbfaaffbfabababbfefeaabaebaebaebaebaebaebaebaeb) 12

def no1035 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xfebaaaababbfaaffbfabababbfefeafebaebaebaebaebaebaebaebaeb) 12

def no1036 : LOp :=
  .run [.go [] 0, .lev 18 my66] 12 (bs 52 0xfebafeaababab) 12

def nl81 : List LOp :=
  [no1017, no1018, no1019, no1020, no1021, no1022, no1023, no1024, no1025, no1026, no1027, no1028, no1029, no1030, no1031, no1032, no1033, no1034, no1035, no1036, no483,
    no484, no485, no486, no487, no488, no489]

def nk51 : Kind :=
  .fast nl81 nl10 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def nc145 : Cell :=
  ⟨[], 0, ns445, (gs 4), .turn (bs 40 0xaaffbfabab) ns446 np158 [2, 3] ns447 ns448 0 ns449 nk51⟩

def ns450 : List Bool :=
  bs 118 0x2abfaffaefeffaebaaaefffafeffab

def ns451 : List Bool :=
  bs 98 0x2abfaffaefeffaffaafebfeab

def np159 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.ink 1 iy1], gs 7, [.go [1] 2, .go [] 0, .go [] 0, .ink 1 iy84, .go [] 0]])

def no1037 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x3faeffafeabfeb) 12

def no1038 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 60 0xfebaaaabfebaaab) 9

def nl82 : List LOp :=
  [no1037, no1038, no649, no650, no70, no71, no72, no73, no74, no75, no76, no77, no78, no79, no80, no81, no82, no83, no84, no85, no86, no87, no88, no89, no90, no91, no92,
    no93, no94, no95, no96, no97]

def nk52 : Kind :=
  .fast nl82 nl2 (bs 16 0xbfeb) 2 0 1

def nc146 : Cell :=
  ⟨[], 0, ns450, (List.flatten [[.go [1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns451 np159 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50 0x3faeffaaabfeb) nk52⟩

def ns452 : List Bool :=
  bs 118 0x2abfaffaefeffaebaaafffefebabab

def ns453 : List Bool :=
  bs 92 0xaafebfebbfbfebaebffeaab

def np160 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1, 1, 0] 2], gs 30, [.lev 17 my44], gs 9, [.go [1] 3, .lev 6 my3], gs 15])

def ns454 : List Bool :=
  bs 104 0xfffaafeabfefeafebaebaebaeb

def ns455 : List Bool :=
  bs 98 0x1f7df7df7df7dffffc7ffdfff

def ns456 : List Bool :=
  bs 98 0x2aabaaffaaaabaebaebaebaeb

def no1039 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2aabaaffaaafebaebaebaebaeb) 12

def no1040 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2aabaaffbfaaaebaebaebaebaeb) 12

def no1041 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2aabaaffbfabfaebaebaebaebaeb) 12

def no1042 : LOp :=
  .run [.go [] 0, .lev 11 my1] 12 (bs 10 0x3eb) 13

def nl83 : List LOp :=
  [no1039, no1040, no1041, no1042, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk53 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl83 1

def nc147 : Cell :=
  ⟨[1], 0, ns452, (gs 6), .turn (bs 50 0x2abfaffbfabab) ns453 np160 [1] ns454 ns455 0 ns456 nk53⟩

def ns457 : List Bool :=
  bs 62 0x2abfaffaefeffaeb

def nm11 : Mark :=
  ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩

def ns458 : List Bool :=
  bs 138 0x2fefebfebbfbfebaeabffeaaffabaaaaaab

def ny45 : Key :=
  ⟨nm11, false, ns458, 130⟩

def np161 : List Op :=
  (List.flatten [gs 8, [.lev 5 my3], gs 18, [.lev 10 my67, .go [] 0, .go [1] 0, .lev 2 my3], gs 3, [.go [1, 1, 1, 2] 2], gs 3, [.ink 2 iy0], gs 6, [.ink 2 iy0, .go [] 0,
    .go [1] 3, .go [] 0, .go [] 1], gs 8])

def ns459 : List Bool :=
  bs 130 0x3ffeabfafeabfeabfeaabbfeabfeabfeb

def ns460 : List Bool :=
  bs 124 0x7df1fff1fff1fdfff1fff1fff07dfff

def ns461 : List Bool :=
  bs 124 0xaafeabaaffaaffaaaeffaaffaaffaeb

def no1043 : LOp :=
  .run [.go [] 0, .ink 2 iy85] 12 (bs 28 0xaafefeb) 12

def no1044 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xafefffaeb) 12

def no1045 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xbfafeaeffaeb) 11

def no1046 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xbffefeaeffaeb) 12

def no1047 : LOp :=
  .far 0 (bs 45 0xfbe3f83ff80) [2] (bs 60 0xfebbfefeaeffaeb)

def no1048 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebaaaababbfefeaeffaeb) 9

def no1049 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebafeaababbfefeaeffaeb) 12

def no1050 : LOp :=
  .run [.go [] 0, .ink 2 iy86] 12 (bs 42 0x2feaafffeab) 10

def nl84 : List LOp :=
  [no1043, .run [.go [] 0] 12 (bs 32 0xafefeaeb) 12, no1044, no1045, no1046, no1047, no1048, no1049, no1050, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13,
    no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na35 : SlowC :=
  ⟨ns458, np161, [1], ns459, ns460, 0, ns461, nl84⟩

def ns462 : List Bool :=
  bs 126 0x2fefebfebbfbfebaeabffeaaffbfaaab

def ny46 : Key :=
  ⟨nm0, false, ns462, 133⟩

def ns463 : List Bool :=
  bs 66 0x2feffbffebafeffab

def ns464 : List Bool :=
  bs 74 0x3faabfabfaebaaaebab

def np162 : List Op :=
  (List.flatten [gs 6, [.ink 1 iy10], gs 10, [.lev 6 my3], gs 10, [.lev 6 my3], gs 3, [.go [] 1], gs 3, [.go [] 1, .ink 2 iy6], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc148 : Cell :=
  ⟨[], 0, ns463, [.go [2] 2, .go [] 0, .go [1] 3], .turn (bs 32 0xaaffbfab) ns464 np162 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns465 : List Bool :=
  bs 84 0xfebfeaebfabaaafebabab

def np163 : List Op :=
  (List.flatten [gs 3, [.go [] 1, .ink 1 iy1], gs 13])

def ns466 : List Bool :=
  bs 106 0x3ffeabfaaffaafeabfaebaebaeb

def ns467 : List Bool :=
  bs 100 0x7df7df7df7dfff7ffc7ffdfff

def ns468 : List Bool :=
  bs 100 0xaaaeabfeaabaaaebaebaebaeb

def no1051 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xaaaeabfeaababfaebaebaebaeb) 12

def no1052 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xaaaeabfeabfaaabaebaebaebaeb) 12

def no1053 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xaaaeabfeabfaafebaebaebaebaeb) 12

def no1054 : LOp :=
  .run [.go [] 0, .lev 10 my61] 12 (bs 10 0x3eb) 13

def nl85 : List LOp :=
  [no1051, no1052, no1053, no1054, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk54 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl85 1

def nc149 : Cell :=
  ⟨[2], 2, ns465, (gs 4), .turn (bs 40 0xaaffbfabab) (bs 60 0xfffaaaaffbfabab) np163 [1] ns466 ns467 0 ns468 nk54⟩

def ns469 : List Bool :=
  bs 68 0xbfbfefefffafeffab

def ns470 : List Bool :=
  bs 62 0x3faffffffefffeab

def np164 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 3], gs 4, [.ink 2 iy0], gs 3, [.ink 1 iy1], gs 10, [.lev 6 my3], gs 10, [.lev 6 my3], gs 3, [.go [] 1], gs 3, [.go [] 1, .ink 2 iy6],
    gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc150 : Cell :=
  ⟨[], 0, ns469, (List.flatten [[.go [1, 2] 2], gs 3]), .turn (bs 32 0xaaffbfab) ns470 np164 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns471 : List Bool :=
  bs 68 0xbfbfeffffefebabab

def np165 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 2 iy15, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.go [1] 3], gs 15])

def nc151 : Cell :=
  ⟨[1], 0, ns471, (List.flatten [[.go [1] 0], gs 4, [.go [1, 2] 2]]), .turn (bs 50 0x2abfaffbfabab) (bs 48 0xfebfffaefeab) np165 [1] ns49 ns50 0 ns51 nk8⟩

def ns472 : List Bool :=
  bs 188 0xaaffaefeffaaffaaffaebbfbfeabfebafeaaffabaaaaaab

def ny47 : Key :=
  ⟨nm11, false, ns472, 130⟩

def np166 : List Op :=
  (List.flatten [gs 8, [.lev 5 my3], gs 18, [.lev 10 my67], gs 7, [.go [1, 1, 1] 0], gs 7, [.go [1] 0], gs 23, [.go [1, 1, 0] 2, .lev 21 my68, .go [] 0, .go [] 0, .ink 1
    iy1], gs 12, [.lev 7 my21, .go [] 0, .go [] 1, .go [] 0, .go [] 0]])

def ns473 : List Bool :=
  bs 64 0xbfaaeffaeaeffaeb

def no1055 : LOp :=
  .far 0 (bs 57 0xfbe3fbf803f83e) [2] (bs 72 0xfebbfabaeaeaeffaeb)

def no1056 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfaabfebaaabfeaeaeffaeb) 10

def no1057 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfebaabfafeaeaeffaeb) 12

def no1058 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfebaabffefeaeaeffaeb) 12

def no1059 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebfebfbfefeaeaeffaeb) 12

def no1060 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebfffbfbfefeaeaeffaeb) 12

def no1061 : LOp :=
  .run [.go [] 0, .ink 2 iy87] 12 (bs 48 0xbffffaaaabab) 12

def no1062 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12

def no1063 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12

def no1064 : LOp :=
  .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb)

def no1065 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 62 0x2fffaaffaeaeafeb) 12

def no1066 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12

def no1067 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2fffaaffaefeabfaeb) 12

def no1068 : LOp :=
  .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb)

def no1069 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12

def no1070 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaeaaaeaefeaaaebaeb) 12

def no1071 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaeaaaeaefeabfaebaeb) 12

def no1072 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12

def no1073 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb) 12

def no1074 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaeaefeaaaebaebaeb) 12

def no1075 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12

def no1076 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaeaeaeaabaebaebaeb) 12

def no1077 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaeaeaeafebaebaebaeb) 12

def no1078 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffaaaeaefeaaaebaebaebaeb) 12

def no1079 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faeabfafeaaffaaaeaefeabfaebaebaebaeb) 12

def no1080 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaeaeaeaabaebaebaebaeb) 12

def no1081 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaeaeaeafebaebaebaebaeb) 12

def no1082 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffaaaeaefeaaaebaebaebaebaeb) 12

def no1083 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3faeabfafffaaffaaaeaefeabfaebaebaebaebaeb) 12

def no1084 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaeaeaeaabaebaebaebaebaeb) 10

def no1085 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaeaeaeafebaebaebaebaebaeb) 12

def no1086 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffaaaeaefeaaaebaebaebaebaebaeb) 12

def no1087 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x2feaaffaeabffeffaaffaaaeaefeabfaebaebaebaebaebaeb) 12

def no1088 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaeaeaeaabaebaebaebaebaebaeb) 12

def no1089 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaeaeaeafebaebaebaebaebaebaeb) 12

def no1090 : LOp :=
  .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffaaaeaefeaaaebaebaebaebaebaebaeb) 12

def no1091 : LOp :=
  .run [.go [] 0] 12 (bs 210 0x2feaaffaebfaafeffaaffaaaeaefeabfaebaebaebaebaebaebaeb) 12

def no1092 : LOp :=
  .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaeaeaeaabaebaebaebaebaebaebaeb) 12

def no1093 : LOp :=
  .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaeaeaeafebaebaebaebaebaebaebaeb) 12

def no1094 : LOp :=
  .run [.go [] 0] 12 (bs 222 0x2feaaffaebfafefeffaaffaaaeaefeaaaebaebaebaebaebaebaebaeb) 12

def no1095 : LOp :=
  .run [.go [] 0] 12 (bs 226 0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12

def no1096 : LOp :=
  .run [.go [] 0, .lev 17 my69] 12 (bs 56 0xbffeabfffafeab) 12

def nl86 : List LOp :=
  [no1055, no1056, no1057, no1058, no1059, no1060, no1061, no1062, no1063, no1064, no1065, no1066, no1067, no1068, no1069, no1070, no1071, no1072, no1073, no1074, no1075,
    no1076, no1077, no1078, no1079, no1080, no1081, no1082, no1083, no1084, no1085, no1086, no1087, no1088, no1089, no1090, no1091, no1092, no1093, no1094, no1095,
    no1096]

def na36 : SlowC :=
  ⟨ns472, np166, [1, 3], (bs 54 0x3fabfbffebbfeb), (bs 56 0x7df1fdfdf1fc1f), 1, ns473, nl86⟩

def ns474 : List Bool :=
  bs 176 0xaaffaefeffaaffaaffaebbfbfeabfebafeaaffbfaaab

def ny48 : Key :=
  ⟨nm0, false, ns474, 133⟩

def ns475 : List Bool :=
  bs 306 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebababfaffbfabbfebfaaab

def ny49 : Key :=
  ⟨nm0, false, ns475, 139⟩

def np167 : List Op :=
  (List.flatten [gs 9, [.go [1] 0], gs 4, [.lev 8 my70], gs 11, [.go [1] 0], gs 8, [.lev 11 my13], gs 4, [.ink 1 iy6, .go [] 0, .go [] 0, .ink 1 iy1], gs 25, [.go [1, 1,
    1] 0], gs 12, [.lev 20 my71], gs 3, [.go [1, 1] 0, .go [0] 2], gs 11, [.ink 2 iy88], gs 6, [.ink 2 iy27, .go [] 0, .go [1] 2, .lev 2 my3], gs 3])

def ns476 : List Bool :=
  bs 62 0x3ffeabfaffbfbfeb

def no1097 : LOp :=
  .run [.go [] 0, .ink 2 iy19] 12 (bs 12 0xfeb) 11

def nl87 : List LOp :=
  [no1097, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na37 : SlowC :=
  ⟨ns475, np167, [1], ns476, (bs 56 0x7df01ffc07dfff), 0, (bs 56 0xaafebfefeffaeb), nl87⟩

def np168 : List Op :=
  (List.flatten [gs 9, [.go [1] 0], gs 4])

def nm12 : Mark :=
  ⟨bs 64 0xaafebfeabfeaabaa, bs 68 0xaafebfeabfeaababf, bs 66 0x2abfaffaaffaafeaa, bs 70 0x2abfaffaaffaafeabf⟩

def ns477 : List Bool :=
  bs 246 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaffaabfaffaaffaaab

def ny50 : Key :=
  ⟨nm12, false, ns477, 126⟩

def nm13 : Mark :=
  ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩

def ns478 : List Bool :=
  bs 100 0xfffabfbffebfeababbfeabfab

def ny51 : Key :=
  ⟨nm13, false, ns478, 120⟩

def ns479 : List Bool :=
  bs 98 0x3ffeafefffaffaaeaeffaafff

def ns480 : List Bool :=
  bs 92 0x7c07ffc7f7f07c07c7f07ff

def ns481 : List Bool :=
  bs 92 0xbffebabfaaababbfebfbfeb

def no1098 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffebabfaaababbfffbfbfeb) 12

def no1099 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 76 0xbffebabffefeabfebab) 12

def no1100 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffebabffefeabfebfeb) 12

def no1101 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffebbfaafeaebfaabfeb) 12

def no1102 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffebbfaafeaebffeabfeb) 12

def no1103 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffebbfaaffffffbfeabfeb) 12

def no1104 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffebbfafeaaaabfbfeabfeb) 12

def no1105 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbffebbfafeaaabfbfbfeabfeb) 12

def no1106 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 64 0xbffebbfafeafeaab) 12

def no1107 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbffebbfafeafeafeb) 12

def no1108 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbffebbfafefeaaaaeb) 12

def no1109 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbffebbfafefeaabfaeb) 12

def no1110 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffebbfafefefeaabaeb) 12

def no1111 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffebbfafefefeafebaeb) 12

def no1112 : LOp :=
  .run [.go [] 0, .lev 4 my3] 12 (bs 50 0x2fffaefffbfab) 12

def no1113 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2fffaefffbffeb) 12

def no1114 : LOp :=
  .far 0 (bs 47 0x3e003fffef80) [5] (bs 86 0x3faeaaaaeaeffaeaabbfeb)

def no1115 : LOp :=
  .run [.go [] 0, .ink 1 iy18] 12 (bs 60 0xfebafeaababbfeb) 12

def no1116 : LOp :=
  .run [.go [] 0, .ink 1 iy72] 12 (bs 42 0x2feaafffeab) 10

def nl88 : List LOp :=
  [no1098, no1099, no1100, no1101, no1102, no1103, no1104, no1105, no1106, no1107, no1108, no1109, no1110, no1111, no1112, no1113, no1114, no1115, no1116, no3, no4, no5,
    no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na38 : SlowC :=
  ⟨ns478, [.go [] 0], [1], ns479, ns480, 0, ns481, nl88⟩

def no1117 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffebbffefeaeaaaaebaeb) 12

def nl89 : List LOp :=
  [no1098, no1099, no1100, no1101, no1102, no1103, no1104, no1105, no1106, no1107, no1108, no1109, no1110, no1111, no1117]

def ny52 : Key :=
  ⟨nm0, true, (bs 50 0x2fffaefffbfab), 120⟩

def ns482 : List Bool :=
  bs 128 0xbfbfeabfebbfbfebaaffbffebafeffab

def ns483 : List Bool :=
  bs 106 0x3faffabaaababfebbffefeaebab

def np169 : List Op :=
  (List.flatten [gs 10, [.ink 1 iy89], gs 16, [.lev 9 my3, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .ink 1 iy5], gs 9, [.ink 2 iy15], gs 4, [.lev 3 my3, .go [] 0, .go []
    1], gs 5, [.go [1] 2], gs 3, [.go [1] 2, .go [] 0]])

def ns484 : List Bool :=
  bs 120 0xfffaabfffbfbfeabfaffaaffbfbfeb

def ns485 : List Bool :=
  bs 114 0x1f7c07ff1fff01f7ffc07ff7f07c0

def ns486 : List Bool :=
  bs 146 0x2feaaffaeaaaeaefeffaafebfeabfefeffaeb

def no1118 : LOp :=
  .run [.go [] 0, .ink 2 iy90] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl90 : List LOp :=
  [no1118]

def nk55 : Kind :=
  .fast nl90 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc152 : Cell :=
  ⟨[], 0, ns482, [.go [1] 0, .go [] 0, .go [1, 1, 1, 2] 2], .turn (bs 32 0xaaffbfab) ns483 np169 [1] ns484 ns485 4 ns486 nk55⟩

def ns487 : List Bool :=
  bs 132 0xbfbfeabfebbfbfebafebfabaaafebabab

def ns488 : List Bool :=
  bs 104 0xbfbfeabfebbfbffffeffbfabab

def np170 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1, 2] 2, .go [] 0, .go [] 0, .ink 1 iy1], gs 34, [.lev 18 my15], gs 3, [.ink 1 iy1], gs 17, [.go [] 1], gs 23, [.go [] 1, .lev 22
    my72], gs 3, [.go [1] 2], gs 3])

def ns489 : List Bool :=
  bs 82 0x3ffeabfbfbfeabfeabfeb

def ns490 : List Bool :=
  bs 76 0x7df1fff1fff01ffdfff

def ns491 : List Bool :=
  bs 76 0xaaaefeffaaffaaffaeb

def no1119 : LOp :=
  .run [.go [] 0, .ink 2 iy34] 12 (bs 10 0x3eb) 13

def nl91 : List LOp :=
  [no1119, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk56 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl91 1

def nc153 : Cell :=
  ⟨[], 0, ns487, (List.flatten [gs 3, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) ns488 np170 [1] ns489 ns490 0 ns491 nk56⟩

def ns492 : List Bool :=
  bs 130 0x2feffaaffaefeffaeabfefefffafeffab

def ns493 : List Bool :=
  bs 106 0x2feffaaffaefefffebffefffeab

def np171 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1, 1, 2] 2], gs 11, [.ink 2 iy38], gs 16, [.lev 9 my3, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .ink 1 iy5], gs 9, [.ink 2 iy15], gs
    4, [.lev 3 my3, .go [] 0, .go [] 1], gs 5, [.go [1] 2], gs 3, [.go [1] 2, .go [] 0]])

def nc154 : Cell :=
  ⟨[], 0, ns492, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns493 np171 [1] ns484 ns485 4 ns486 nk55⟩

def ns494 : List Bool :=
  bs 130 0x2feffaaffaefeffaeabfeffffefebabab

def ns495 : List Bool :=
  bs 92 0xbfbfeabfebbfbfffaaefeab

def np172 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 2] 2], gs 5, [.ink 2 iy19], gs 4, [.lev 3 my3], gs 6, [.go [1] 3, .ink 1 iy6], gs 9, [.ink 2 iy15, .go [] 0, .go [1] 2, .ink 1 iy18]])

def nc155 : Cell :=
  ⟨[1], 0, ns494, (List.flatten [[.go [1] 0], gs 4, [.go [1, 1] 0]]), .turn (bs 50 0x2abfaffbfabab) ns495 np172 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34
    0x2feabbfeb) nk11⟩

def ns496 : List Bool :=
  bs 64 0xbfbfeabfebbfbfeb

def nm14 : Mark :=
  ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩

def ns497 : List Bool :=
  bs 84 0xfebfbffeababfebaafeab

def ny53 : Key :=
  ⟨nm14, false, ns497, 120⟩

def np173 : List Op :=
  (List.flatten [gs 7, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy91], gs 3, [.ink 1 iy7, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy1], gs 3, [.go [] 1, .go [] 0, .go [1] 2,
    .ink 1 iy15], gs 9])

def ns498 : List Bool :=
  bs 62 0x3ffffbfabfaebaeb

def ns499 : List Bool :=
  bs 72 0xfebbfeaaaaebaebaeb

def no1120 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebbfeaabfaebaebaeb) 12

def no1121 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12

def no1122 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12

def no1123 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaababbfeaaaaebaebaebaeb) 9

def no1124 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12

def no1125 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12

def no1126 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12

def no1127 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12

def no1128 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebafeaababbfeaabfaebaebaebaebaeb) 12

def no1129 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12

def no1130 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebafeaababbfefeafebaebaebaebaebaeb) 12

def no1131 : LOp :=
  .run [.go [] 0, .lev 12 my28] 12 (bs 42 0x2feaafffeab) 10

def nl92 : List LOp :=
  [no1120, no1121, no1122, no1123, no1124, no1125, no1126, no1127, no1128, no1129, no1130, no1131, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15,
    no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na39 : SlowC :=
  ⟨ns497, np173, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def no1132 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbfaabfffaaeaababbfeaaaaebaebaebaebaebaeb) 10

def nl93 : List LOp :=
  [no1120, no1121, no1122, no1123, no1124, no1125, no1126, no1127, no1128, no1129, no1130, no1132]

def nm15 : Mark :=
  ⟨bs 46 0x2aababbfeaaa, bs 50 0x2aababbfeaabf, bs 48 0xaaaeaeffbfaa, bs 52 0xaaaeaeffbfabf⟩

def ny54 : Key :=
  ⟨nm15, true, (bs 42 0x2feaafffeab), 120⟩

def ns500 : List Bool :=
  bs 240 0xbfbfefeffaeabfebbfabbfebaaffbfbfefeaeffaebaaffbfbfebfafeffab

def ns501 : List Bool :=
  bs 216 0xbfbfefeffaeabfebbfabbfebaaffbfbfefeaeffaebafebfabfeaab

def np174 : List Op :=
  (List.flatten [gs 17, [.go [1] 0, .lev 10 my31, .go [] 0, .go [1, 1, 1, 1, 1, 1, 2] 2, .go [] 0, .go [1] 3], gs 16, [.lev 11 my0], gs 5, [.ink 1 iy0], gs 5, [.ink 2
    iy18], gs 5, [.go [] 1], gs 12, [.lev 10 my73], gs 3, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.go [] 1, .ink 1 iy10], gs 5, [.go [] 1, .ink 1 iy10], gs 3,
    [.go [1] 2, .ink 2 iy18]])

def nc156 : Cell :=
  ⟨[], 0, ns500, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns501 np174 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns502 : List Bool :=
  bs 244 0xbfbfefeffaeabfebbfabbfebaaffbfbfefeaeffaebafebfabafefefebabab

def ns503 : List Bool :=
  bs 214 0x2feffbfbfebaaffaefeaeffaeabfefeffbffffaaabbfabfeafeaab

def np175 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0], gs 8, [.ink 2 iy15], gs 3, [.ink 1 iy18], gs 12, [.lev 7 my31], gs 7, [.go [1] 0, .lev 5 my3], gs 9, [.go [1, 1,
    1, 2, 3] 3], gs 19, [.go [] 1], gs 8, [.lev 20 my26], gs 6, [.lev 4 my3], gs 6, [.go [] 1, .ink 2 iy4], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc157 : Cell :=
  ⟨[], 0, ns502, (List.flatten [[.go [1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns503 np175 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns504 : List Bool :=
  bs 242 0x2feffbfbfebaaffaefeaeffaeabfefeffbfabbfebaebfafeaebfabafeffab

def ns505 : List Bool :=
  bs 214 0x2feffbfbfebaaffaefeaeffaebffeaaafeaebababbfababafeffab

def np176 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy1], gs 3, [.go [1, 1, 1, 1, 1, 2, 3] 3, .go [] 0, .go [] 0, .ink 1 iy16], gs 5, [.ink 1 iy0], gs 8, [.lev 5 my3], gs 10, [.lev 6 my3], gs
    6, [.ink 2 iy22], gs 10, [.ink 2 iy11], gs 16, [.lev 9 my1], gs 8, [.ink 2 iy19], gs 8, [.lev 5 my3], gs 5, [.go [] 1, .ink 2 iy44], gs 9])

def nc158 : Cell :=
  ⟨[], 0, ns504, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns505 np176 [1, 3] ns41 ns42 1 ns43 nk6⟩

def ns506 : List Bool :=
  bs 242 0x2feffbfbfebaaffaefeaeffaeabfefeffbfabbfebaeabfefefffeafebabab

def ns507 : List Bool :=
  bs 222 0x2feffbfbfebaaffaefeaeffaeabfefeffbfabbfebaebfafeaebfbfab

def np177 : List Op :=
  (List.flatten [gs 5, [.go [1] 0, .ink 1 iy48, .go [] 0, .go [1, 1, 1, 1, 1, 1, 2] 2, .go [] 0, .go [1] 3], gs 16, [.lev 11 my0], gs 5, [.ink 1 iy0], gs 5, [.ink 2
    iy18], gs 5, [.go [] 1], gs 12, [.lev 10 my73], gs 3, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.go [] 1, .ink 1 iy10], gs 5, [.go [] 1, .ink 1 iy10], gs 3,
    [.go [1] 2, .ink 2 iy18]])

def nc159 : Cell :=
  ⟨[1], 0, ns506, (gs 5), .turn (bs 40 0xaaffbfabab) ns507 np177 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns508 : List Bool :=
  bs 168 0xbfbfefeffaeabfebbfabbfebaaffbfbfefeaeffaeb

def nm16 : Mark :=
  ⟨bs 50 0x2feffbfababaa, bs 54 0x2feffbfabababf, bs 52 0xbfbfefeaefeaa, bs 56 0xbfbfefeaefeabf⟩

def ns509 : List Bool :=
  bs 226 0x2abfeabfebbfabbfefefebfebbfbfebfafeaefeabfafeaeaabbfeffab

def ny55 : Key :=
  ⟨nm16, false, ns509, 120⟩

def np178 : List Op :=
  (List.flatten [gs 8, [.ink 2 iy89], gs 5, [.go [1, 1, 1] 0, .ink 1 iy10], gs 20, [.lev 11 my1], gs 10, [.ink 1 iy89], gs 4, [.ink 2 iy7], gs 3, [.go [1, 1, 0, 3] 2]])

def ns510 : List Bool :=
  bs 136 0xfffabfbffebfeababbfffaeffbffebbfeb

def ns511 : List Bool :=
  bs 130 0x1f7c7f00007ffdf007f7f07c07c7f07ff

def ns512 : List Bool :=
  bs 130 0x2fffaeafebfaaffafffebfabaeaeffaeb

def no1133 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2fffaeafebfaaffafffffaaabfeaeffaeb) 12

def no1134 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x2fffaeafebfaaffafffffaabfafeaeffaeb) 12

def no1135 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x2fffaeafebfaaffafffffaabffefeaeffaeb) 12

def no1136 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x2fffaeafebfaaffaffffffebfbfefeaeffaeb) 12

def no1137 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x2fffaeafebfaaffaffffffffbfbfefeaeffaeb) 12

def no1138 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x2ffffffaaaeabfeaaaaebaeffbfbfefeaeffaeb) 12

def no1139 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x2ffffffaaaeabfeaabffebfeffbfbfefeaeffaeb) 12

def no1140 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x2ffffffaaaeabfeaabffffafeffbfbfefeaeffaeb) 12

def no1141 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x2ffffffaaaeabfeaabfffffefeffbfbfefeaeffaeb) 12

def no1142 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x2ffffffabffebfaaefeaebbfefeffbfbfefeaeffaeb) 12

def no1143 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x2ffffffabffebfbfaeaaaffbfefeffbfbfefeaeffaeb) 12

def no1144 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x2ffffffabffebfbfaeaafebfbfefeffbfbfefeaeffaeb) 12

def no1145 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x2ffffffabffebfbfaeaafffbfbfefeffbfbfefeaeffaeb) 12

def no1146 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x2ffffffabffebfbfaffafeffbfbfefeffbfbfefeaeffaeb) 12

def no1147 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x2ffffffabffebfbfafffefeffbfbfefeffbfbfefeaeffaeb) 12

def no1148 : LOp :=
  .run [.go [] 0, .ink 2 iy92] 12 (bs 92 0xfebaaabfaabfbfeaeaeffab) 11

def no1149 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebaaabfaabfbfeaeaefffeb) 12

def no1150 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebaaabffeaabfeaaaffaeaeb) 12

def no1151 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaabffeaabfeaaaffaffaeb) 12

def no1152 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaabffeaabfebfafeaaffaeb) 12

def no1153 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaabffeaabfebfafffaaffaeb) 12

def no1154 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaabffefebfaabffeffaaffaeb) 12

def no1155 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaabffefebfabfaafeffaaffaeb) 12

def no1156 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaabffefebfabfafefeffaaffaeb) 12

def no1157 : LOp :=
  .run [.go [] 0, .ink 2 iy16] 12 (bs 82 0x3faeaaafffbffeaaafeab) 12

def no1158 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeaaafffbffeaaafefeb) 12

def no1159 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faeaaafffbffeaafefeaeb) 12

def no1160 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faeaaafffbffeaafefffaeb) 12

def no1161 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeaaafffbffefefeaeffaeb) 12

def no1162 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 64 0xfebafebfbfeabfab) 12

def no1163 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebafebfbfeabffeb) 12

def no1164 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebafffbfbfebfbfeb) 12

def no1165 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebafffbfbfffbfbfeb) 12

def no1166 : LOp :=
  .far 2 (bs 85 0xf80ffe0fe0fff80fe0f80) [4] (bs 116 0xbfaabfebaafebbfebffebabbfbfeb)

def no1167 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 96 0xbfaabfebaafebbfebffebfeb) 12

def no1168 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbffeabfffafeaeaaaabaabfeb) 12

def no1169 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbffeabfffafeaeaaaabfeabfeb) 12

def no1170 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbffeabfffafeaeaafeabfeabfeb) 12

def no1171 : LOp :=
  .run [.go [] 0, .ink 1 iy10] 12 (bs 74 0x2fffaafffebfabfeaab) 12

def no1172 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2fffaafffebfabfeafeb) 12

def no1173 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2fffaafffebfbfaaaaaeb) 12

def no1174 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2fffaafffebfbfaaabfaeb) 12

def no1175 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2fffaafffebfbfafeaabaeb) 12

def no1176 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2fffaafffebfbfafeafebaeb) 12

def no1177 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2fffaafffebfbffeaaaaebaeb) 12

def no1178 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2fffaafffebfbffeaabfaebaeb) 12

def no1179 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2fffaafffebfbffefeaabaebaeb) 12

def no1180 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2fffaafffebfbffefeafebaebaeb) 12

def no1181 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2fffafeaaabfabbfeaaaaebaebaeb) 12

def no1182 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2fffafeaaabfabbfeaabfaebaebaeb) 12

def no1183 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2fffafeaaabfabbfefeaabaebaebaeb) 12

def no1184 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2fffafeaaabfabbfefeafebaebaebaeb) 12

def no1185 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2fffafeaabfbfabbfeaaaaebaebaebaeb) 12

def no1186 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2fffafeaabfbfabbfeaabfaebaebaebaeb) 12

def no1187 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x2fffafeaabfbfabbfefeaabaebaebaebaeb) 12

def no1188 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x2fffafeaabfbfabbfefeafebaebaebaebaeb) 12

def no1189 : LOp :=
  .run [.go [] 0, .lev 10 my31] 12 (bs 46 0x2fffafefeaab) 12

def no1190 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2fffafefeafeb) 12

def no1191 : LOp :=
  .far 0 (bs 43 0x3effffe0f80) [4] (bs 74 0x2feaaffaeaaaeaaaaeb)

def no1192 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaaffaeaaaeaabfaeb) 12

def no1193 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feaaffaeaaaefeaabaeb) 12

def no1194 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaaffaeaaaefeafebaeb) 12

def no1195 : LOp :=
  .run [.go [] 0, .lev 4 my3] 12 (bs 52 0xbfaabfebaafeb) 12

def no1196 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xbffeabfebaaaeb) 12

def no1197 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xbffeabfebabfaeb) 12

def no1198 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbffeabfffaaabaeb) 12

def no1199 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbffeabfffaafebaeb) 12

def no1200 : LOp :=
  .far 0 (bs 61 0xfbefbffe00fff80) [5] (bs 100 0xfebaaaabfebaaababaaaebaeb)

def no1201 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaaabfebaaabababfaebaeb) 12

def no1202 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaaabfebaaabbfaaabaebaeb) 12

def no1203 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaabfebaaabbfaafebaebaeb) 12

def no1204 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaabfebfeaababaaaebaebaeb) 12

def no1205 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaabfebfeaabababfaebaebaeb) 12

def no1206 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaaabfebfeaabbfaaabaebaebaeb) 12

def no1207 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaaabfebfeaabbfaafebaebaebaeb) 12

def no1208 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaafebfaabfeaababaaaebaebaebaeb) 12

def no1209 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaafebfaabfeaabababfaebaebaebaeb) 12

def no1210 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaafebfaabfeaabbfaaabaebaebaebaeb) 12

def no1211 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaafebfaabfeaabbfaafebaebaebaebaeb) 12

def no1212 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaafebffeabfeaababaaaebaebaebaebaeb) 12

def no1213 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaafebffeabfeaabababfaebaebaebaebaeb) 12

def no1214 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaafebffeabfeaabbfaaabaebaebaebaebaeb) 12

def no1215 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaafebffeabfeaabbfaafebaebaebaebaebaeb) 12

def no1216 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xbfaabfebaafffbfeabfeaababaaaebaebaebaebaebaeb) 10

def no1217 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xbfaabfebaafffbfeabfeaabababfaebaebaebaebaebaeb) 12

def no1218 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xbfaabfebaafffbfeabfeaabbfaaabaebaebaebaebaebaeb) 12

def no1219 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xbfaabfebaafffbfeabfeaabbfaafebaebaebaebaebaebaeb) 12

def no1220 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xbfaabfebafeabfbfeabfeaababaaaebaebaebaebaebaebaeb) 12

def no1221 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xbfaabfebafeabfbfeabfeaabababfaebaebaebaebaebaebaeb) 12

def no1222 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xbfaabfebafeabfbfeabfeaabbfaaabaebaebaebaebaebaebaeb) 12

def no1223 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xbfaabfebafeabfbfeabfeaabbfaafebaebaebaebaebaebaebaeb) 12

def no1224 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xbfaabfebafebfbfbfeabfeaababaaaebaebaebaebaebaebaebaeb) 12

def no1225 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xbfaabfebafebfbfbfeabfeaabababfaebaebaebaebaebaebaebaeb) 12

def no1226 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xbfaabfebafebfbfbfeabfeaabbfaaabaebaebaebaebaebaebaebaeb) 12

def no1227 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xbfaabfebafebfbfbfeabfeaabbfaafebaebaebaebaebaebaebaebaeb) 12

def no1228 : LOp :=
  .run [.go [] 0, .lev 18 my9] 12 (bs 56 0xbffeabfffafeab) 12

def nl94 : List LOp :=
  [no1133, no1134, no1135, no1136, no1137, no1138, no1139, no1140, no1141, no1142, no1143, no1144, no1145, no1146, no1147, no1148, no1149, no1150, no1151, no1152, no1153,
    no1154, no1155, no1156, no1157, no1158, no1159, no1160, no1161, no1162, no1163, no1164, no1165, no1166, no1167, no1168, no1169, no1170, no1171, no1172, no1173,
    no1174, no1175, no1176, no1177, no1178, no1179, no1180, no1181, no1182, no1183, no1184, no1185, no1186, no1187, no1188, no1189, no1190, no1191, no1192, no1193,
    no1194, no1195, no1196, no1197, no1198, no1199, no1200, no1201, no1202, no1203, no1204, no1205, no1206, no1207, no1208, no1209, no1210, no1211, no1212, no1213,
    no1214, no1215, no1216, no1217, no1218, no1219, no1220, no1221, no1222, no1223, no1224, no1225, no1226, no1227, no1228]

def na40 : SlowC :=
  ⟨ns509, np178, [1], ns510, ns511, 0, ns512, nl94⟩

def np179 : List Op :=
  (List.flatten [gs 8, [.ink 2 iy89], gs 5, [.go [1, 1, 1] 0, .ink 1 iy10], gs 20])

def ns513 : List Bool :=
  bs 158 0x2abfeabfebbffebafffaeafebfabfaaaeffaebab

def ny56 : Key :=
  ⟨nm2, false, ns513, 120⟩

def ns514 : List Bool :=
  bs 170 0x2abfeabfebbfbfefefebfebaefeffbfabfebafeffab

def ns515 : List Bool :=
  bs 138 0x2abfeabfebbfbfefefffaabfeaeaafeabab

def np180 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .ink 1 iy1], gs 9, [.go [1, 1] 0], gs 8, [.lev 10 my24], gs 29, [.go [1] 2, .lev 16 my74, .go [] 0]])

def nc160 : Cell :=
  ⟨[], 0, ns514, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns515 np180 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns516 : List Bool :=
  bs 174 0x2abfeabfebbfbfefefebfebaefeffbffebaaafebabab

def ns517 : List Bool :=
  bs 146 0x2abfeabfebbfbfefefffabfaaafeaaaffabab

def np181 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy1], gs 4, [.lev 3 my3], gs 3, [.go [1, 1] 0, .lev 3 my3], gs 8, [.lev 5 my2], gs 29, [.go [1] 2, .lev 16 my74, .go [] 0]])

def nc161 : Cell :=
  ⟨[], 0, ns516, [.go [] 0, .go [1] 0, .go [] 0, .go [] 0], .turn (bs 40 0xaaffbfabab) ns517 np181 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns518 : List Bool :=
  bs 172 0xaaffaaffaefeffbfbfaffaebbfbfefeaefffafeffab

def ns519 : List Bool :=
  bs 136 0xafeaaaefeaaabfbfebbfabaeaaaefffeab

def np182 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy0], gs 6, [.go [0] 2, .ink 2 iy10], gs 28, [.lev 15 my75], gs 5, [.ink 2 iy7, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .go [1] 3], gs 3])

def ns520 : List Bool :=
  bs 88 0xfffaafeabfefefebfefeff

def ns521 : List Bool :=
  bs 82 0x1f01ffc07c1ffc7ffdfff

def ns522 : List Bool :=
  bs 82 0x2aabaaffbfbfaffbfbfeb

def no1229 : LOp :=
  .run [.go [] 0, .ink 1 iy93] 12 (bs 10 0x3eb) 13

def nl95 : List LOp :=
  [no1229, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk57 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl95 1

def nc162 : Cell :=
  ⟨[], 0, ns518, [.go [1, 1] 0, .go [] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns519 np182 [1] ns520 ns521 0 ns522 nk57⟩

def ns523 : List Bool :=
  bs 172 0xaaffaaffaefeffbfbfaffaebbfbfefeafffefebabab

def ns524 : List Bool :=
  bs 142 0x2abfeabfebbfbfefefffaabfeaebfabfeaab

def np183 : List Op :=
  (List.flatten [gs 17, [.go [1, 1] 0], gs 8, [.lev 14 my76], gs 29, [.go [1] 2, .lev 16 my74, .go [] 0]])

def nc163 : Cell :=
  ⟨[1], 0, ns523, (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0]]), .turn (bs 50 0x2abfaffbfabab) ns524 np183 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20
    0xaaaeb) nk0⟩

def ns525 : List Bool :=
  bs 96 0xaaffaaffaefeffbfbfaffaeb

def nm17 : Mark :=
  ⟨bs 52 0xbfbfaffbfabaa, bs 56 0xbfbfaffbfababf, bs 54 0x2fefebfefefeaa, bs 58 0x2fefebfefefeabf⟩

def ns526 : List Bool :=
  bs 292 0xbfbfefeffaebaaffaaffaebbfbfebaeabfefeffaaffbfbfebaefeaeffaebabbfafeaafeab

def ny57 : Key :=
  ⟨nm17, false, ns526, 120⟩

def np184 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 2 iy7], gs 3, [.go [1] 0], gs 3, [.ink 2 iy0], gs 3, [.go [1] 0, .ink 1 iy1], gs 6, [.ink 1 iy35], gs 3, [.ink 1 iy1], gs 4, [.ink
    1 iy0], gs 4, [.ink 1 iy1], gs 3, [.ink 1 iy1], gs 6, [.lev 4 my3], gs 8, [.lev 5 my3], gs 5, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 iy15], gs 5, [.ink 2
    iy7], gs 6, [.lev 4 my3], gs 4, [.ink 1 iy1], gs 20, [.lev 11 my1], gs 3, [.ink 1 iy7, .go [] 0, .go [1, 2] 2], gs 4, [.ink 1 iy76, .go [] 0, .go [1] 3], gs 6, [.go
    [] 1, .ink 1 iy94, .go [] 0, .go [] 0, .go [] 2], gs 6, [.go [] 1, .ink 1 iy27], gs 4, [.ink 2 iy18, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def ns527 : List Bool :=
  bs 90 0x3ffffaaffbfabfaebaebaeb

def ns528 : List Bool :=
  bs 84 0x7df7df7df7dffffc7ffc0

def ns529 : List Bool :=
  bs 100 0xfebbfeabfeaaaaebaebaebaeb

def no1230 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebbfeabfeaabfaebaebaebaeb) 12

def no1231 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebbfeabfefeaabaebaebaebaeb) 12

def no1232 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebbfeabfefeafebaebaebaebaeb) 12

def no1233 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaaaababbfeabfeaaaaebaebaebaebaeb) 9

def no1234 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaaaababbfeabfeaabfaebaebaebaebaeb) 12

def no1235 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaaaababbfeabfefeaabaebaebaebaebaeb) 12

def no1236 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaaaababbfeabfefeafebaebaebaebaebaeb) 12

def no1237 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebafeaababbfeabfeaaaaebaebaebaebaebaeb) 12

def no1238 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebafeaababbfeabfeaabfaebaebaebaebaebaeb) 12

def no1239 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebafeaababbfeabfefeaabaebaebaebaebaebaeb) 12

def no1240 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebafeaababbfeabfefeafebaebaebaebaebaebaeb) 12

def no1241 : LOp :=
  .run [.go [] 0, .lev 14 my77] 12 (bs 42 0x2feaafffeab) 10

def nl96 : List LOp :=
  [no1230, no1231, no1232, no1233, no1234, no1235, no1236, no1237, no1238, no1239, no1240, no1241, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15,
    no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na41 : SlowC :=
  ⟨ns526, np184, [1], ns527, ns528, 2, ns529, nl96⟩

def np185 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 2 iy7], gs 3, [.go [1] 0], gs 3, [.ink 2 iy0], gs 3, [.go [1] 0, .ink 1 iy1], gs 6, [.ink 1 iy35], gs 3, [.ink 1 iy1], gs 4, [.ink
    1 iy0], gs 4, [.ink 1 iy1], gs 3, [.ink 1 iy1], gs 6])

def ns530 : List Bool :=
  bs 176 0xbfbfefeffaebaaffaaffaebbfbfebaffaafeaeaaaaab

def ny58 : Key :=
  ⟨nm0, false, ns530, 152⟩

def ns531 : List Bool :=
  bs 306 0x2abfebaaffaefeffaeabfebbfbfeabfaffaeabfebbfbfebaefeaeffaebbfbfaffbffebafeffab

def ns532 : List Bool :=
  bs 278 0x2abfebaaffaefeffaeabfebbfbfeabfaffaeabfebbfbfebaefffaeaafffffaaaaaebab

def np186 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy10], gs 10, [.lev 6 my3, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.ink 1 iy1], gs 3,
    [.ink 1 iy1], gs 3, [.ink 1 iy18], gs 4, [.lev 3 my3, .go [] 0, .go [1, 1, 1, 1] 0], gs 10, [.ink 1 iy95], gs 5, [.go [1, 1, 1] 0], gs 9, [.go [1, 0, 3] 2, .lev 9
    my3], gs 3, [.ink 1 iy5, .go [] 0]])

def ns533 : List Bool :=
  bs 84 0xfffaafebbfeaaafffeabf

def ns534 : List Bool :=
  bs 78 0x1f7ffdfc1f07c7f01fff

def ns535 : List Bool :=
  bs 78 0x3fbfbfeaafeababaaaeb

def no1242 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3fbfbfeaafeabababfaeb) 12

def no1243 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3fbfbfeaafeabbfaaabaeb) 12

def no1244 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3fbfbfeaafeabbfaafebaeb) 12

def no1245 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3fbfbfffaafeababaaaebaeb) 12

def no1246 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3fbfbfffaafeabababfaebaeb) 12

def no1247 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3fbfbfffaafeabbfaaabaebaeb) 12

def no1248 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3fbfbfffaafeabbfaafebaebaeb) 12

def no1249 : LOp :=
  .run [.go [] 0, .lev 6 my78] 12 (bs 50 0x2feafebffebab) 10

def nl97 : List LOp :=
  [no1242, no1243, no1244, no1245, no1246, no1247, no1248, no1249, no658, no659, no660, no661, no662, no663, no664, no665, no666, no667, no668, no669, no670, no458,
    no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481,
    no482, no483, no484, no485, no486, no487, no488, no489]

def nk58 : Kind :=
  .fast nl97 nl10 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def nc164 : Cell :=
  ⟨[], 0, ns531, [.go [1, 1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns532 np186 [1] ns533 ns534 0 ns535 nk58⟩

def ns536 : List Bool :=
  bs 310 0x2abfebaaffaefeffaeabfebbfbfeabfaffaeabfebbfbfebaefeaeffaebbfbffebfabaaafebabab

def ns537 : List Bool :=
  bs 266 0x2abfebaaffaefeffaeabfebbfbfeabfafffeabbfaabfeabfeafeaaaeaebabbfabab

def np187 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy1], gs 12, [.ink 2 iy38], gs 6, [.ink 1 iy6], gs 5, [.go [1, 1] 0, .lev 4 my61], gs 4, [.ink 2 iy7, .go [1, 1] 0], gs 6, [.go [1, 1] 0],
    gs 5, [.ink 2 iy96], gs 4, [.lev 3 my3, .go [] 0, .go [0] 2, .go [] 0, .go [] 0]])

def ns538 : List Bool :=
  bs 64 0xfffbfeafebfefeff

def no1250 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x3eabfaffbfbfeb) 13

def no1251 : LOp :=
  .run [.go [] 0, .ink 1 iy19] 12 (bs 24 0xbfaaab) 10

def no1252 : LOp :=
  .far 0 (bs 21 0xfbffe) [0] (bs 20 0xaaaeb)

def nl98 : List LOp :=
  [no1250, no1251, .run [.go [] 0] 12 (bs 28 0xbfaafeb) 12, no1252]

def nk59 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl98 0

def nc165 : Cell :=
  ⟨[], 0, ns536, (List.flatten [gs 3, [.go [1, 1, 1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns537 np187 [1] ns538 (bs 58 0x1f01ffc07dfffff) 0 (bs 58 0x2aaabfaffbfbfeb)
    nk59⟩

def ns539 : List Bool :=
  bs 308 0xaaffaeabfebbfbfebaaffaefeffaafebfebaaffaefeffaebbfabbfebaefefebfefefffafeffab

def ns540 : List Bool :=
  bs 280 0xaaffaeabfebbfbfebaaffaefeffaafebfebaaffaefeffaebbffebaabfffaeafefffeab

def np188 : List Op :=
  (List.flatten [gs 5, [.go [1, 1, 1] 0, .ink 2 iy0, .go [] 0, .go [] 0, .ink 1 iy1], gs 10, [.lev 6 my3, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.ink 1 iy1], gs 3, [.ink
    1 iy1], gs 3, [.ink 1 iy18], gs 4, [.lev 3 my3, .go [] 0, .go [1, 1, 1, 1] 0], gs 10, [.ink 1 iy95], gs 5, [.go [1, 1, 1] 0], gs 9, [.go [1, 0, 3] 2, .lev 9 my3], gs
    3, [.ink 1 iy5, .go [] 0]])

def nc166 : Cell :=
  ⟨[], 0, ns539, [.go [1] 0, .go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns540 np188 [1] ns533 ns534 0 ns535 nk58⟩

def ns541 : List Bool :=
  bs 308 0xaaffaeabfebbfbfebaaffaefeffaafebfebaaffaefeffaebbfabbfebaefefebfeffffefebabab

def ns542 : List Bool :=
  bs 266 0x2abfebaaffaefeffaeabfebbfbfeabfaffaeabfebbfbfebaefffaeaaffabbfefeab

def np189 : List Op :=
  (List.flatten [gs 4, [.go [1] 0], gs 5, [.ink 2 iy37], gs 4, [.lev 3 my2, .go [] 0, .go [1] 0, .lev 2 my3, .ink 2 iy0, .ink 1 iy1, .ink 1 iy35, .ink 1 iy1, .ink 1 iy0,
    .ink 1 iy1, .ink 1 iy1]])

def nc167 : Cell :=
  ⟨[1], 0, ns541, (List.flatten [[.go [1] 0], gs 4, [.go [1, 1, 1] 0]]), .calm (bs 50 0x2abfaffbfabab) ns542 np189⟩

def ns543 : List Bool :=
  bs 230 0x2abfebaaffaefeffaeabfebbfbfeabfaffaeabfebbfbfebaefeaeffaeb

def np190 : List Op :=
  (List.flatten [gs 18, [.lev 10 my67, .go [] 0, .go [1] 0, .lev 2 my3], gs 3, [.go [1, 1, 1, 2] 2], gs 3, [.ink 2 iy0], gs 6, [.ink 2 iy0, .go [] 0, .go [1] 3, .go [] 0,
    .go [] 1], gs 8])

def na42 : SlowC :=
  ⟨ns462, np190, [1], ns459, ns460, 0, ns461, nl84⟩

def np191 : List Op :=
  (gs 18)

def ns544 : List Bool :=
  bs 96 0xbfbfaffaefeffaebafefeaab

def ny59 : Key :=
  ⟨nm11, false, ns544, 120⟩

def np192 : List Op :=
  (List.flatten [gs 18, [.lev 10 my67], gs 7, [.go [1, 1, 1] 0], gs 7, [.go [1] 0], gs 23, [.go [1, 1, 0] 2, .lev 21 my68, .go [] 0, .go [] 0, .ink 1 iy1], gs 12, [.lev 7
    my21, .go [] 0, .go [] 1, .go [] 0, .go [] 0]])

def na43 : SlowC :=
  ⟨ns474, np192, [1, 3], (bs 54 0x3fabfbffebbfeb), (bs 56 0x7df1fdfdf1fc1f), 1, ns473, nl86⟩

def ns545 : List Bool :=
  bs 146 0x2abfebbfbfeabfeabfebaefeffaafffeaaaab

def ny60 : Key :=
  ⟨nm11, false, ns545, 120⟩

def np193 : List Op :=
  (List.flatten [gs 11, [.go [1] 0], gs 8, [.lev 11 my13], gs 4, [.ink 1 iy6, .go [] 0, .go [] 0, .ink 1 iy1], gs 25, [.go [1, 1, 1] 0], gs 12, [.lev 20 my71], gs 3, [.go
    [1, 1] 0, .go [0] 2], gs 11, [.ink 2 iy88], gs 6, [.ink 2 iy27, .go [] 0, .go [1] 2, .lev 2 my3], gs 3])

def na44 : SlowC :=
  ⟨ns477, np193, [1], ns476, (bs 56 0x7df01ffc07dfff), 0, (bs 56 0xaafebfefeffaeb), nl87⟩

def np194 : List Op :=
  (List.flatten [gs 11, [.go [1] 0], gs 8])

def ns546 : List Bool :=
  bs 224 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeafffaaababafeabfab

def ny61 : Key :=
  ⟨nm4, false, ns546, 124⟩

def ns547 : List Bool :=
  bs 88 0xaafebfeabfeafebafeffab

def np195 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 my3], gs 3, [.go [] 1, .go [1] 3], gs 3])

def nc168 : Cell :=
  ⟨[], 0, ns547, (gs 4), .turn (bs 48 0xaaffaaffbfab) (bs 56 0xaafebfebffeaab) np195 [1] ns188 ns189 0 ns190 nk26⟩

def ns548 : List Bool :=
  bs 92 0xaafebfeabfebfaaafebabab

def np196 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy25], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc169 : Cell :=
  ⟨[], 0, ns548, (List.flatten [gs 3, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) (bs 60 0xaafffaaababbfab) np196 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb)
    nk0⟩

def ns549 : List Bool :=
  bs 90 0x2abfaffaaffaafffafeffab

def ns550 : List Bool :=
  bs 66 0x2abfaffafeabffeab

def np197 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy6], gs 10, [.lev 6 my3], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc170 : Cell :=
  ⟨[], 0, ns549, (List.flatten [[.go [1, 1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns550 np197 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns551 : List Bool :=
  bs 90 0x2abfaffaaffabffefebabab

def ns552 : List Bool :=
  bs 76 0xbfabbfeabfaffbfabab

def nc171 : Cell :=
  ⟨[1], 0, ns551, (List.flatten [gs 7, [.go [1, 1] 0]]), .turn ns552 (bs 38 0x2bfbfefeab) (List.flatten [gs 3, [.go [] 1, .go [1] 3], gs 3]) [1] ns188 ns189 0 ns190 nk26⟩

def nl99 : List LOp :=
  [no1113, no1114, no1115, no1116, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32
    0xbfaabfeb) 10, no21]

def nl100 : List LOp :=
  [no1113, no1114, no1115, no1116, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no671]

def ns553 : List Bool :=
  bs 168 0xaafebfebbfbfebaeaababbfebaaaeffaebfafeffab

def ns554 : List Bool :=
  bs 140 0xaafebfebbfbfebaeaababbfffaaabaefeab

def np198 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .ink 2 iy0], gs 4, [.ink 1 iy5], gs 4, [.lev 3 my3], gs 7, [.go [1] 2], gs 3, [.ink 1 iy97, .go []
    0]])

def nc172 : Cell :=
  ⟨[], 0, ns553, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns554 np198 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50 0x3faeffaaabfeb) nk52⟩

def ns555 : List Bool :=
  bs 168 0xaafebfebbfbfebaeaababbfffaaabaeaefefebabab

def ns556 : List Bool :=
  bs 138 0x2abfaffaefeffaebbfaafffeaafeaffaaab

def np199 : List Op :=
  (List.flatten [gs 20, [.lev 11 my13], gs 3, [.go [1, 1, 1] 0, .ink 1 iy2], gs 5, [.go [0] 2]])

def ns557 : List Bool :=
  bs 112 0xfeabafffaeffaafeabbfeaabbfeb

def ns558 : List Bool :=
  bs 120 0x7df1fdfff1fc1f7ffc7f07f7f7dfff

def ns559 : List Bool :=
  bs 120 0xaaaebfebabbfeabfaaeffaaaeffaeb

def no1253 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaaafebabababbfeabfaaeffaaaeffaeb) 10

def no1254 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebbfafeffabababbfeabfaaeffaaaeffaeb) 12

def no1255 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaebfabababbfeabfaaeffaaaeffaeb) 9

def no1256 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaaaababbfaaffbfabababbfeabfaaeffaaaeffaeb) 12

def no1257 : LOp :=
  .run [.go [] 0, .ink 2 iy98] 12 (bs 52 0xfebafeaababab) 12

def nl101 : List LOp :=
  [no1253, no1254, no1255, no1256, no1257, no483, no484, no485, no486, no487, no488, no489]

def nk60 : Kind :=
  .fast nl101 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc173 : Cell :=
  ⟨[1], 0, ns555, (List.flatten [[.go [1] 0], gs 7]), .turn (bs 58 0x2feffaaffbfabab) ns556 np199 [2, 3] ns557 ns558 0 ns559 nk60⟩

def ns560 : List Bool :=
  bs 166 0x2abfaffaefeffaebaaaeaefffeaaaebababafeffab

def ns561 : List Bool :=
  bs 146 0x2abfaffaefeffaebaaaeaefffeaafeaaaabab

def np200 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 10, [.lev 6 my3], gs 5, [.ink 2 iy7], gs 9, [.go [1, 1, 1] 0], gs 24, [.lev 18 my27], gs 3, [.go [1] 2, .ink 1 iy10], gs 4, [.go
    [] 1], gs 5, [.go [] 1, .ink 2 iy27], gs 3, [.ink 1 iy1], gs 3, [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc174 : Cell :=
  ⟨[1], 0, ns560, (gs 3), .turn (bs 32 0xaaffbfab) ns561 np200 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns562 : List Bool :=
  bs 170 0x2abfaffaefeffaebaaaeaeffaeaabbfebfeafebabab

def ns563 : List Bool :=
  bs 146 0x2abfaffaefeffaebaaaeaefffeaaaebabbfab

def np201 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .go [1] 0, .go [1, 1, 1] 0], gs 9, [.ink 1 iy99], gs 10, [.lev 6 my3], gs 9, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy100, .go []
    0]])

def nc175 : Cell :=
  ⟨[1], 0, ns562, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) ns563 np201 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50 0x3faeffaaabfeb) nk52⟩

def ns564 : List Bool :=
  bs 130 0x2abfaffaefeffaebaaaeaeffaeaabbfeb

def ns565 : List Bool :=
  bs 132 0xaafebfebbfbfebaeaababbfebfafeffab

def ns566 : List Bool :=
  bs 108 0xaafebfebbfbfebaeaabfebfeaab

def np202 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 1] 0], gs 24, [.lev 18 my27], gs 3, [.go [1] 2, .ink 1 iy10], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy27], gs 3, [.ink 1 iy1], gs
    3, [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc176 : Cell :=
  ⟨[], 0, ns565, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns566 np202 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns567 : List Bool :=
  bs 136 0xaafebfebbfbfebaeaabfebafefefebabab

def ns568 : List Bool :=
  bs 102 0x3fbfbfeaaaaeaabaeaafefeaab

def np203 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .lev 2 my3], gs 10, [.lev 6 my3, .go [] 0, .go [1] 2, .ink 1 iy1], gs 3, [.ink 1 iy1], gs 3, [.ink 1 iy1, .go [] 0, .go [] 0, .go []
    1, .go [] 0, .go [] 0, .ink 1 iy0], gs 8, [.go [] 1, .ink 2 iy15], gs 3, [.go [1] 2, .ink 2 iy18]])

def nc177 : Cell :=
  ⟨[], 0, ns567, (List.flatten [[.go [1, 1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns568 np203 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns569 : List Bool :=
  bs 134 0x2abfaffaefeffaebaaaffaebfabafeffab

def ns570 : List Bool :=
  bs 102 0x2bfbfeaeaeafeafeaabbfeffab

def np204 : List Op :=
  (List.flatten [gs 11, [.ink 2 iy83, .go [] 0, .go [0] 2], gs 7, [.ink 2 iy15, .go [] 0, .go [] 0, .lev 2 my3], gs 3, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc178 : Cell :=
  ⟨[], 0, ns569, [.go [] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns570 np204 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns571 : List Bool :=
  bs 134 0x2abfaffaefeffaebaaaeaefffeafebabab

def ns572 : List Bool :=
  bs 114 0x2abfaffaefeffaebaaaffaebfbfab

def np205 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1] 0], gs 6, [.ink 1 iy91], gs 3, [.go [1] 2, .ink 1 iy10], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy27], gs 3, [.ink 1 iy1], gs 3,
    [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc179 : Cell :=
  ⟨[1], 0, ns571, (gs 5), .turn (bs 40 0xaaffbfabab) ns572 np205 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def np206 : List Op :=
  (List.flatten [gs 10, [.ink 1 iy89], gs 4, [.ink 2 iy7], gs 3, [.go [1, 1, 0, 3] 2]])

def na45 : SlowC :=
  ⟨ns513, np206, [1], ns510, ns511, 0, ns512, nl94⟩

def no1258 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x2fffafefeaabbfabbfeaaaaebaebaebaebaeb) 12

def nl102 : List LOp :=
  [no1133, no1134, no1135, no1136, no1137, no1138, no1139, no1140, no1141, no1142, no1143, no1144, no1145, no1146, no1147, no1148, no1149, no1150, no1151, no1152, no1153,
    no1154, no1155, no1156, no1157, no1158, no1159, no1160, no1161, no1162, no1163, no1164, no1165, no1166, no1167, no1168, no1169, no1170, no1171, no1172, no1173,
    no1174, no1175, no1176, no1177, no1178, no1179, no1180, no1181, no1182, no1183, no1184, no1185, no1186, no1187, no1188, no1258]

def nm18 : Mark :=
  ⟨bs 40 0xbfabbfeaaa, bs 44 0xbfabbfeaabf, bs 42 0x2feaeffbfaa, bs 46 0x2feaeffbfabf⟩

def ny62 : Key :=
  ⟨nm18, true, (bs 46 0x2fffafefeaab), 143⟩

def ns573 : List Bool :=
  bs 400 0xaaffaaffaefeffaefeaeffaebbfbfeabfebaefeffbfbfefeffbfbfefeaeffaebbfabbfebaefeffbfbfaffaeabfebfafeffab

def ns574 : List Bool :=
  bs 376 0xaaffaaffaefeffaefeaeffaebbfbfeabfebaefeffbfbfefeffbfbfefeaeffaebbfabbfebaefeffbfbfaffaebffeaab

def np207 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1] 0], gs 8, [.lev 6 my2], gs 25, [.go [1, 1] 0], gs 20, [.lev 24 my79], gs 3, [.ink 1 iy18], gs 7, [.ink 1
    iy16, .go [] 0, .go [] 0, .lev 2 my3], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy16], gs 6, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy15], gs 6, [.lev 4 my3], gs 5, [.ink
    1 iy0], gs 3, [.go [1, 1, 1] 0, .ink 2 iy7], gs 7, [.ink 1 iy15], gs 3, [.ink 1 iy1], gs 5, [.ink 1 iy0], gs 4, [.ink 2 iy18], gs 4, [.go [0] 2], gs 4])

def ns575 : List Bool :=
  bs 104 0xfefebbffebfebfaaffbfabbfeb

def ns576 : List Bool :=
  bs 112 0x7df1fc1ffc7ffc1f1fffc7f7ffc0

def ns577 : List Bool :=
  bs 128 0xfebbfeaabbfeafeaaaeabfefeaeffaeb

def no1259 : LOp :=
  .run [.go [] 0, .ink 2 iy11] 12 (bs 78 0x3faeffaaaeffabfaafeb) 12

def no1260 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeffabfaeaaaabaaaeb) 12

def no1261 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeffabfaeaaaababfaeb) 12

def no1262 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faeffabfaeaaabfaaabaeb) 12

def no1263 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faeffabfaeaaabfaafebaeb) 12

def no1264 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeffabfaeafeaabaaaebaeb) 12

def no1265 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faeffabfaeafeaababfaebaeb) 12

def no1266 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faeffabfaeafeabfaaabaebaeb) 12

def no1267 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x3faeffabfaeafeabfaafebaebaeb) 12

def no1268 : LOp :=
  .run [.go [] 0, .lev 6 my2] 12 (bs 56 0xfebbfeafffaaab) 12

def no1269 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebbfeafffaafeb) 12

def no1270 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebaaafeffaaaeb) 10

def no1271 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaafeffabfaeb) 12

def no1272 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfebbfaaaeaaaabaeb) 12

def no1273 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfaabfebbfaaaeaaafebaeb) 12

def no1274 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfebbfaaaebfaaaebaeb) 12

def no1275 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfebbfaaaebfabfaebaeb) 12

def no1276 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebbfaaaffaaaabaebaeb) 12

def no1277 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebbfaaaffaaafebaebaeb) 12

def no1278 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfebbfaaaffbfaaaebaebaeb) 12

def no1279 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfaabfebbfaaaffbfabfaebaebaeb) 12

def no1280 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfebbfbfaaffaaaabaebaebaeb) 12

def no1281 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfaabfebbfbfaaffaaafebaebaebaeb) 12

def no1282 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfaabfebbfbfaaffbfaaaebaebaebaeb) 12

def no1283 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbfaabfebbfbfaaffbfabfaebaebaebaeb) 12

def no1284 : LOp :=
  .run [.go [] 0, .lev 9 my1] 12 (bs 52 0xbffeabfebbfab) 12

def no1285 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xbffeabfebbffeb) 12

def no1286 : LOp :=
  .far 0 (bs 49 0xf80fe00fff80) [5] (bs 88 0xfebaaaabfebaaabfebbfeb)

def no1287 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebaafeabfffafeababbfeb) 12

def no1288 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfebabffeabbfafeababbfeb) 10

def no1289 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfabfaaaaaabaaabbfafeababbfeb) 12

def no1290 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfabfaaaaaabfeaabbfafeababbfeb) 12

def no1291 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfabfaaaafeabfeaabbfafeababbfeb) 12

def no1292 : LOp :=
  .run [.go [] 0, .ink 1 iy101] 12 (bs 46 0x2feafeafeaab) 12

def nl103 : List LOp :=
  [no1259, no1260, no1261, no1262, no1263, no1264, no1265, no1266, no1267, no1268, no1269, no1270, no1271, no1272, no1273, no1274, no1275, no1276, no1277, no1278, no1279,
    no1280, no1281, no1282, no1283, no1284, no1285, no1286, no1287, no1288, no1289, no1290, no1291, no1292, no90, no91, no92, no93, no94, no95, no96, no97]

def nk61 : Kind :=
  .fast nl103 nl2 (bs 16 0xbfeb) 3 0 1

def nc180 : Cell :=
  ⟨[], 0, ns573, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns574 np207 [2, 3] ns575 ns576 2 ns577 nk61⟩

def ns578 : List Bool :=
  bs 404 0xaaffaaffaefeffaefeaeffaebbfbfeabfebaefeffbfbfefeffbfbfefeaeffaebbfabbfebaefeffbfbfaffaebfafefefebabab

def ns579 : List Bool :=
  bs 366 0x2abfeabfebbfbfebbfabbfebaefeffaaffaebbfbfefeffbfbfefeffbfabbfebaefffaeaaffabafffaffbfabfeaab

def np208 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0], gs 16, [.lev 14 my23], gs 7, [.ink 1 iy15], gs 3, [.ink 1 iy18], gs 10, [.ink 2 iy11], gs 42, [.lev 22 my80], gs 8, [.lev 5 my67],
    gs 4, [.ink 1 iy10], gs 5, [.go [1, 1] 0, .lev 4 my3], gs 3, [.ink 1 iy1, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iy15], gs 8, [.lev 5 my3], gs 4, [.lev 3 my3], gs
    4, [.lev 3 my3], gs 6, [.ink 1 iy16, .go [] 0, .go [] 0, .ink 1 iy1, .go [] 0, .go [0] 2, .go [] 0, .go [] 0, .ink 1 iy7, .go [] 0, .go [1] 2, .go [] 0, .go [1] 2,
    .go [] 0]])

def nc181 : Cell :=
  ⟨[], 0, ns578, (List.flatten [[.go [1, 1, 1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns579 np208 [1] (bs 60 0xfffaabfffbfbfeb) (bs 54 0x1f7c07ff7f07c0) 4 ns202
    nk27⟩

def ns580 : List Bool :=
  bs 402 0x2abfeabfebbfbfebbfabbfebaefeffaaffaebbfbfefeffbfbfefeffbfabbfebaefeaeffaebbfbfefefebfebafebfabafeffab

def ns581 : List Bool :=
  bs 366 0x2abfeabfebbfbfebbfabbfebaefeffaaffaebbfbfefeffbfbfefeffbfabbfebaefffaeaaffabfefeaeffaafeffab

def np209 : List Op :=
  (List.flatten [gs 8, [.ink 2 iy28], gs 8, [.lev 5 my3], gs 10, [.lev 6 my3], gs 4, [.lev 3 my3], gs 7, [.go [1, 1] 0], gs 20, [.lev 15 my30], gs 3, [.ink 1 iy18], gs 7,
    [.ink 1 iy16, .go [] 0, .go [] 0, .lev 2 my3], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy16], gs 6, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy15], gs 6, [.lev 4 my3], gs
    5, [.ink 1 iy0], gs 3, [.go [1, 1, 1] 0, .ink 2 iy7], gs 7, [.ink 1 iy15], gs 3, [.ink 1 iy1], gs 5, [.ink 1 iy0], gs 4, [.ink 2 iy18], gs 4, [.go [0] 2], gs 4])

def nc182 : Cell :=
  ⟨[], 0, ns580, [.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns581 np209 [2, 3] ns575 ns576 2 ns577 nk61⟩

def ns582 : List Bool :=
  bs 402 0x2abfeabfebbfbfebbfabbfebaefeffaaffaebbfbfefeffbfbfefeffbfabbfebaefeaeffaebbfbfefefebfebaafffeafebabab

def ns583 : List Bool :=
  bs 382 0x2abfeabfebbfbfebbfabbfebaefeffaaffaebbfbfefeffbfbfefeffbfabbfebaefeaeffaebbfbfefefebfebafebfbfab

def np210 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7, .go [] 0, .go [1] 0], gs 8, [.lev 6 my2], gs 25, [.go [1, 1] 0], gs 20, [.lev 24 my79], gs 3, [.ink 1 iy18], gs 7, [.ink 1
    iy16, .go [] 0, .go [] 0, .lev 2 my3], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy16], gs 6, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy15], gs 6, [.lev 4 my3], gs 5, [.ink
    1 iy0], gs 3, [.go [1, 1, 1] 0, .ink 2 iy7], gs 7, [.ink 1 iy15], gs 3, [.ink 1 iy1], gs 5, [.ink 1 iy0], gs 4, [.ink 2 iy18], gs 4, [.go [0] 2], gs 4])

def nc183 : Cell :=
  ⟨[1], 0, ns582, (gs 5), .turn (bs 40 0xaaffbfabab) ns583 np210 [2, 3] ns575 ns576 2 ns577 nk61⟩

def ns584 : List Bool :=
  bs 346 0x2abfeabfebbfbfebbfabbfebaefeffaaffaebbfbfefeffbfbfefeffbfabbfebaefeaeffaebbfbfefefebfeb

def np211 : List Op :=
  (List.flatten [gs 8, [.lev 5 my3], gs 5, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 iy15], gs 5, [.ink 2 iy7], gs 6, [.lev 4 my3], gs 4, [.ink 1 iy1], gs 20,
    [.lev 11 my1], gs 3, [.ink 1 iy7, .go [] 0, .go [1, 2] 2], gs 4, [.ink 1 iy76, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1 iy94, .go [] 0, .go [] 0, .go [] 2], gs
    6, [.go [] 1, .ink 1 iy27], gs 4, [.ink 2 iy18, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def na46 : SlowC :=
  ⟨ns530, np211, [1], ns527, ns528, 2, ns529, nl96⟩

def ns585 : List Bool :=
  bs 164 0xbfbfefeffaebaaffaaffaebbfbfebaffaaffffeab

def ny63 : Key :=
  ⟨nm0, false, ns585, 139⟩

def np212 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0, .lev 2 my3], gs 3, [.go [1, 1, 1, 2] 2], gs 3, [.ink 2 iy0], gs 6, [.ink 2 iy0, .go [] 0, .go [1] 3, .go [] 0, .go [] 1], gs 8])

def na47 : SlowC :=
  ⟨ns544, np212, [1], ns459, ns460, 0, ns461, nl84⟩

def ns586 : List Bool :=
  bs 74 0x2fefebfebbfbfebfeab

def ny64 : Key :=
  ⟨nm0, false, ns586, 120⟩

def np213 : List Op :=
  (List.flatten [gs 7, [.go [1, 1, 1] 0], gs 7, [.go [1] 0], gs 23, [.go [1, 1, 0] 2, .lev 21 my68, .go [] 0, .go [] 0, .ink 1 iy1], gs 12, [.lev 7 my21, .go [] 0, .go []
    1, .go [] 0, .go [] 0]])

def na48 : SlowC :=
  ⟨ns545, np213, [1, 3], (bs 54 0x3fabfbffebbfeb), (bs 56 0x7df1fdfdf1fc1f), 1, ns473, nl86⟩

def np214 : List Op :=
  (List.flatten [gs 7, [.go [1, 1, 1] 0], gs 7, [.go [1] 0], gs 23, [.go [1, 1, 0] 2]])

def nm19 : Mark :=
  ⟨bs 82 0x2feffaaffaaffbfbfeaaa, bs 86 0x2feffaaffaaffbfbfeaabf, bs 84 0xbfbfeabfeabfefeffbfaa, bs 88 0xbfbfeabfeabfefeffbfabf⟩

def ns587 : List Bool :=
  bs 76 0xfeababfebabaafeabab

def ny65 : Key :=
  ⟨nm19, false, ns587, 120⟩

def np215 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy6, .go [] 0, .go [] 0, .ink 1 iy1], gs 25, [.go [1, 1, 1] 0], gs 12, [.lev 20 my71], gs 3, [.go [1, 1] 0, .go [0] 2], gs 11, [.ink 2
    iy88], gs 6, [.ink 2 iy27, .go [] 0, .go [1] 2, .lev 2 my3], gs 3])

def na49 : SlowC :=
  ⟨ns546, np215, [1], ns476, (bs 56 0x7df01ffc07dfff), 0, (bs 56 0xaafebfefeffaeb), nl87⟩

def np216 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy6, .go [] 0, .go [] 0, .ink 1 iy1], gs 25, [.go [1, 1, 1] 0], gs 12])

def nm20 : Mark :=
  ⟨bs 90 0x2abfefeaeffaaffbfbfeaaa, bs 94 0x2abfefeaeffaaffbfbfeaabf, bs 92 0xaaffbfabbfeabfefeffbfaa, bs 96 0xaaffbfabbfeabfefeffbfabf⟩

def ns588 : List Bool :=
  bs 116 0xaaffaaffaefffaebffebafeaefeab

def ny66 : Key :=
  ⟨nm20, false, ns588, 120⟩

def ns589 : List Bool :=
  bs 118 0x2abfebaaffbfbfebbfbfebfafeffab

def ns590 : List Bool :=
  bs 90 0x2abfebafebffebababfeaab

def np217 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 0] 2], gs 3, [.go [] 1], gs 4, [.lev 10 my28, .go [] 0, .go [] 0, .go [1] 3, .ink 1 iy1], gs 5, [.ink 2 iy1], gs 3, [.go [] 1, .ink 2
    iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc184 : Cell :=
  ⟨[], 0, ns589, [.go [1, 1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns590 np217 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns591 : List Bool :=
  bs 118 0x2abfebafebffebababafefefebabab

def ns592 : List Bool :=
  bs 96 0xaaffaebffeaaabfaafefeaab

def np218 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .lev 2 my3], gs 4, [.lev 3 my2], gs 7, [.go [1] 0, .lev 5 my3], gs 9, [.go [1] 2, .lev 6 my2, .go [] 0]])

def nc185 : Cell :=
  ⟨[1], 0, ns591, (gs 9), .turn (bs 58 0x2feffaaffbfabab) ns592 np218 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns593 : List Bool :=
  bs 116 0xaaffaebfafffaeaeaebfabafeffab

def ns594 : List Bool :=
  bs 96 0xaaffaebffeaaafebfbfeffab

def np219 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 0] 2, .go [] 0, .go [] 0, .ink 2 iy5], gs 7])

def ns595 : List Bool :=
  bs 96 0xfefebbfffaafffaaffbfbfeb

def ns596 : List Bool :=
  bs 104 0x7df01ffc7ffc07ffdfc7f7ffc0

def ns597 : List Bool :=
  bs 120 0xfebbfeaabbfeaebfbfeabfefeffaeb

def no1293 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebbfeaabbfeaffbfbfeabfefeffaeb) 12

def no1294 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebbfeafebaaaaffbfbfeabfefeffaeb) 12

def no1295 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebbfeafebabfaaffbfbfeabfefeffaeb) 12

def no1296 : LOp :=
  .run [.go [] 0, .ink 2 iy26] 12 (bs 56 0xfebbfeafffaaab) 12

def nl104 : List LOp :=
  [no1293, no1294, no1295, no1296, no1269, no1270, no1271, no1272, no1273, no1274, no1275, no1276, no1277, no1278, no1279, no1280, no1281, no1282, no1283, no1284, no1285,
    no1286, no1287, no1288, no1289, no1290, no1291, no1292, no90, no91, no92, no93, no94, no95, no96, no97]

def nk62 : Kind :=
  .fast nl104 nl2 (bs 16 0xbfeb) 2 0 1

def nc186 : Cell :=
  ⟨[1], 0, ns593, (gs 3), .turn (bs 32 0xaaffbfab) ns594 np219 [2, 3] ns595 ns596 2 ns597 nk62⟩

def ns598 : List Bool :=
  bs 120 0xaaffaeabfefeffaefefffeafebabab

def ns599 : List Bool :=
  bs 96 0xaaffaebfafffaeaeaebfbfab

def np220 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 0] 2, .go [] 1, .go [] 0, .ink 1 iy86, .go [] 0, .go [] 0, .go [1] 3, .ink 1 iy1], gs 5, [.ink 2 iy1], gs 3, [.go [] 1, .ink 2 iy18],
    gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc187 : Cell :=
  ⟨[1], 0, ns598, (List.flatten [[.go [1] 0], gs 4]), .turn (bs 40 0xaaffbfabab) ns599 np220 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns600 : List Bool :=
  bs 62 0x2abfebaaffbfbfeb

def nl105 : List LOp :=
  [no1190, no1191, no1192, no1193, no1194, no1195, no1196, no1197, no1198, no1199, no1200, no1201, no1202, no1203, no1204, no1205, no1206, no1207, no1208, no1209, no1210,
    no1211, no1212, no1213, no1214, no1215, no1216, no1217, no1218, no1219, no1220, no1221, no1222, no1223, no1224, no1225, no1226, no1227, no1228]

def no1297 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaaffaeabfaeaaaaebaeb) 12

def nl106 : List LOp :=
  [no1190, no1191, no1192, no1193, no1194, no1297]

def ny67 : Key :=
  ⟨nm0, true, (bs 52 0xbfaabfebaafeb), 133⟩

def ns601 : List Bool :=
  bs 64 0xbfabbfebfafeffab

def ns602 : List Bool :=
  bs 70 0x2ffffffbfabfaebaeb

def ns603 : List Bool :=
  bs 86 0x1f7df7df7ffff01fc7ffc0

def ns604 : List Bool :=
  bs 126 0x3faeaaaaeaeffaaffbfeaaaaebaebaeb

def no1298 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faeaaaaeaeffaaffbfeaabfaebaebaeb) 12

def no1299 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faeaaaaeaeffaaffbfefeaabaebaebaeb) 12

def no1300 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faeaaaaeaeffaaffbfefeafebaebaebaeb) 12

def no1301 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faeaaaaeaeffafebfbfeaaaaebaebaebaeb) 12

def no1302 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faeaaaaeaeffafebfbfeaabfaebaebaebaeb) 12

def no1303 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeaaaaeaeffafebfbfefeaabaebaebaebaeb) 12

def no1304 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faeaaaaeaeffafebfbfefeafebaebaebaebaeb) 12

def no1305 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faeaaaaeaeffafffbfbfeaaaaebaebaebaebaeb) 12

def no1306 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3faeaaaaeaeffafffbfbfeaabfaebaebaebaebaeb) 12

def no1307 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x3faeaaaaeaeffafffbfbfefeaabaebaebaebaebaeb) 12

def no1308 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x3faeaaaaeaeffafffbfbfefeafebaebaebaebaebaeb) 12

def no1309 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x3faebfaaaffaeafeffbfbfeaaaaebaebaebaebaebaeb) 12

def no1310 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x3faebfaaaffaeafeffbfbfeaabfaebaebaebaebaebaeb) 12

def no1311 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x3faebfaaaffaeafeffbfbfefeaabaebaebaebaebaebaeb) 12

def no1312 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x3faebfaaaffaeafeffbfbfefeafebaebaebaebaebaebaeb) 12

def no1313 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x3faebfaaaffaefefeffbfbfeaaaaebaebaebaebaebaebaeb) 12

def no1314 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x3faebfaaaffaefefeffbfbfeaabfaebaebaebaebaebaebaeb) 12

def no1315 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x3faebfaaaffaefefeffbfbfefeaabaebaebaebaebaebaebaeb) 12

def no1316 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x3faebfaaaffaefefeffbfbfefeafebaebaebaebaebaebaebaeb) 12

def no1317 : LOp :=
  .run [.go [] 0, .lev 16 my8] 12 (bs 60 0xfebfefefeababab) 12

def no1318 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebfefefeababfeb) 12

def no1319 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebfefefebfaabfeb) 12

def no1320 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebfefefebffeabfeb) 12

def no1321 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfabfaabfefefffbfeabfeb) 10

def no1322 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfabfabfafeaeabfbfeabfeb) 12

def no1323 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfabfabfafeaebfbfbfeabfeb) 12

def no1324 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 64 0xbfabfabfaffffeab) 12

def no1325 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbfabfabfaffffefeb) 12

def no1326 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbfabfabffeaaafeaeb) 12

def no1327 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfabfabffeaaafffaeb) 12

def no1328 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfabfabffebfafeffaeb) 12

def no1329 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfabfabffebffefeffaeb) 12

def no1330 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfbffeaababfbfefeffaeb) 12

def no1331 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfbffeaabbfbfbfefeffaeb) 12

def no1332 : LOp :=
  .run [.go [] 0, .ink 2 iy15] 12 (bs 80 0xfebaaaabababbfeaabab) 8

def no1333 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebaaaabababbfeaabfeb) 12

def no1334 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebaaaabababbfefeabfeb) 12

def no1335 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 70 0x3faeaaaaeaffaebfab) 12

def no1336 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeaaaaeaffaebffeb) 12

def no1337 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaaafeaafffffbfeb) 12

def no1338 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeaaafeafeaaabfbfeb) 12

def no1339 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeaaafeafeaabfbfbfeb) 12

def no1340 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 66 0x3faeaaafeafefeaab) 12

def no1341 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeaaafeafefeafeb) 12

def no1342 : LOp :=
  .run [.go [] 0, .lev 2 my3] 12 (bs 48 0xfebaabfaaaab) 12

def no1343 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfebaabfaaafeb) 12

def no1344 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebaabfbfaaaeb) 12

def no1345 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebaabfbfabfaeb) 12

def no1346 : LOp :=
  .run [.go [] 0, .lev 3 my3] 12 (bs 32 0xfebfeaab) 12

def nl107 : List LOp :=
  [no1298, no1299, no1300, no1301, no1302, no1303, no1304, no1305, no1306, no1307, no1308, no1309, no1310, no1311, no1312, no1313, no1314, no1315, no1316, no1317, no1318,
    no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333, no1334, no1335, no1336, no1337, no1338,
    no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470,
    no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk63 : Kind :=
  .fast nl107 nl10 (bs 60 0xbfaabfebaaabfeb) 4 6 2

def nc188 : Cell :=
  ⟨[], 0, ns601, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 40 0xbffebfeaab) (gs 9) [2, 3, 3] ns602 ns603 5 ns604 nk63⟩

def ns605 : List Bool :=
  bs 68 0xbffebafefefebabab

def ns606 : List Bool :=
  bs 74 0x3faaabfbffebaafeaab

def np221 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 5, [.go [1] 2, .ink 2 iy0, .go [] 0, .go [] 0]])

def ns607 : List Bool :=
  bs 64 0xfebfeffffebfaaff

def ns608 : List Bool :=
  bs 74 0x3faefeaebbfaaeabfeb

def no1347 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 56 0xfebbfabaefefeb) 12

def no1348 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebbffebaefeaeb) 12

def no1349 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebbffebaefffaeb) 12

def no1350 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebaafeabfebfeabfeffaeb) 9

def no1351 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebaafeabfebfebfafeffaeb) 12

def no1352 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebaafeabfebfebffefeffaeb) 12

def no1353 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfebaaaebfabfabfbfefeffaeb) 10

def no1354 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfaabfebaaaebfabfbfbfbfefeffaeb) 12

def no1355 : LOp :=
  .run [.go [] 0, .ink 2 iy15] 12 (bs 80 0xbfaabfebaaaebfbfbfab) 12

def no1356 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaaebfbfbffeb) 12

def no1357 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfabfaaaaaabaaababbfeb) 12

def no1358 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfabfaaaaaabfeaababbfeb) 12

def no1359 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfabfaaaafeabfeaababbfeb) 12

def no1360 : LOp :=
  .run [.go [] 0, .ink 1 iy46] 12 (bs 46 0x2feafeafeaab) 12

def nl108 : List LOp :=
  [no1347, no1348, no1349, no1350, no1351, no1352, no1353, no1354, no1355, no1356, no1357, no1358, no1359, no1360, no90, no91, no92, no93, no94, no95, no96, no97]

def nk64 : Kind :=
  .fast nl108 nl2 (bs 16 0xbfeb) 1 0 1

def nc189 : Cell :=
  ⟨[], 0, ns605, (List.flatten [[.go [2, 3] 3], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns606 np221 [1] ns607 (bs 58 0x1f1fff07c01fc1f) 2 ns608 nk64⟩

def ns609 : List Bool :=
  bs 66 0x2fffaebfabafeffab

def ns610 : List Bool :=
  bs 74 0x3faafeaabaaabfeffab

def np222 : List Op :=
  (List.flatten [gs 5, [.ink 2 iy5], gs 5, [.go [1] 2, .lev 4 my43, .go [] 0]])

def nc190 : Cell :=
  ⟨[], 0, ns609, [.go [] 0, .go [] 0, .go [2, 3] 3], .turn (bs 32 0xaaffbfab) ns610 np222 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns611 : List Bool :=
  bs 66 0x2feaefffeafebabab

def ns612 : List Bool :=
  bs 68 0x7c7f07ff01fc7ffc0

def ns613 : List Bool :=
  bs 108 0xfebaaaababbfeabfeffbfabbfeb

def no1361 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaababbfebfafeffbfabbfeb) 12

def no1362 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaababbfebffefeffbfabbfeb) 12

def no1363 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebafeaabfebabfbfefeffbfabbfeb) 12

def no1364 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebafeaabfebbfbfbfefeffbfabbfeb) 12

def no1365 : LOp :=
  .run [.go [] 0, .ink 1 iy102] 12 (bs 60 0xfebfefefeababab) 12

def nl109 : List LOp :=
  [no1361, no1362, no1363, no1364, no1365, no1318, no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333,
    no1334, no1335, no1336, no1337, no1338, no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465,
    no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488,
    no489]

def nk65 : Kind :=
  .fast nl109 nl10 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def nc191 : Cell :=
  ⟨[1], 0, ns611, (gs 5), .turn (bs 40 0xaaffbfabab) (bs 46 0x2fffaebfbfab) (gs 3) [2, 3, 3] (bs 52 0xbfffffefeaeff) ns612 5 ns613 nk65⟩

def np223 : List Op :=
  (List.flatten [gs 5, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 iy15], gs 5, [.ink 2 iy7], gs 6, [.lev 4 my3], gs 4, [.ink 1 iy1], gs 20, [.lev 11 my1], gs 3,
    [.ink 1 iy7, .go [] 0, .go [1, 2] 2], gs 4, [.ink 1 iy76, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1 iy94, .go [] 0, .go [] 0, .go [] 2], gs 6, [.go [] 1, .ink 1
    iy27], gs 4, [.ink 2 iy18, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def na50 : SlowC :=
  ⟨ns585, np223, [1], ns527, ns528, 2, ns529, nl96⟩

def np224 : List Op :=
  (List.flatten [gs 5, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 iy15], gs 5, [.ink 2 iy7], gs 6])

def ns614 : List Bool :=
  bs 112 0xbfbfefeffaebaaffafeafebfabab

def ny68 : Key :=
  ⟨nm0, false, ns614, 133⟩

def ns615 : List Bool :=
  bs 124 0xbfabbfebaefeffbfbfebaebfafeffab

def ns616 : List Bool :=
  bs 92 0xbffebaabfeaebfababfaaab

def np225 : List Op :=
  (gs 25)

def ns617 : List Bool :=
  bs 186 0x2ffffffaafeabbfefeaeffaafeabfaebaebaebaebaebaeb

def ns618 : List Bool :=
  bs 202 0x1f7df7df7df7df7df7df7ffdfff1fc1ffc7f07dfff01fc7ffc0

def ns619 : List Bool :=
  bs 242 0x3faeaaaaeaeffaaffbfeabfaaeffbfabbfeaabaaaebaebaebaebaebaebaeb

def no1366 : LOp :=
  .run [.go [] 0] 12 (bs 246 0x3faeaaaaeaeffaaffbfeabfaaeffbfabbfeaababfaebaebaebaebaebaebaeb) 12

def no1367 : LOp :=
  .run [.go [] 0] 12 (bs 250 0x3faeaaaaeaeffaaffbfeabfaaeffbfabbfeabfaaabaebaebaebaebaebaebaeb) 12

def no1368 : LOp :=
  .run [.go [] 0] 12 (bs 254 0x3faeaaaaeaeffaaffbfeabfaaeffbfabbfeabfaafebaebaebaebaebaebaebaeb) 12

def no1369 : LOp :=
  .run [.go [] 0] 12 (bs 258 0x3faeaaaaeaeffafebfbfeabfaaeffbfabbfeaabaaaebaebaebaebaebaebaebaeb) 12

def no1370 : LOp :=
  .run [.go [] 0] 12 (bs 262 0x3faeaaaaeaeffafebfbfeabfaaeffbfabbfeaababfaebaebaebaebaebaebaebaeb) 12

def no1371 : LOp :=
  .run [.go [] 0] 12 (bs 266 0x3faeaaaaeaeffafebfbfeabfaaeffbfabbfeabfaaabaebaebaebaebaebaebaebaeb) 12

def no1372 : LOp :=
  .run [.go [] 0] 12 (bs 270 0x3faeaaaaeaeffafebfbfeabfaaeffbfabbfeabfaafebaebaebaebaebaebaebaebaeb) 12

def no1373 : LOp :=
  .run [.go [] 0] 12 (bs 274 0x3faeaaaaeaeffafffbfbfeabfaaeffbfabbfeaabaaaebaebaebaebaebaebaebaebaeb) 12

def no1374 : LOp :=
  .run [.go [] 0] 12 (bs 278 0x3faeaaaaeaeffafffbfbfeabfaaeffbfabbfeaababfaebaebaebaebaebaebaebaebaeb) 12

def no1375 : LOp :=
  .run [.go [] 0] 12 (bs 282 0x3faeaaaaeaeffafffbfbfeabfaaeffbfabbfeabfaaabaebaebaebaebaebaebaebaebaeb) 12

def no1376 : LOp :=
  .run [.go [] 0] 12 (bs 286 0x3faeaaaaeaeffafffbfbfeabfaaeffbfabbfeabfaafebaebaebaebaebaebaebaebaebaeb) 12

def no1377 : LOp :=
  .run [.go [] 0] 12 (bs 290 0x3faebfaaaffaeafeffbfbfeabfaaeffbfabbfeaabaaaebaebaebaebaebaebaebaebaebaeb) 12

def no1378 : LOp :=
  .run [.go [] 0] 12 (bs 294 0x3faebfaaaffaeafeffbfbfeabfaaeffbfabbfeaababfaebaebaebaebaebaebaebaebaebaeb) 12

def no1379 : LOp :=
  .run [.go [] 0] 12 (bs 298 0x3faebfaaaffaeafeffbfbfeabfaaeffbfabbfeabfaaabaebaebaebaebaebaebaebaebaebaeb) 12

def no1380 : LOp :=
  .run [.go [] 0] 12 (bs 302 0x3faebfaaaffaeafeffbfbfeabfaaeffbfabbfeabfaafebaebaebaebaebaebaebaebaebaebaeb) 12

def no1381 : LOp :=
  .run [.go [] 0] 12 (bs 306 0x3faebfaaaffaefefeffbfbfeabfaaeffbfabbfeaabaaaebaebaebaebaebaebaebaebaebaebaeb) 12

def no1382 : LOp :=
  .run [.go [] 0] 12 (bs 310 0x3faebfaaaffaefefeffbfbfeabfaaeffbfabbfeaababfaebaebaebaebaebaebaebaebaebaebaeb) 12

def no1383 : LOp :=
  .run [.go [] 0] 12 (bs 314 0x3faebfaaaffaefefeffbfbfeabfaaeffbfabbfeabfaaabaebaebaebaebaebaebaebaebaebaebaeb) 12

def no1384 : LOp :=
  .run [.go [] 0] 12 (bs 318 0x3faebfaaaffaefefeffbfbfeabfaaeffbfabbfeabfaafebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no1385 : LOp :=
  .run [.go [] 0, .lev 24 my81] 12 (bs 60 0xfebfefefeababab) 12

def nl110 : List LOp :=
  [no1366, no1367, no1368, no1369, no1370, no1371, no1372, no1373, no1374, no1375, no1376, no1377, no1378, no1379, no1380, no1381, no1382, no1383, no1384, no1385, no1318,
    no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333, no1334, no1335, no1336, no1337, no1338,
    no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470,
    no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk66 : Kind :=
  .fast nl110 nl10 (bs 60 0xbfaabfebaaabfeb) 4 6 2

def nc192 : Cell :=
  ⟨[], 0, ns615, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns616 np225 [2, 3, 3] ns617 ns618 5 ns619 nk66⟩

def ns620 : List Bool :=
  bs 120 0xbffebaabfeaebfabaabfefefebabab

def ns621 : List Bool :=
  bs 104 0xbffebaabfeaffabfaaabffebab

def np226 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy10], gs 6, [.ink 2 iy7], gs 4, [.go [2, 3] 2], gs 7, [.ink 2 iy27], gs 16, [.lev 9 my3], gs 5])

def ns622 : List Bool :=
  bs 92 0xfffffffebffefeffbfbfaff

def ns623 : List Bool :=
  bs 86 0x1f01f07ff01ffc007c0000

def ns624 : List Bool :=
  bs 107 0x3e03e0ffe03ff800f8fef8fff80

def ns625 : List Bool :=
  bs 146 0x3faeaaaaeaeffaaffaeafeffbfbfefefebfeb

def no1386 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeaaaaeaeffaaffaefefeffbfbfefefebfeb) 12

def no1387 : LOp :=
  .run [.go [] 0, .ink 1 iy83] 12 (bs 100 0xbfaabfffaaeaabfebaaababab) 10

def no1388 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfffaaeaabfebaaababfeb) 12

def no1389 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfffaaeaabfebaabfaabfeb) 12

def no1390 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfffaaeaabfebaabffeabfeb) 12

def no1391 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfaabfffaaeaabfebfebfbfeabfeb) 12

def no1392 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfffaaeaabfebfffbfbfeabfeb) 12

def no1393 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 84 0xbfaabfffaaefffaaaabab) 12

def no1394 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfffaaefffaaaabfeb) 12

def no1395 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfaabfffaaefffaafeabfeb) 12

def no1396 : LOp :=
  .far 0 (bs 85 0xf8fffbffe03f83efe0f80) [4] (bs 116 0xbfaabfebaaabbfbfaeffaaaeabfeb)

def no1397 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 98 0x2feaaffaeaaaefefebbfeafeb) 12

def no1398 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2feaaffaeabfaefeaebaaaaaeb) 12

def no1399 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2feaaffaeabfaefeaebaaabfaeb) 12

def no1400 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2feaaffaeabfaefeaebafeaabaeb) 12

def no1401 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2feaaffaeabfaefeaebafeafebaeb) 12

def no1402 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2feaaffaeabfaefeaebfeaaaaebaeb) 12

def no1403 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feaaffaeabfaefeaebfeaabfaebaeb) 12

def no1404 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feaaffaeabfaefeaebfefeaabaebaeb) 12

def no1405 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feaaffaeabfaefeaebfefeafebaebaeb) 12

def no1406 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feaaffaeabfaeffffebfeaaaaebaebaeb) 12

def no1407 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x2feaaffaeabfaeffffebfeaabfaebaebaeb) 12

def no1408 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x2feaaffaeabfaeffffebfefeaabaebaebaeb) 12

def no1409 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x2feaaffaeabfaeffffebfefeafebaebaebaeb) 12

def no1410 : LOp :=
  .far 0 (bs 139 0x3efbefbefbeffffe03e0fe03ff80f8fff80) [2] (bs 154 0x3faeffafffaaffbfbfefebfeaaaaebaebaebaeb)

def no1411 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faeffafffaaffbfbfefebfeaabfaebaebaebaeb) 12

def no1412 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3faeffafffaaffbfbfefebfefeaabaebaebaebaeb) 12

def no1413 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x3faeffafffaaffbfbfefebfefeafebaebaebaebaeb) 12

def no1414 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x3faeffafffafebfabafefebfeaaaaebaebaebaebaeb) 12

def no1415 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x3faeffafffafebfabafefebfeaabfaebaebaebaebaeb) 12

def no1416 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x3faeffafffafebfabafefebfefeaabaebaebaebaebaeb) 12

def no1417 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x3faeffafffafebfabafefebfefeafebaebaebaebaebaeb) 12

def no1418 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x3faeffafffafebfabfefefebfeaaaaebaebaebaebaebaeb) 12

def no1419 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x3faeffafffafebfabfefefebfeaabfaebaebaebaebaebaeb) 12

def no1420 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x3faeffafffafebfabfefefebfefeaabaebaebaebaebaebaeb) 12

def no1421 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x3faeffafffafebfabfefefebfefeafebaebaebaebaebaebaeb) 12

def no1422 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x3faeffafffafffaaabfefefebfeaaaaebaebaebaebaebaebaeb) 12

def no1423 : LOp :=
  .run [.go [] 0] 12 (bs 206 0x3faeffafffafffaaabfefefebfeaabfaebaebaebaebaebaebaeb) 12

def no1424 : LOp :=
  .run [.go [] 0] 12 (bs 210 0x3faeffafffafffaaabfefefebfefeaabaebaebaebaebaebaebaeb) 12

def no1425 : LOp :=
  .run [.go [] 0] 12 (bs 214 0x3faeffafffafffaaabfefefebfefeafebaebaebaebaebaebaebaeb) 12

def no1426 : LOp :=
  .run [.go [] 0] 12 (bs 218 0x3faeffafffafffafeabfefefebfeaaaaebaebaebaebaebaebaebaeb) 12

def no1427 : LOp :=
  .run [.go [] 0] 12 (bs 222 0x3faeffafffafffafeabfefefebfeaabfaebaebaebaebaebaebaebaeb) 12

def no1428 : LOp :=
  .run [.go [] 0] 12 (bs 226 0x3faeffafffafffafeabfefefebfefeaabaebaebaebaebaebaebaebaeb) 12

def no1429 : LOp :=
  .run [.go [] 0] 12 (bs 230 0x3faeffafffafffafeabfefefebfefeafebaebaebaebaebaebaebaebaeb) 12

def no1430 : LOp :=
  .run [.go [] 0, .lev 18 my82] 12 (bs 92 0xfebaaaabfffaabfaaabaaab) 9

def no1431 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebaaaabfffaabfaaabaafeb) 12

def no1432 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebaaaabfffaabfaafebaaaeb) 12

def no1433 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaaabfffaabfaafebabfaeb) 12

def no1434 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaaabfffaabfaafffaaabaeb) 12

def no1435 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaabfffaabfaafffaafebaeb) 12

def no1436 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaabffffeaabafeffaaaebaeb) 12

def no1437 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaabffffeaabafeffabfaebaeb) 12

def no1438 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaaabffffeafffaaeaaaabaebaeb) 12

def no1439 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaaabffffeafffaaeaaafebaebaeb) 12

def no1440 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaaaabffffeafffaaebfaaaebaebaeb) 12

def no1441 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaaaabffffeafffaaebfabfaebaebaeb) 12

def no1442 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaaaabffffeafffaaffaaaabaebaebaeb) 12

def no1443 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaaaabffffeafffaaffaaafebaebaebaeb) 12

def no1444 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaaaabffffeafffaaffbfaaaebaebaebaeb) 12

def no1445 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaaaabffffeafffaaffbfabfaebaebaebaeb) 12

def no1446 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaaabfaaaaaafeffaaffaaaabaebaebaebaeb) 12

def no1447 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaaabfaaaaaafeffaaffaaafebaebaebaebaeb) 12

def no1448 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebaaabfaaaaaafeffaaffbfaaaebaebaebaebaeb) 12

def no1449 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaaabfaaaaaafeffaaffbfabfaebaebaebaebaeb) 12

def no1450 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaabfaaaaafefeffaaffaaaabaebaebaebaebaeb) 12

def no1451 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaaabfaaaaafefeffaaffaaafebaebaebaebaebaeb) 12

def no1452 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaaabfaaaaafefeffaaffbfaaaebaebaebaebaebaeb) 12

def no1453 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebaaabfaaaaafefeffaaffbfabfaebaebaebaebaebaeb) 12

def no1454 : LOp :=
  .run [.go [] 0, .lev 13 my44] 12 (bs 62 0x3faeaaafeaafeaab) 12

def no1455 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeaaafeaafeafeb) 12

def no1456 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeaaafeafeaaaaeb) 12

def no1457 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeaaafeafeaabfaeb) 12

def no1458 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaaafeafefeaabaeb) 12

def no1459 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeaaafeafefeafebaeb) 12

def no1460 : LOp :=
  .run [.go [] 0, .lev 4 my3] 12 (bs 48 0xfebaabfaaaab) 12

def nl111 : List LOp :=
  [no1386, no1387, no1388, no1389, no1390, no1391, no1392, no1393, no1394, no1395, no1396, no1397, no1398, no1399, no1400, no1401, no1402, no1403, no1404, no1405, no1406,
    no1407, no1408, no1409, no1410, no1411, no1412, no1413, no1414, no1415, no1416, no1417, no1418, no1419, no1420, no1421, no1422, no1423, no1424, no1425, no1426,
    no1427, no1428, no1429, no1430, no1431, no1432, no1433, no1434, no1435, no1436, no1437, no1438, no1439, no1440, no1441, no1442, no1443, no1444, no1445, no1446,
    no1447, no1448, no1449, no1450, no1451, no1452, no1453, no1454, no1455, no1456, no1457, no1458, no1459, no1460, no1343, no1344, no1345, no1346, no457, no458, no459,
    no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482,
    no483, no484, no485, no486, no487, no488, no489]

def nk67 : Kind :=
  .fast nl111 nl10 (bs 60 0xbfaabfebaaabfeb) 5 6 2

def nc193 : Cell :=
  ⟨[1, 1], 0, ns620, (gs 6), .turn2 (bs 40 0xaaffbfabab) ns621 ⟨np226, [1], ns622, ns623, 4, ns624, [5], ns625⟩ nk67⟩

def ns626 : List Bool :=
  bs 118 0x2fffaeaaffabafeaeaaffabafeffab

def ns627 : List Bool :=
  bs 70 0x2fffaeaaffbfafeaab

def np227 : List Op :=
  (gs 13)

def ns628 : List Bool :=
  bs 116 0xbfffffeabfaaeffbfabfaebaebaeb

def ns629 : List Bool :=
  bs 132 0x7df7df7df7dffffc7f07dfff01fc7ffc0

def ns630 : List Bool :=
  bs 172 0xfebaaaababbfeabfeffaafeabbfeaaaaebaebaebaeb

def no1461 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaaaababbfeabfeffaafeabbfeaabfaebaebaebaeb) 12

def no1462 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaaaababbfeabfeffaafeabbfefeaabaebaebaebaeb) 12

def no1463 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebaaaababbfeabfeffaafeabbfefeafebaebaebaebaeb) 12

def no1464 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebaaaababbfebfafeffaafeabbfeaaaaebaebaebaebaeb) 12

def no1465 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebaaaababbfebfafeffaafeabbfeaabfaebaebaebaebaeb) 12

def no1466 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebaaaababbfebfafeffaafeabbfefeaabaebaebaebaebaeb) 12

def no1467 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebaaaababbfebfafeffaafeabbfefeafebaebaebaebaebaeb) 12

def no1468 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xfebaaaababbfebffefeffaafeabbfeaaaaebaebaebaebaebaeb) 12

def no1469 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xfebaaaababbfebffefeffaafeabbfeaabfaebaebaebaebaebaeb) 12

def no1470 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xfebaaaababbfebffefeffaafeabbfefeaabaebaebaebaebaebaeb) 12

def no1471 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xfebaaaababbfebffefeffaafeabbfefeafebaebaebaebaebaebaeb) 12

def no1472 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xfebafeaabfebabfbfefeffaafeabbfeaaaaebaebaebaebaebaebaeb) 12

def no1473 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xfebafeaabfebabfbfefeffaafeabbfeaabfaebaebaebaebaebaebaeb) 12

def no1474 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xfebafeaabfebabfbfefeffaafeabbfefeaabaebaebaebaebaebaebaeb) 12

def no1475 : LOp :=
  .run [.go [] 0] 12 (bs 232 0xfebafeaabfebabfbfefeffaafeabbfefeafebaebaebaebaebaebaebaeb) 12

def no1476 : LOp :=
  .run [.go [] 0] 12 (bs 236 0xfebafeaabfebbfbfbfefeffaafeabbfeaaaaebaebaebaebaebaebaebaeb) 12

def no1477 : LOp :=
  .run [.go [] 0] 12 (bs 240 0xfebafeaabfebbfbfbfefeffaafeabbfeaabfaebaebaebaebaebaebaebaeb) 12

def no1478 : LOp :=
  .run [.go [] 0] 12 (bs 244 0xfebafeaabfebbfbfbfefeffaafeabbfefeaabaebaebaebaebaebaebaebaeb) 12

def no1479 : LOp :=
  .run [.go [] 0] 12 (bs 248 0xfebafeaabfebbfbfbfefeffaafeabbfefeafebaebaebaebaebaebaebaebaeb) 12

def no1480 : LOp :=
  .run [.go [] 0, .lev 18 my83] 12 (bs 60 0xfebfefefeababab) 12

def nl112 : List LOp :=
  [no1461, no1462, no1463, no1464, no1465, no1466, no1467, no1468, no1469, no1470, no1471, no1472, no1473, no1474, no1475, no1476, no1477, no1478, no1479, no1480, no1318,
    no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333, no1334, no1335, no1336, no1337, no1338,
    no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470,
    no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk68 : Kind :=
  .fast nl112 nl10 (bs 60 0xbfaabfebaaabfeb) 4 6 2

def nc194 : Cell :=
  ⟨[1, 1], 0, ns626, (gs 9), .turn ns137 ns627 np227 [2, 3, 3] ns628 ns629 5 ns630 nk68⟩

def ns631 : List Bool :=
  bs 126 0x2feaeffaebbfbfefeffaebfeafebabab

def ns632 : List Bool :=
  bs 98 0x2fffaeaaffabafeaeaaffbfab

def ns633 : List Bool :=
  bs 120 0xbfffffeabfaaeffbfabbfeabfaaeff

def ns634 : List Bool :=
  bs 136 0x7c7f07dfff1fc1ffc7f07dfff01fc7ffc0

def ns635 : List Bool :=
  bs 176 0xfebaaaababbfeabfeffaafeabbfefeaeffaafeabbfeb

def no1481 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaaaababbfebfafeffaafeabbfefeaeffaafeabbfeb) 12

def no1482 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebaaaababbfebffefeffaafeabbfefeaeffaafeabbfeb) 12

def no1483 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebafeaabfebabfbfefeffaafeabbfefeaeffaafeabbfeb) 12

def no1484 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebafeaabfebbfbfbfefeffaafeabbfefeaeffaafeabbfeb) 12

def no1485 : LOp :=
  .run [.go [] 0, .ink 1 iy103] 12 (bs 60 0xfebfefefeababab) 12

def nl113 : List LOp :=
  [no1481, no1482, no1483, no1484, no1485, no1318, no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333,
    no1334, no1335, no1336, no1337, no1338, no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465,
    no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488,
    no489]

def nk69 : Kind :=
  .fast nl113 nl10 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def nc195 : Cell :=
  ⟨[1], 0, ns631, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns632 (gs 7) [2, 3, 3] ns633 ns634 5 ns635 nk69⟩

def ns636 : List Bool :=
  bs 86 0x2feaeffaebbfbfefeffaeb

def np228 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1, 2] 2], gs 3, [.ink 2 iy0], gs 6, [.ink 2 iy0, .go [] 0, .go [1] 3, .go [] 0, .go [] 1], gs 8])

def na51 : SlowC :=
  ⟨ns586, np228, [1], ns459, ns460, 0, ns461, nl84⟩

def nl114 : List LOp :=
  [no1043, .run [.go [] 0] 12 (bs 32 0xafefeaeb) 12, no1044, no1045, no1046, no1047, no1048, no1049, no1050, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13,
    no14, no15, no16, no17, no18, no19, no671]

def ns637 : List Bool :=
  bs 330 0x2abfaffaefeffaebaaaeaeffbfabbfebaeabfeabfeaabbfeabfeabfebaefeffaebbfbfebaebfafeffab

def ns638 : List Bool :=
  bs 294 0x2abfaffaefeffaebaaaeaeffbfabbfebaeabfeabfeaabbfeabfebfaabfeaeaaffababfaaab

def np229 : List Op :=
  (List.flatten [gs 25, [.go [1, 1] 0, .lev 14 my84], gs 9, [.ink 2 iy6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], gs 10,
    [.ink 2 iy104], gs 8, [.lev 5 my3], gs 4, [.ink 1 iy5], gs 3, [.go [0] 2, .go [] 0, .go [] 0, .ink 2 iy105], gs 3, [.go [1] 2, .go [] 0, .go [1] 2, .go [] 0, .go []
    0, .ink 1 iy106, .go [] 0]])

def nc196 : Cell :=
  ⟨[], 0, ns637, [.go [1] 0, .go [] 0, .go [1, 1, 1] 0], .turn2 (bs 32 0xaaffbfab) ns638 ⟨np229, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs
    16 0xbfeb)⟩ nk3⟩

def ns639 : List Bool :=
  bs 322 0x2abfaffaefeffaebaaaeaeffbfabbfebaeabfeabfeaabbfeabfebfaabfeaeaaffabaabfefefebabab

def ns640 : List Bool :=
  bs 306 0x2abfaffaefeffaebaaaeaeffbfabbfebaeabfeabfeaabbfeabfebfaabfeaeafeabfaaabffebab

def np230 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy10], gs 6, [.ink 2 iy7], gs 4, [.ink 1 iy5], gs 10, [.lev 6 my3, .go [] 0, .go [1] 0], gs 8, [.lev 6 my3], gs 3, [.go [1] 0, .go [] 0,
    .go [] 0, .ink 2 iy6], gs 10, [.lev 6 my3, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 iy2], gs 3, [.go [1] 0, .go [] 0, .go [1] 0, .ink 2 iy6], gs 13, [.go [1,
    1, 1] 0], gs 20, [.lev 18 my30, .go [] 0, .go [] 0, .go [0] 2]])

def ns641 : List Bool :=
  bs 108 0xfeabafffaeffaafeabbfefeaeff

def ns642 : List Bool :=
  bs 116 0x7c7f07ff1fc1f7ffc7f07f7f7dfff

def ns643 : List Bool :=
  bs 116 0xaaaebfebabbfeabfaaeffbfabbfeb

def no1486 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaaafebabababbfeabfaaeffbfabbfeb) 10

def no1487 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebbfafeffabababbfeabfaaeffbfabbfeb) 12

def no1488 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaaaababbfaaebfabababbfeabfaaeffbfabbfeb) 9

def no1489 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaffbfabababbfeabfaaeffbfabbfeb) 12

def no1490 : LOp :=
  .run [.go [] 0, .ink 1 iy107] 12 (bs 52 0xfebafeaababab) 12

def nl115 : List LOp :=
  [no1486, no1487, no1488, no1489, no1490, no483, no484, no485, no486, no487, no488, no489]

def nk70 : Kind :=
  .fast nl115 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc197 : Cell :=
  ⟨[1, 1, 1], 0, ns639, (gs 6), .turn (bs 40 0xaaffbfabab) ns640 np230 [2, 3] ns641 ns642 0 ns643 nk70⟩

def ns644 : List Bool :=
  bs 320 0xaafebfebbfbfebaeaababbfefeaeffaebaaffaaffaaaeffaaffafeaaffabaabfeaeaaffabafeffab

def ns645 : List Bool :=
  bs 272 0xaafebfebbfbfebaeaababbfefeaeffaebaaffaaffaaaeffaaffafeaaffbfaabfaaab

def np231 : List Op :=
  (List.flatten [gs 13, [.go [1, 1] 0, .lev 8 my85], gs 9, [.ink 2 iy6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], gs 10,
    [.ink 2 iy104], gs 8, [.lev 5 my3], gs 4, [.ink 1 iy5], gs 3, [.go [0] 2, .go [] 0, .go [] 0, .ink 2 iy105], gs 3, [.go [1] 2, .go [] 0, .go [1] 2, .go [] 0, .go []
    0, .ink 1 iy106, .go [] 0]])

def nc198 : Cell :=
  ⟨[1, 1, 1], 0, ns644, (gs 9), .turn2 ns137 ns645 ⟨np231, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs 16 0xbfeb)⟩ nk3⟩

def ns646 : List Bool :=
  bs 332 0xaafebfebbfbfebaeaababbfefeaeffaebaaffaaffaaaeffaaffaaffaebbfbfebaefeffaebfeafebabab

def ns647 : List Bool :=
  bs 300 0xaafebfebbfbfebaeaababbfefeaeffaebaaffaaffaaaeffaaffafeaaffabaabfeaeaaffbfab

def np232 : List Op :=
  (List.flatten [gs 7, [.go [1, 1] 0, .ink 1 iy108], gs 9, [.ink 2 iy6], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], gs 10,
    [.ink 2 iy104], gs 8, [.lev 5 my3], gs 4, [.ink 1 iy5], gs 3, [.go [0] 2, .go [] 0, .go [] 0, .ink 2 iy105], gs 3, [.go [1] 2, .go [] 0, .go [1] 2, .go [] 0, .go []
    0, .ink 1 iy106, .go [] 0]])

def nc199 : Cell :=
  ⟨[1], 0, ns646, (List.flatten [gs 4, [.go [1, 1, 1] 0]]), .turn2 (bs 40 0xaaffbfabab) ns647 ⟨np232, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0],
    (bs 16 0xbfeb)⟩ nk3⟩

def ns648 : List Bool :=
  bs 292 0xaafebfebbfbfebaeaababbfefeaeffaebaaffaaffaaaeffaaffaaffaebbfbfebaefeffaeb

def np233 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .ink 1 iy1], gs 12, [.lev 7 my21, .go [] 0, .go [] 1, .go [] 0, .go [] 0]])

def na52 : SlowC :=
  ⟨ns587, np233, [1, 3], (bs 54 0x3fabfbffebbfeb), (bs 56 0x7df1fdfdf1fc1f), 1, ns473, nl86⟩

def np234 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .ink 1 iy1], gs 12])

def ny69 : Key :=
  ⟨nm10, false, (bs 38 0x3ffefefeab), 120⟩

def ns649 : List Bool :=
  bs 128 0xaaffaefeffaaffaaffbfbfebfafeffab

def ns650 : List Bool :=
  bs 104 0xaaffaefeffaaffafebfabfeaab

def np235 : List Op :=
  (List.flatten [gs 17, [.go [1, 1, 1, 0] 2, .lev 10 my31], gs 9, [.ink 2 iy6], gs 5])

def ns651 : List Bool :=
  bs 70 0x3ffefeafebfeabfaeb

def ns652 : List Bool :=
  bs 64 0x7df7dfff01f7ffff

def ns653 : List Bool :=
  bs 64 0xaaabfaffaaaebaeb

def no1491 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xaaabfaffabfaebaeb) 12

def no1492 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xaaabffeaaaabaebaeb) 12

def no1493 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xaaabffeaaafebaebaeb) 12

def no1494 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xaaabffebfaaaebaebaeb) 12

def no1495 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xaaabffebfabfaebaebaeb) 12

def no1496 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xaaabffffaaaabaebaebaeb) 12

def no1497 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xaaabffffaaafebaebaebaeb) 12

def no1498 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xaaabffffbfaaaebaebaebaeb) 12

def no1499 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xaaabffffbfabfaebaebaebaeb) 12

def no1500 : LOp :=
  .run [.go [] 0, .lev 9 my3] 12 (bs 44 0xfffafefebab) 11

def no1501 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfffafefebfeb) 12

def no1502 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xffffefefebfeb) 12

def no1503 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebaaafebbfefefebfeb) 9

def no1504 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebbfafeffbfefefebfeb) 12

def no1505 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaababbfaaebfbfefefebfeb) 9

def no1506 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaababbfaaffbfbfefefebfeb) 12

def no1507 : LOp :=
  .run [.go [] 0, .ink 1 iy109] 12 (bs 52 0xfebafeaababab) 12

def nl116 : List LOp :=
  [no1491, no1492, no1493, no1494, no1495, no1496, no1497, no1498, no1499, no1500, no1501, no1502, no1503, no1504, no1505, no1506, no1507, no483, no484, no485, no486,
    no487, no488, no489]

def nk71 : Kind :=
  .fast nl116 nl10 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def nc200 : Cell :=
  ⟨[], 0, ns649, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns650 np235 [1] ns651 ns652 0 ns653 nk71⟩

def ns654 : List Bool :=
  bs 132 0xaaffaefeffaaffafebfabafefefebabab

def ns655 : List Bool :=
  bs 106 0x2abfebbfbfffaaabfabfeafeaab

def np236 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0, .go [] 0, .go [1, 0] 2], gs 7, [.ink 2 iy15], gs 10, [.lev 6 my3], gs 6, [.ink 2 iy7], gs 6, [.ink 2 iy0, .go []
    0, .go [] 1, .go [] 0, .go [] 0, .ink 1 iy2], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc201 : Cell :=
  ⟨[], 0, ns654, (List.flatten [[.go [1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns655 np236 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns656 : List Bool :=
  bs 130 0x2abfebbfbfeabfebfafeaebfabafeffab

def ns657 : List Bool :=
  bs 108 0xfffaaabababafeffababafeffab

def np237 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy1], gs 3, [.go [] 1, .ink 1 iy1], gs 8])

def ns658 : List Bool :=
  bs 130 0x3ffeabfaaffbfababbfeabfeabfeabfeb

def ns659 : List Bool :=
  bs 124 0x7df1fff1fff1fff1fdfc1ffc7ffdfff

def ns660 : List Bool :=
  bs 124 0xaaaeabfefeaeaeffaaffaaffaaffaeb

def no1508 : LOp :=
  .run [.go [] 0, .ink 2 iy110] 12 (bs 10 0x3eb) 13

def nl117 : List LOp :=
  [no1508, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk72 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl117 1

def nc202 : Cell :=
  ⟨[], 0, ns656, [.go [] 0, .go [] 0, .go [1, 1, 1, 0, 3] 2], .turn (bs 32 0xaaffbfab) ns657 np237 [1] ns658 ns659 0 ns660 nk72⟩

def ns661 : List Bool :=
  bs 130 0x2abfebbfbfeabfeabfefefffeafebabab

def ns662 : List Bool :=
  bs 110 0x2abfebbfbfeabfebfafeaebfbfab

def np238 : List Op :=
  (List.flatten [gs 5, [.go [1, 1, 1, 0] 2, .ink 1 iy48], gs 9, [.ink 2 iy6], gs 5])

def nc203 : Cell :=
  ⟨[1], 0, ns661, (gs 5), .turn (bs 40 0xaaffbfabab) ns662 np238 [1] ns651 ns652 0 ns653 nk71⟩

def np239 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .go [0] 2], gs 11, [.ink 2 iy88], gs 6, [.ink 2 iy27, .go [] 0, .go [1] 2, .lev 2 my3], gs 3])

def na53 : SlowC :=
  ⟨ns588, np239, [1], ns476, (bs 56 0x7df01ffc07dfff), 0, (bs 56 0xaafebfefeffaeb), nl87⟩

def np240 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .go [0] 2], gs 11, [.ink 2 iy88], gs 6, [.ink 2 iy27, .go [] 0, .go [1] 2]])

def ny70 : Key :=
  ⟨nm0, false, (bs 56 0xfffaaabaafeaeb), 120⟩

def ns663 : List Bool :=
  bs 246 0x2feffbfabbfebaefeffbfbfaffbfbfebaeabfefeaeffaaffbfbfebfafeffab

def ns664 : List Bool :=
  bs 222 0x2feffbfabbfebaefeffbfbfaffbfbfebaeabfefeaeffafebfabfeaab

def np241 : List Op :=
  (List.flatten [gs 17, [.go [1, 1] 0, .lev 10 my31, .go [] 0, .go [1] 0], gs 5, [.go [1] 0], gs 4, [.ink 2 iy111], gs 17, [.go [2] 2], gs 12, [.lev 16 my86], gs 32,
    [.lev 17 my44], gs 4, [.ink 2 iy7, .go [] 0, .go [] 0]])

def ns665 : List Bool :=
  bs 92 0xfffbfaaafffafffebfaafeb

def ns666 : List Bool :=
  bs 86 0x1f7dfff07c01fffc1f07ff

def ns667 : List Bool :=
  bs 86 0x2fefebfaaabbfaaeaabaeb

def no1509 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2fefebfaaabbfaaeafebaeb) 12

def no1510 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2fefebfaaabbfafeaaaebaeb) 12

def no1511 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2fefebfaaabbfafeabfaebaeb) 12

def no1512 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2fefebffeaabbfaaeaabaebaeb) 12

def no1513 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2fefebffeaabbfaaeafebaebaeb) 12

def no1514 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2fefebffeaabbfafeaaaebaebaeb) 12

def no1515 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2fefebffeaabbfafeabfaebaebaeb) 12

def no1516 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faefefffbfeaabbfaaeaabaebaebaeb) 11

def no1517 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faefefffbfeaabbfaaeafebaebaebaeb) 12

def no1518 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faefefffbfeaabbfafeaaaebaebaebaeb) 12

def no1519 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faefefffbfeaabbfafeabfaebaebaebaeb) 12

def no1520 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x3faeaaaaeaeaeabfbfeaabbfaaeaabaebaebaebaeb) 9

def no1521 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x3faeaaaaeaeaeabfbfeaabbfaaeafebaebaebaebaeb) 12

def no1522 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x3faeaaaaeaeaeabfbfeaabbfafeaaaebaebaebaebaeb) 12

def no1523 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x3faeaaaaeaeaeabfbfeaabbfafeabfaebaebaebaebaeb) 12

def no1524 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x3faeaaaaeaeaebfbfbfeaabbfaaeaabaebaebaebaebaeb) 12

def no1525 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x3faeaaaaeaeaebfbfbfeaabbfaaeafebaebaebaebaebaeb) 12

def no1526 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x3faeaaaaeaeaebfbfbfeaabbfafeaaaebaebaebaebaebaeb) 12

def no1527 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x3faeaaaaeaeaebfbfbfeaabbfafeabfaebaebaebaebaebaeb) 12

def no1528 : LOp :=
  .run [.go [] 0, .lev 13 my87] 12 (bs 62 0x3faeaaaaeafffeab) 12

def no1529 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeaaaaeafffefeb) 12

def no1530 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeaaaaefeaafeaeb) 12

def no1531 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeaaaaefeaafffaeb) 12

def no1532 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaaaaefffafeffaeb) 12

def no1533 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeaaaaeffffefeffaeb) 12

def no1534 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 56 0xfebfeaabfaebab) 12

def no1535 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebfeaabfaebfeb) 12

def no1536 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebfefeaabfebfeb) 12

def nl118 : List LOp :=
  [no1509, no1510, no1511, no1512, no1513, no1514, no1515, no1516, no1517, no1518, no1519, no1520, no1521, no1522, no1523, no1524, no1525, no1526, no1527, no1528, no1529,
    no1530, no1531, no1532, no1533, no1534, no1535, no1536, no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331,
    no1332, no1333, no1334, no1335, no1336, no1337, no1338, no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462,
    no463, no464, no465, no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485,
    no486, no487, no488, no489]

def nk73 : Kind :=
  .fast nl118 nl10 (bs 60 0xbfaabfebaaabfeb) 4 6 2

def nc204 : Cell :=
  ⟨[], 0, ns663, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns664 np241 [1] ns665 ns666 0 ns667 nk73⟩

def ns668 : List Bool :=
  bs 250 0x2feffbfabbfebaefeffbfbfaffbfbfebaeabfefeaeffafebfabafefefebabab

def ns669 : List Bool :=
  bs 224 0xbfbfefeaeffaebbfbfefefebfefeffaebaaffbffffaabfabfeafeaab

def np242 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0, .go [] 0, .go [1] 0], gs 7, [.ink 2 iy15], gs 6, [.lev 4 my3, .go [] 0, .go [1] 0, .ink 1 iy11, .ink 2 iy88, .ink
    2 iy27]])

def nc205 : Cell :=
  ⟨[], 0, ns668, (List.flatten [[.go [1] 0], gs 8]), .calm (bs 58 0x2feffaaffbfabab) ns669 np242⟩

def ns670 : List Bool :=
  bs 248 0xbfbfefeaeffaebbfbfefefebfefeffaebaaffbfabbfebfafeaebfabafeffab

def ns671 : List Bool :=
  bs 220 0xbfbfefeaeffaebbfbfefefebfefeffaffafeffffeaabababafeffab

def np243 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy1], gs 7, [.ink 1 iy16, .go [] 0, .go [] 0, .lev 2 my3], gs 4, [.lev 3 my3], gs 9, [.go [1, 1] 0], gs 39, [.go [2] 2], gs 8, [.lev 30
    my88], gs 10, [.ink 2 iy14], gs 31])

def ns672 : List Bool :=
  bs 222 0x3ffefefeabffffbfabbfeabfeabfefeafebaebaebaebaebaebaebaeb

def ns673 : List Bool :=
  bs 216 0x7df7df7df7df7df7df7df7df7ffff1fff1fff1fc1ffc001fff07ff

def ns674 : List Bool :=
  bs 216 0xbffffbfaeaefeaeffaaffaaffaaaabaebaebaebaebaebaebaebaeb

def no1537 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xbffffbfaeaefeaeffaaffaaffaaafebaebaebaebaebaebaebaebaeb) 12

def no1538 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xbffffbfaeaefeaeffaaffaaffbfaaaebaebaebaebaebaebaebaebaeb) 12

def no1539 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xbffffbfaeaefeaeffaaffaaffbfabfaebaebaebaebaebaebaebaebaeb) 12

def no1540 : LOp :=
  .run [.go [] 0, .lev 19 my89] 12 (bs 46 0x2ffffefebfeb) 12

def no1541 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x3faeaaafefebfeb) 11

def no1542 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3faeaafefefebfeb) 12

def no1543 : LOp :=
  .run [.go [] 0, .ink 1 iy5] 12 (bs 32 0xfebfeaab) 12

def nl119 : List LOp :=
  [no1537, no1538, no1539, no1540, no1541, no1542, no1543, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470, no471, no472,
    no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk74 : Kind :=
  .fast nl119 nl10 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def nc206 : Cell :=
  ⟨[], 0, ns670, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns671 np243 [1] ns672 ns673 0 ns674 nk74⟩

def ns675 : List Bool :=
  bs 248 0xbfbfefeaeffaebbfbfefefebfefeffaebaaffbfabbfeabfefefffeafebabab

def ns676 : List Bool :=
  bs 228 0xbfbfefeaeffaebbfbfefefebfefeffaebaaffbfabbfebfafeaebfbfab

def np244 : List Op :=
  (List.flatten [gs 5, [.go [1, 1] 0, .ink 1 iy48, .go [] 0, .go [1] 0], gs 5, [.go [1] 0], gs 4, [.ink 2 iy111], gs 17, [.go [2] 2], gs 12, [.lev 16 my86], gs 32, [.lev
    17 my44], gs 4, [.ink 2 iy7, .go [] 0, .go [] 0]])

def nc207 : Cell :=
  ⟨[1], 0, ns675, (gs 5), .turn (bs 40 0xaaffbfabab) ns676 np244 [1] ns665 ns666 0 ns667 nk73⟩

def ns677 : List Bool :=
  bs 132 0xbfbfefeaeffaebbfbfefefebfefeffaeb

def nl120 : List LOp :=
  [no1196, no1197, no1198, no1199, no1200, no1201, no1202, no1203, no1204, no1205, no1206, no1207, no1208, no1209, no1210, no1211, no1212, no1213, no1214, no1215, no1216,
    no1217, no1218, no1219, no1220, no1221, no1222, no1223, no1224, no1225, no1226, no1227, no1228]

def no1544 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xbffeabfffafeabbfbfeabfeaababaaaebaebaebaebaebaebaebaebaeb) 12

def nl121 : List LOp :=
  [no1196, no1197, no1198, no1199, no1200, no1201, no1202, no1203, no1204, no1205, no1206, no1207, no1208, no1209, no1210, no1211, no1212, no1213, no1214, no1215, no1216,
    no1217, no1218, no1219, no1220, no1221, no1222, no1223, no1224, no1225, no1226, no1227, no1544]

def np245 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy1], gs 20, [.lev 11 my1], gs 3, [.ink 1 iy7, .go [] 0, .go [1, 2] 2], gs 4, [.ink 1 iy76, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1
    iy94, .go [] 0, .go [] 0, .go [] 2], gs 6, [.go [] 1, .ink 1 iy27], gs 4, [.ink 2 iy18, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def na54 : SlowC :=
  ⟨ns614, np245, [1], ns527, ns528, 2, ns529, nl96⟩

def np246 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy1], gs 20])

def ns678 : List Bool :=
  bs 90 0x2feffbfbfebaebfaabfbfab

def ny71 : Key :=
  ⟨nm2, false, ns678, 120⟩

def na55 : SlowC :=
  ⟨(bs 38 0x3ffefefeab), [.go [] 0, .go [] 1, .go [] 0, .go [] 0], [1, 3], (bs 54 0x3fabfbffebbfeb), (bs 56 0x7df1fdfdf1fc1f), 1, ns473, nl86⟩

def no1545 : LOp :=
  .run [.go [] 0] 12 (bs 230 0x2fffaafffebfaaefeffaaffaaaeaeaeaabaebaebaebaebaebaebaebaeb) 12

def nl122 : List LOp :=
  [no1055, no1056, no1057, no1058, no1059, no1060, no1061, no1062, no1063, no1064, no1065, no1066, no1067, no1068, no1069, no1070, no1071, no1072, no1073, no1074, no1075,
    no1076, no1077, no1078, no1079, no1080, no1081, no1082, no1083, no1084, no1085, no1086, no1087, no1088, no1089, no1090, no1091, no1092, no1093, no1094, no1095,
    no1545]

def nm21 : Mark :=
  ⟨bs 72 0xbfbfeabfeaabababaa, bs 76 0xbfbfeabfeaababababf, bs 74 0x2feffaaffaaaeaefeaa, bs 78 0x2feffaaffaaaeaefeabf⟩

def ny72 : Key :=
  ⟨nm21, true, (bs 56 0xbffeabfffafeab), 129⟩

def ns679 : List Bool :=
  bs 140 0xaaffaefeffbfababbfebaeaabfebafeffab

def ns680 : List Bool :=
  bs 116 0xaaffaefeffbfabfebaabffffeabab

def nc208 : Cell :=
  ⟨[], 0, ns679, [.go [] 0, .go [] 0, .go [1] 0], .calm (bs 32 0xaaffbfab) ns680 (List.flatten [[.go [] 0, .go [1] 0], gs 5, [.go [1] 0, .ink 1 iy112, .ink 1 iy1]])⟩

def ns681 : List Bool :=
  bs 144 0xaaffaefeffbfababbfebaeafebaaafebabab

def ns682 : List Bool :=
  bs 120 0xaaffaefeffbfababbfffaaaaaebfab

def np247 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy0], gs 10, [.lev 6 my3], gs 5, [.ink 2 iy7], gs 9, [.go [1] 0], gs 3, [.go [1, 0] 2], gs 16, [.lev 16 my27], gs 3, [.go [1] 2]])

def ns683 : List Bool :=
  bs 76 0xfffaaabfebbfefeaeff

def ns684 : List Bool :=
  bs 70 0x1f1fc1ffc7f7f07c1f

def ns685 : List Bool :=
  bs 78 0x2febfaaeaeffbfabbfeb

def no1546 : LOp :=
  .far 0 (bs 71 0x3e3f83ff8fefe0f83e) [1] (bs 78 0x2febfaaeaeffbfabbfeb)

def nl123 : List LOp :=
  [no1546]

def nk75 : Kind :=
  .fast [] nl123 (bs 78 0x2febfaaeaeffbfabbfeb) 0 0 1

def nc209 : Cell :=
  ⟨[], 0, ns681, (gs 4), .turn (bs 40 0xaaffbfabab) ns682 np247 [1] ns683 ns684 1 ns685 nk75⟩

def ns686 : List Bool :=
  bs 142 0x2abfebbfbfefeaeaeffaebaaaefffafeffab

def ns687 : List Bool :=
  bs 122 0x2abfebbfbfefeaeaeffaffaafebfeab

def np248 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.ink 1 iy1, .go [] 0, .go [1] 0], gs 5, [.go [1, 0] 2], gs 3, [.ink 1 iy84], gs 6, [.ink 2
    iy7], gs 6, [.ink 2 iy0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 1 iy2], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc210 : Cell :=
  ⟨[], 0, ns686, (List.flatten [[.go [1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns687 np248 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns688 : List Bool :=
  bs 142 0x2abfebbfbfefeaeaeffaebaaafffefebabab

def ns689 : List Bool :=
  bs 116 0xaaffaefeffbfababbfebaebffeaab

def np249 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1] 0, .go [] 0, .go [1, 1, 0] 2], gs 28, [.lev 17 my44], gs 4, [.lev 3 my3], gs 6, [.ink 2 iy0, .go [] 0,
    .go [] 1, .go [] 0, .go [] 0, .ink 1 iy2], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc211 : Cell :=
  ⟨[1], 0, ns688, (gs 6), .turn (bs 50 0x2abfaffbfabab) ns689 np249 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns690 : List Bool :=
  bs 86 0x2abfebbfbfefeaeaeffaeb

def na56 : SlowC :=
  ⟨(bs 56 0xfffaaabaafeaeb), (gs 3), [1], ns476, (bs 56 0x7df01ffc07dfff), 0, (bs 56 0xaafebfefeffaeb), nl87⟩

def nl124 : List LOp :=
  [no1097, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21, no811, no812, no813, no814, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17,
    no18, no19, no671]

def ns691 : List Bool :=
  bs 210 0x2abfaffaefeffaebaaaeaeffaaffaeabfaffbfbfebaebfafeffab

def ns692 : List Bool :=
  bs 182 0x2abfaffaefeffaebaaaeaeffaaffaeabffebfababfaaab

def np250 : List Op :=
  (List.flatten [gs 18, [.lev 10 my14], gs 9, [.go [1] 0, .lev 6 my3], gs 9, [.go [1] 0, .lev 6 my2, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iy31], gs 3, [.ink 1 iy1,
    .go [] 0, .go [1] 2], gs 3, [.ink 1 iy0], gs 5, [.ink 2 iy18], gs 8, [.lev 5 my3, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc212 : Cell :=
  ⟨[], 0, ns691, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns692 np250 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns693 : List Bool :=
  bs 210 0x2abfaffaefeffaebaaaeaeffaaffaeabffebfabaabfefefebabab

def ns694 : List Bool :=
  bs 194 0x2abfaffaefeffaebaaaeaeffaaffaeabffffabfaaabffebab

def np251 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy10], gs 6, [.ink 2 iy7], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7, .go [] 0, .go [1, 1] 0], gs 8, [.go [1, 1, 1] 0, .ink 2 iy14],
    gs 24, [.lev 13 my13, .go [] 0, .go [] 0, .ink 1 iy18], gs 9, [.go [0] 2, .lev 6 my3], gs 5, [.go [1] 2, .ink 2 iy0, .go [] 0, .ink 1 iy5, .go [] 0]])

def nc213 : Cell :=
  ⟨[1], 0, ns693, (gs 6), .turn (bs 40 0xaaffbfabab) ns694 np251 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns695 : List Bool :=
  bs 208 0xaafebfebbfbfebaeaababbfeabfebaafffafeaeaaffabafeffab

def ns696 : List Bool :=
  bs 160 0xaafebfebbfbfebaeaababbfeabfebafeaaafeaab

def np252 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 9, [.go [1] 0, .lev 6 my3], gs 9, [.go [1] 0, .lev 6 my2, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iy31], gs 3, [.ink 1 iy1, .go
    [] 0, .go [1] 2], gs 3, [.ink 1 iy0], gs 5, [.ink 2 iy18], gs 8, [.lev 5 my3, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc214 : Cell :=
  ⟨[1], 0, ns695, (gs 9), .turn ns137 ns696 np252 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns697 : List Bool :=
  bs 212 0xaafebfebbfbfebaeaababbfeabfebaafebfefeffaebfeafebabab

def ns698 : List Bool :=
  bs 188 0xaafebfebbfbfebaeaababbfeabfebaafffafeaeaaffbfab

def np253 : List Op :=
  (List.flatten [gs 6, [.ink 1 iy49], gs 9, [.go [1] 0, .lev 6 my3], gs 9, [.go [1] 0, .lev 6 my2, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iy31], gs 3, [.ink 1 iy1, .go
    [] 0, .go [1] 2], gs 3, [.ink 1 iy0], gs 5, [.ink 2 iy18], gs 8, [.lev 5 my3, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc215 : Cell :=
  ⟨[1], 0, ns697, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) ns698 np253 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns699 : List Bool :=
  bs 172 0xaafebfebbfbfebaeaababbfeabfebaafebfefeffaeb

def np254 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy7, .go [] 0, .go [1, 2] 2], gs 4, [.ink 1 iy76, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1 iy94, .go [] 0, .go [] 0, .go [] 2], gs 6,
    [.go [] 1, .ink 1 iy27], gs 4, [.ink 2 iy18, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def na57 : SlowC :=
  ⟨ns678, np254, [1], ns527, ns528, 2, ns529, nl96⟩

def no1547 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xbfaabfffaaeaababbfeabfeaaaaebaebaebaebaebaebaeb) 10

def nl125 : List LOp :=
  [no1230, no1231, no1232, no1233, no1234, no1235, no1236, no1237, no1238, no1239, no1240, no1547]

def nm22 : Mark :=
  ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩

def ny73 : Key :=
  ⟨nm22, true, (bs 42 0x2feaafffeab), 120⟩

def ns700 : List Bool :=
  bs 292 0xaaaeffaebbfbfefeaeffaeabfeabfeabfefeffaefeffaaaeffaefeaeffaeabfebfafeffab

def ns701 : List Bool :=
  bs 268 0xaaaeffaebbfbfefeaeffaeabfeabfeabfefeffaefeffaaaeffaefeaeffaebffeaab

def np255 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 9, [.go [1, 1] 0], gs 24, [.lev 18 my90, .lev 1 my3], gs 8, [.ink 2 iy34], gs 5, [.go [1, 1] 0, .lev 4 my3], gs 3, [.go
    [1] 0], gs 4, [.go [1, 1] 1, .ink 2 iy6], gs 28, [.lev 15 my44, .go [] 0, .go [] 0, .lev 2 my3], gs 10, [.lev 6 my3], gs 9])

def ns702 : List Bool :=
  bs 90 0x3ffffbfbfebfbfabfaebaeb

def ns703 : List Bool :=
  bs 84 0x7df7df7dffffc1f01ffc0

def ns704 : List Bool :=
  bs 116 0xbfaabfebafeaeaaaeaaaaebaebaeb

def no1548 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfebafeaeaaaeaabfaebaebaeb) 12

def no1549 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfaabfebafeaeaaaefeaabaebaebaeb) 12

def no1550 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfaabfebafeaeaaaefeafebaebaebaeb) 12

def no1551 : LOp :=
  .run [.go [] 0, .lev 8 my3] 12 (bs 70 0x2feaaffaebfabaafeb) 12

def no1552 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feaaffaebffebaaaeb) 12

def no1553 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaaffaebffebabfaeb) 12

def no1554 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feaaffaebffffaaabaeb) 12

def no1555 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaaffaebffffaafebaeb) 12

def no1556 : LOp :=
  .far 0 (bs 79 0x3efbefff83f8000fff80) [5] (bs 118 0x3faeabfaaffaebfbfeffabaaaebaeb)

def no1557 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x3faeabfaaffaebfbfeffababfaebaeb) 12

def no1558 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faeabfaaffaebfbfeffbfaaabaebaeb) 12

def no1559 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faeabfaaffaebfbfeffbfaafebaebaeb) 12

def no1560 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faeabfaaffaffbfbfebfabaaaebaebaeb) 12

def no1561 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faeabfaaffaffbfbfebfababfaebaebaeb) 12

def no1562 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faeabfaaffaffbfbfebfbfaaabaebaebaeb) 12

def no1563 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faeabfaaffaffbfbfebfbfaafebaebaebaeb) 12

def no1564 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeabfaaffaffbfbfffbfabaaaebaebaebaeb) 12

def no1565 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faeabfaaffaffbfbfffbfababfaebaebaebaeb) 12

def no1566 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faeabfaaffaffbfbfffbfbfaaabaebaebaebaeb) 12

def no1567 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3faeabfaaffaffbfbfffbfbfaafebaebaebaebaeb) 12

def no1568 : LOp :=
  .run [.go [] 0, .lev 10 my29] 12 (bs 98 0x2feaaffaeaabafeafebffebab) 10

def nl126 : List LOp :=
  [no1548, no1549, no1550, no1551, no1552, no1553, no1554, no1555, no1556, no1557, no1558, no1559, no1560, no1561, no1562, no1563, no1564, no1565, no1566, no1567, no1568,
    no977, no978, no979, no980, no981, no982, no983, no984, no985, no986, no987, no988, no989, no990, no991, no992, no993, no994, no995, no996, no997, no998, no999,
    no1000, no1001, no1002, no1003, no1004, no1005, no449, no450, no451, no452, no453, no454, no455, no456, no457, no458, no459, no460, no461, no462, no463, no464, no465,
    no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488,
    no489]

def nk76 : Kind :=
  .fast nl126 nl10 (bs 60 0xbfaabfebaaabfeb) 5 6 2

def nc216 : Cell :=
  ⟨[], 0, ns700, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns701 np255 [1] ns702 ns703 4 ns704 nk76⟩

def ns705 : List Bool :=
  bs 296 0xaaaeffaebbfbfefeaeffaeabfeabfeabfefeffaefeffaaaeffaefeaeffaebfafefefebabab

def ns706 : List Bool :=
  bs 258 0x2aabbfebaefeffbfabbfebaaffaaffafebffebbfabfafeffaefeababababfeaab

def np256 : List Op :=
  (List.flatten [gs 21, [.go [1] 0, .lev 12 my28], gs 46, [.lev 24 my91, .go [] 0, .go [] 0, .lev 2 my3, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 1, .ink 1
    iy0], gs 28, [.lev 15 my44], gs 7])

def ns707 : List Bool :=
  bs 144 0xfffafeffabfaebaafffaafebafefeafebaeb

def ns708 : List Bool :=
  bs 138 0x1f7df7dffffc1f7dfff01fff7df7ffffc1f

def ns709 : List Bool :=
  bs 146 0x2feabaaaaaebaebfbfeaabfeabaaaabaebaeb

def no1569 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x2feabaaaaaebaebfbfeaabfeabaaafebaebaeb) 12

def no1570 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x2feabaaaaaebaebfbfeaabfeabbfaaaebaebaeb) 12

def no1571 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x2feabaaaaaebaebfbfeaabfeabbfabfaebaebaeb) 12

def no1572 : LOp :=
  .run [.go [] 0, .lev 7 my3] 12 (bs 106 0x2feabaaaaaebaebfbfeaabfefeb) 12

def no1573 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2feabaaaaaebaebfbfeabfafeaeb) 12

def no1574 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2feabaaaaaebaebfbfeabfafffaeb) 12

def no1575 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2feabaaaaaebaffbfbfeabffeffaeb) 12

def no1576 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feabaaaaaebaffbfbfebfaafeffaeb) 12

def no1577 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feabaaaaaebaffbfbfebfafefeffaeb) 12

def no1578 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 100 0xbfaaeaaafebfffafeaeaafeab) 12

def no1579 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaaeaaafebfffafeaeaafefeb) 12

def no1580 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaaeaaafebfffafeaeafefeaeb) 12

def no1581 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaaeaaafebfffafeaeafefffaeb) 12

def no1582 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 78 0x2feabaaabfafffebffeb) 12

def no1583 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2fefffaaebfbfefffbfeb) 12

def no1584 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2fefffaaffbfbfeabfbfeb) 12

def no1585 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2fefffaaffbfbfebfbfbfeb) 12

def no1586 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 102 0x3faeaaaaeaeaeffafebfabaaab) 8

def no1587 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faeaaaaeaeaeffafebfabaafeb) 12

def no1588 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x3faeaaaaeaeaeffafebffebaaaeb) 12

def no1589 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x3faeaaaaeaeaeffafebffebabfaeb) 12

def no1590 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x3faeaaaaeaeaeffafebffffaaabaeb) 12

def no1591 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaeaeaeffafebffffaafebaeb) 12

def no1592 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faebfaaaeaffafffefeffabaaaebaeb) 12

def no1593 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faebfaaaeaffafffefeffababfaebaeb) 12

def no1594 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faebfaaaeaffafffefeffbfaaabaebaeb) 12

def no1595 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faebfaaaeaffafffefeffbfaafebaebaeb) 12

def no1596 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faebfaaaeafffeaafeaebfabaaaebaebaeb) 12

def no1597 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faebfaaaeafffeaafeaebfababfaebaebaeb) 12

def no1598 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faebfaaaeafffeaafeaebfbfaaabaebaebaeb) 12

def no1599 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faebfaaaeafffeaafeaebfbfaafebaebaebaeb) 12

def no1600 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faebfaaaeafffeaafeaffbfabaaaebaebaebaeb) 12

def no1601 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3faebfaaaeafffeaafeaffbfababfaebaebaebaeb) 12

def no1602 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x3faebfaaaeafffeaafeaffbfbfaaabaebaebaebaeb) 12

def no1603 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x3faebfaaaeafffeaafeaffbfbfaafebaebaebaebaeb) 12

def no1604 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x3faebfaaaeafffeafeaaaffbfabaaaebaebaebaebaeb) 12

def no1605 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x3faebfaaaeafffeafeaaaffbfababfaebaebaebaebaeb) 12

def no1606 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x3faebfaaaeafffeafeaaaffbfbfaaabaebaebaebaebaeb) 12

def no1607 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x3faebfaaaeafffeafeaaaffbfbfaafebaebaebaebaebaeb) 12

def no1608 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x3faebfaaaeafffeafebfaaffbfabaaaebaebaebaebaebaeb) 12

def no1609 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x3faebfaaaeafffeafebfaaffbfababfaebaebaebaebaebaeb) 12

def no1610 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x3faebfaaaeafffeafebfaaffbfbfaaabaebaebaebaebaebaeb) 12

def no1611 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x3faebfaaaeafffeafebfaaffbfbfaafebaebaebaebaebaebaeb) 12

def no1612 : LOp :=
  .run [.go [] 0, .lev 14 my19] 12 (bs 82 0x3faebfaaaefeaaaaafeab) 12

def no1613 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faebfaaaefeaaaaafefeb) 12

def no1614 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faebfaaaefeaaaafefeaeb) 12

def no1615 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faebfaaaefeaaaafefffaeb) 12

def no1616 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faebfaaaefeaafefeaeffaeb) 12

def no1617 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 64 0xfebafeaabbffeaab) 12

def no1618 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebafeaabbffeafeb) 12

def no1619 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebafeafebaaaaaaeb) 12

def no1620 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebafeafebaaaabfaeb) 12

def no1621 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebafeafebaafeaabaeb) 12

def no1622 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebafeafebaafeafebaeb) 12

def no1623 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebafeafebafeaaaaebaeb) 12

def no1624 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebafeafebafeaabfaebaeb) 12

def no1625 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebafeafebafefeaabaebaeb) 12

def no1626 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebafeafebafefeafebaebaeb) 12

def no1627 : LOp :=
  .run [.go [] 0, .lev 6 my3] 12 (bs 54 0x3faffaaaabfeab) 12

def no1628 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x3faffaaaabfefeb) 12

def no1629 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3faffaaabfafeaeb) 12

def no1630 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faffaaabfafffaeb) 12

def no1631 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faffafeabffeffaeb) 12

def no1632 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faffafebfaafeffaeb) 12

def no1633 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faffafebfafefeffaeb) 12

def no1634 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 68 0xbfabfabfaabfafeab) 10

def no1635 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbfabfabfaabfafefeb) 12

def no1636 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfabfabfaabffefeaeb) 12

def no1637 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfabfabfaabffefffaeb) 12

def no1638 : LOp :=
  .run [.go [] 0, .ink 2 iy18] 12 (bs 48 0xbfabfbfaaaab) 12

def no1639 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xbfabfbfaaafeb) 12

def no1640 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xbfabfbfbfaaaeb) 12

def no1641 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xbfabfbfbfabfaeb) 12

def no1642 : LOp :=
  .run [.go [] 0, .lev 3 my3] 12 (bs 32 0xbfbfbfab) 12

def nl127 : List LOp :=
  [no1569, no1570, no1571, no1572, no1573, no1574, no1575, no1576, no1577, no1578, no1579, no1580, no1581, no1582, no1583, no1584, no1585, no1586, no1587, no1588, no1589,
    no1590, no1591, no1592, no1593, no1594, no1595, no1596, no1597, no1598, no1599, no1600, no1601, no1602, no1603, no1604, no1605, no1606, no1607, no1608, no1609,
    no1610, no1611, no1612, no1613, no1614, no1615, no1616, no1617, no1618, no1619, no1620, no1621, no1622, no1623, no1624, no1625, no1626, no1627, no1628, no1629,
    no1630, no1631, no1632, no1633, no1634, no1635, no1636, no1637, no1638, no1639, no1640, no1641, no1642, no96, no97]

def nk77 : Kind :=
  .fast nl127 nl2 (bs 16 0xbfeb) 4 0 1

def nc217 : Cell :=
  ⟨[], 0, ns705, (List.flatten [[.go [1, 1, 1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns706 np256 [1] ns707 ns708 1 ns709 nk77⟩

def ns710 : List Bool :=
  bs 294 0x2aabbfebaefeffbfabbfebaaffaaffaaffbfbfebbfbfeaabbfebbfabbfebafebfabafeffab

def ns711 : List Bool :=
  bs 258 0x2aabbfebaefeffbfabbfebaaffaaffafebffebabfffafefebababbfebaafeffab

def np257 : List Op :=
  (List.flatten [gs 5, [.ink 2 iy20, .go [] 0, .go [] 0, .ink 1 iy1, .go [] 0, .go [1] 0], gs 48, [.lev 26 my92], gs 5, [.ink 1 iy6], gs 3, [.go [1, 1, 1] 1], gs 20,
    [.lev 13 my19], gs 7, [.ink 2 iy0], gs 7, [.ink 2 iy0], gs 5, [.ink 2 iy18, .go [] 0, .go [] 0, .ink 1 iy5, .go [] 0, .go [] 1], gs 3, [.ink 1 iy6], gs 8, [.go [] 1,
    .ink 2 iy15], gs 3, [.go [1] 2, .ink 2 iy18]])

def nc218 : Cell :=
  ⟨[], 0, ns710, [.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns711 np257 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns712 : List Bool :=
  bs 294 0x2aabbfebaefeffbfabbfebaaffaaffaaffbfbfebbfbfeaabbfebbfabbfebaafffeafebabab

def ns713 : List Bool :=
  bs 274 0x2aabbfebaefeffbfabbfebaaffaaffaaffbfbfebbfbfeaabbfebbfabbfebafebfbfab

def np258 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 9, [.go [1, 1] 0], gs 24, [.lev 18 my90, .lev 1 my3], gs 8, [.ink 2 iy34], gs 5, [.go [1, 1] 0, .lev 4 my3], gs 3, [.go
    [1] 0], gs 4, [.go [1, 1] 1, .ink 2 iy6], gs 28, [.lev 15 my44, .go [] 0, .go [] 0, .lev 2 my3], gs 10, [.lev 6 my3], gs 9])

def nc219 : Cell :=
  ⟨[1], 0, ns712, (gs 5), .turn (bs 40 0xaaffbfabab) ns713 np258 [1] ns702 ns703 4 ns704 nk76⟩

def ns714 : List Bool :=
  bs 238 0x2aabbfebaefeffbfabbfebaaffaaffaaffbfbfebbfbfeaabbfebbfabbfeb

def ns715 : List Bool :=
  bs 132 0xaaaeffaebbfbfeabfeaababfebafeffab

def ns716 : List Bool :=
  bs 104 0xaaaeffaebbfbfebfaaabaaabab

def np259 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 3, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy6], gs 17, [.go [] 2, .lev 10 my24, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go
    [] 0]])

def nc220 : Cell :=
  ⟨[], 0, ns715, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns716 np259 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns717 : List Bool :=
  bs 136 0xaaaeffaebbfbfeabfeaabfebaaafebabab

def ns718 : List Bool :=
  bs 112 0xaaaeffaebbfbfebffefefeababab

def np260 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0], gs 3, [.ink 1 iy16], gs 8, [.ink 2 iy15], gs 3, [.go [] 2, .ink 1 iy113, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc221 : Cell :=
  ⟨[], 0, ns717, (gs 4), .turn (bs 40 0xaaffbfabab) ns718 np260 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns719 : List Bool :=
  bs 134 0x2aabbfebaefeffaaffaaaeaefffafeffab

def ns720 : List Bool :=
  bs 114 0x2aabbfebaefeffafebfabaafffeab

def np261 : List Op :=
  (List.flatten [gs 5, [.go [1, 1] 0, .ink 2 iy0], gs 3, [.go [] 1, .go [] 0, .go [1] 2, .ink 2 iy1], gs 7, [.ink 1 iy16, .go [] 0]])

def ns721 : List Bool :=
  bs 96 0xffffebfbfeafebbfabfbfabf

def ns722 : List Bool :=
  bs 90 0x1f7ffff7ffff7dfffff07c0

def ns723 : List Bool :=
  bs 122 0x2feaaffaeaaaeaaaabaeaaaaeaaaaeb

def no1643 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feaaffaeaaaeaaaabaeaaaaeaabfaeb) 12

def no1644 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feaaffaeaaaeaaaabaeaaaaefeaabaeb) 12

def no1645 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feaaffaeaaaeaaaabaeaaaaefeafebaeb) 12

def no1646 : LOp :=
  .run [.go [] 0, .lev 4 my3] 12 (bs 100 0xbfaabfebaaabaaaaaebaaafeb) 12

def no1647 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebaaabaaaaaebbfaaaeb) 12

def no1648 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebaaabaaaaaebbfabfaeb) 12

def no1649 : LOp :=
  .run [.go [] 0, .lev 3 my3] 12 (bs 80 0xbfaabfebaaabaaabfaeb) 12

def no1650 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaabafeaabaeb) 12

def no1651 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfebaaabafeafebaeb) 12

def no1652 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfaabfebaaabfeaaaaebaeb) 12

def no1653 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfebaaabfeaabfaebaeb) 12

def no1654 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfebaaabfefeaabaebaeb) 12

def no1655 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebaaabfefeafebaebaeb) 12

def no1656 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebafeabfeaaaaebaebaeb) 12

def no1657 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfebafeabfeaabfaebaebaeb) 12

def no1658 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfaabfebafeabfefeaabaebaebaeb) 12

def no1659 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfebafeabfefeafebaebaebaeb) 12

def no1660 : LOp :=
  .run [.go [] 0, .lev 8 my1] 12 (bs 46 0x2fffaafffeab) 12

def nl128 : List LOp :=
  [no1643, no1644, no1645, no1646, no1647, no1648, no1649, no1650, no1651, no1652, no1653, no1654, no1655, no1656, no1657, no1658, no1659, no1660]

def nk78 : Kind :=
  .fast nl128 nl26 (bs 46 0x2fffaafffeab) 3 6 2

def nc222 : Cell :=
  ⟨[], 0, ns719, (List.flatten [[.go [1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns720 np261 [1] ns721 ns722 4 ns723 nk78⟩

def ns724 : List Bool :=
  bs 134 0x2aabbfebaefeffaaffaaaeafffefebabab

def ns725 : List Bool :=
  bs 108 0xaaaeffaebbfbfeabfeafebfeaab

def np262 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy2], gs 5, [.go [] 1, .go [] 0, .go [] 1], gs 3, [.ink 2 iy26], gs 8, [.go [] 1,
    .ink 2 iy15], gs 3, [.go [1] 2, .ink 2 iy18]])

def nc223 : Cell :=
  ⟨[1], 0, ns724, (gs 6), .turn (bs 50 0x2abfaffbfabab) ns725 np262 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns726 : List Bool :=
  bs 148 0xaafebfebbfbfebaeaababbfeabfebfafeffab

def ns727 : List Bool :=
  bs 124 0xaafebfebbfbfebaeaababbfebffeaab

def np263 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iy31], gs 3, [.ink 1 iy1, .go [] 0, .go [1] 2], gs 3, [.ink 1 iy0], gs 5, [.ink 2
    iy18], gs 8, [.lev 5 my3, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc224 : Cell :=
  ⟨[], 0, ns726, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns727 np263 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns728 : List Bool :=
  bs 152 0xaafebfebbfbfebaeaababbfebfafefefebabab

def ns729 : List Bool :=
  bs 126 0x2abfaffaefeffaebbfafeaaffbffeaab

def np264 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 1] 0, .lev 6 my3], gs 14, [.lev 8 my61], gs 5, [.ink 1 iy0], gs 5, [.ink 2 iy7], gs 3, [.go [1] 2, .go [] 0, .go [] 0, .ink 1 iy15, .go
    [] 0]])

def nc225 : Cell :=
  ⟨[], 0, ns728, (List.flatten [[.go [1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns729 np264 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50 0x3faeffaaabfeb)
    nk52⟩

def ns730 : List Bool :=
  bs 150 0x2abfaffaefeffaebaaaeaeffafebfabafeffab

def ns731 : List Bool :=
  bs 126 0x2abfaffaefeffaebaaaffafffefeffab

def np265 : List Op :=
  (List.flatten [gs 8, [.ink 2 iy16], gs 3, [.go [1, 1, 1] 0], gs 8, [.lev 7 my13], gs 5, [.ink 1 iy0], gs 5, [.ink 2 iy7], gs 3, [.go [1] 2, .go [] 0, .go [] 0, .ink 1
    iy15, .go [] 0]])

def nc226 : Cell :=
  ⟨[], 0, ns730, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns731 np265 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50 0x3faeffaaabfeb) nk52⟩

def ns732 : List Bool :=
  bs 150 0x2abfaffaefeffaebaaaeaeffaafffeafebabab

def ns733 : List Bool :=
  bs 130 0x2abfaffaefeffaebaaaeaeffafebfbfab

def np266 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iy31], gs 3, [.ink 1 iy1, .go [] 0, .go [1] 2], gs 3, [.ink 1 iy0], gs 5, [.ink 2
    iy18], gs 8, [.lev 5 my3, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc227 : Cell :=
  ⟨[1], 0, ns732, (gs 5), .turn (bs 40 0xaaffbfabab) ns733 np266 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def nm23 : Mark :=
  ⟨bs 40 0xaafeababaa, bs 44 0xaafeabababf, bs 42 0x2abfaaefeaa, bs 46 0x2abfaaefeabf⟩

def ns734 : List Bool :=
  bs 232 0xabababababababababababababababababababababababababbfaabfeb

def ny74 : Key :=
  ⟨nm23, true, ns734, 120⟩

def no1661 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 37

def nl129 : List LOp :=
  [no1661]

def nl130 : List LOp :=
  [no1661, no811, no812, no813, no814, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no671]

def ns735 : List Bool :=
  bs 180 0xaafebfebbfbfebaeaababbfeabfebaafeabfebafeffab

def ns736 : List Bool :=
  bs 156 0xaafebfebbfbfebaeaababbfeabfffaaabfeabab

def np267 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy10], gs 8, [.go [1, 1, 1] 0, .ink 2 iy6], gs 24, [.lev 13 my13, .go [] 0, .go [] 0, .ink 1 iy18], gs 9, [.go
    [0] 2, .lev 6 my3], gs 5, [.go [1] 2, .ink 2 iy0, .go [] 0, .ink 1 iy5, .go [] 0]])

def nc228 : Cell :=
  ⟨[], 0, ns735, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns736 np267 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns737 : List Bool :=
  bs 184 0xaafebfebbfbfebaeaababbfeabfebaafefebaaafebabab

def ns738 : List Bool :=
  bs 160 0xaafebfebbfbfebaeaababbfeabfebfefffaebfab

def np268 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1] 0], gs 3, [.ink 1 iy0, .go [] 0, .go [] 0, .lev 2 my3], gs 6, [.go [1, 1, 1] 0, .ink 2 iy6], gs 24, [.lev 13 my13, .go [] 0, .go []
    0, .ink 1 iy18], gs 9, [.go [0] 2, .lev 6 my3], gs 5, [.go [1] 2, .ink 2 iy0, .go [] 0, .ink 1 iy5, .go [] 0]])

def nc229 : Cell :=
  ⟨[], 0, ns737, (gs 4), .turn (bs 40 0xaaffbfabab) ns738 np268 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns739 : List Bool :=
  bs 182 0x2abfaffaefeffaebaaaeaeffaaffaeabfaaefffafeffab

def ns740 : List Bool :=
  bs 162 0x2abfaffaefeffaebaaaeaeffaaffaebfbffebfeab

def np269 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0], gs 3, [.ink 2 iy0], gs 6, [.ink 2 iy0], gs 3, [.ink 1 iy1], gs 3, [.go [1, 1, 1] 0], gs 6, [.ink 1 iy38], gs 4, [.ink 1 iy2], gs
    25, [.go [] 1], gs 3, [.go [1] 3], gs 15])

def ns741 : List Bool :=
  bs 282 0x3ffeabfaaffbfbfaaeffbfbfeabfefeffbfabfaebaebaebaebaebaebaebaebaebaebaeb

def ns742 : List Bool :=
  bs 276 0x7df7df7df7df7df7df7df7df7df7df7df7dffffc07ff1fff01ffc7f07c1ffc7ffdfff

def ns743 : List Bool :=
  bs 276 0xaaaeabfefefeabbfefeffaaffbfbfeaaaaebaebaebaebaebaebaebaebaebaebaebaeb

def no1662 : LOp :=
  .run [.go [] 0] 12 (bs 280 0xaaaeabfefefeabbfefeffaaffbfbfeaabfaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no1663 : LOp :=
  .run [.go [] 0] 12 (bs 284 0xaaaeabfefefeabbfefeffaaffbfbfefeaabaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no1664 : LOp :=
  .run [.go [] 0] 12 (bs 288 0xaaaeabfefefeabbfefeffaaffbfbfefeafebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no1665 : LOp :=
  .run [.go [] 0, .lev 26 my93] 12 (bs 10 0x3eb) 13

def nl131 : List LOp :=
  [no1662, no1663, no1664, no1665, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk79 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl131 1

def nc230 : Cell :=
  ⟨[], 0, ns739, (List.flatten [[.go [1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns740 np269 [1] ns741 ns742 0 ns743 nk79⟩

def ns744 : List Bool :=
  bs 182 0x2abfaffaefeffaebaaaeaeffaaffaeabfaafffefebabab

def ns745 : List Bool :=
  bs 156 0xaafebfebbfbfebaeaababbfeabfebaaffffeaab

def np270 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 9, [.go [1] 0, .lev 6 my3], gs 9, [.go [1] 0, .lev 6 my2, .go [] 0, .go [1, 1, 1] 0], gs 7, [.ink 2 iy31], gs 3, [.ink 1 iy1, .go
    [] 0, .go [1] 2], gs 3, [.ink 1 iy0], gs 5, [.ink 2 iy18], gs 8, [.lev 5 my3, .go [] 0, .go [] 1], gs 8, [.lev 6 my3], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc231 : Cell :=
  ⟨[1], 0, ns744, (gs 6), .turn (bs 50 0x2abfaffbfabab) ns745 np270 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def nm24 : Mark :=
  ⟨bs 104 0xaaffaafeababbfeabfeabfeaaa, bs 108 0xaaffaafeababbfeabfeabfeaabf, bs 106 0x2abfeabfaaeaeffaaffaaffbfaa, bs 110 0x2abfeabfaaeaeffaaffaaffbfabf⟩

def ns746 : List Bool :=
  bs 244 0xababababababababababababababababababababababababfebaabfbfeaab

def ny75 : Key :=
  ⟨nm24, true, ns746, 124⟩

def no1666 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebaabfbfeafeb) 36

def no1667 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebfeaabaaaaaeb) 12

def no1668 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebfeaabaaabfaeb) 12

def no1669 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebfeaabafeaabaeb) 12

def no1670 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebfeaabafeafebaeb) 12

def no1671 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebfeaabfeaaaaebaeb) 12

def no1672 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebfeaabfeaabfaebaeb) 12

def no1673 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebfeaabfefeaabaebaeb) 12

def no1674 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebfeaabfefeafebaebaeb) 12

def no1675 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebfefeabfeaaaaebaebaeb) 12

def no1676 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebfefeabfeaabfaebaebaeb) 12

def no1677 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebfefeabfefeaabaebaebaeb) 12

def no1678 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebfefeabfefeafebaebaebaeb) 12

def no1679 : LOp :=
  .run [.go [] 0, .lev 8 my1] 12 (bs 30 0x3ffebfab) 12

def no1680 : LOp :=
  .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12

def no1681 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3faeaaaaefffbfeb) 9

def no1682 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeaabfaeabfbfeb) 12

def no1683 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12

def no1684 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 50 0x3faefeaabfeab) 12

def no1685 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x3faefeaabfefeb) 12

def no1686 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x3faefeabfafeaeb) 12

def no1687 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb) 12

def no1688 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaeabffeffaeb) 9

def no1689 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaebfaafeffaeb) 12

def no1690 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfafefeffaeb) 12

def no1691 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 72 0xfebaaaababfffafeab) 12

def no1692 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12

def no1693 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebaaaababffffefeaeb) 12

def no1694 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12

def no1695 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12

def no1696 : LOp :=
  .run [.go [] 0, .ink 2 iy18, .lev 1 my3] 12 (bs 36 0xfebaaafeb) 12

def nl132 : List LOp :=
  [no1666, no1667, no1668, no1669, no1670, no1671, no1672, no1673, no1674, no1675, no1676, no1677, no1678, no1679, no1680, no1681, no1682, no1683, no1684, no1685, no1686,
    no1687, no1688, no1689, no1690, no1691, no1692, no1693, no1694, no1695, no1696, no786, no787, no788, no21]

def no1697 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfffafeaeabfeaaaaebaebaebaeb) 12

def nl133 : List LOp :=
  [no1666, no1667, no1668, no1669, no1670, no1671, no1672, no1673, no1674, no1675, no1676, no1677, no1678, no1697]

def ny76 : Key :=
  ⟨nm2, true, (bs 30 0x3ffebfab), 120⟩

def ns747 : List Bool :=
  bs 128 0xaaffaafeababbfeabfeabfebfafeffab

def ns748 : List Bool :=
  bs 104 0xaaffaafeababbfeabfebffeaab

def np271 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 my3], gs 3, [.go [1] 0], gs 5, [.ink 2 iy6], gs 24, [.lev 13 my13], gs 3, [.go [1] 2], gs 17, [.go [1] 2], gs 7])

def ns749 : List Bool :=
  bs 184 0xfffaabfffbfbfeabfaffbfabfaebaebaebaebaebaebaeb

def ns750 : List Bool :=
  bs 178 0x1f7df7df7df7df7df7df7df7ffff01f7ffc07ff7f07c0

def ns751 : List Bool :=
  bs 210 0x2feaaffaeaaaeaefeffaafebfeaaaaebaebaebaebaebaebaebaeb

def no1698 : LOp :=
  .run [.go [] 0] 12 (bs 214 0x2feaaffaeaaaeaefeffaafebfeaabfaebaebaebaebaebaebaebaeb) 12

def no1699 : LOp :=
  .run [.go [] 0] 12 (bs 218 0x2feaaffaeaaaeaefeffaafebfefeaabaebaebaebaebaebaebaebaeb) 12

def no1700 : LOp :=
  .run [.go [] 0] 12 (bs 222 0x2feaaffaeaaaeaefeffaafebfefeafebaebaebaebaebaebaebaebaeb) 12

def no1701 : LOp :=
  .run [.go [] 0, .lev 18 my94] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl134 : List LOp :=
  [no1698, no1699, no1700, no1701]

def nk80 : Kind :=
  .fast nl134 nl10 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def nc232 : Cell :=
  ⟨[], 0, ns747, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns748 np271 [1] ns749 ns750 4 ns751 nk80⟩

def ns752 : List Bool :=
  bs 132 0xaaffaafeababbfeabfebfafefefebabab

def ns753 : List Bool :=
  bs 102 0x2abfeabfaaffaeafeffbffeaab

def np272 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 14, [.lev 8 my21], gs 3, [.go [0] 2], gs 3, [.ink 2 iy0], gs 4, [.go [1] 2, .ink 2 iy18, .go [] 0, .ink 1 iy5, .go []
    0]])

def nc233 : Cell :=
  ⟨[], 0, ns752, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns753 np272 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0
    (bs 20 0xaaaeb) nk0⟩

def ns754 : List Bool :=
  bs 130 0x2abfeabfaaeaeffaaffafebfabafeffab

def ns755 : List Bool :=
  bs 106 0x2abfeabfaaeaeffaffffefeffab

def ns756 : List Bool :=
  bs 140 0xafebfbffffafffaefebfefeffbfbfeabfeb

def ns757 : List Bool :=
  bs 142 0x1f7c7ffc07ff01ffc07dfdfc7f007fff07c0

def ns758 : List Bool :=
  bs 174 0x2feaaffaeaafeaaaeaeffabbfaffbfbfefeffaaffaeb

def no1702 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x2feaaffaeaafeaaaffaebfabbfaffbfbfefeffaaffaeb) 12

def no1703 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeaafeaaaffaffbfabbfaffbfbfefeffaaffaeb) 12

def no1704 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x2feaaffaeaafebfafeaaffbfabbfaffbfbfefeffaaffaeb) 12

def no1705 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x2feaaffaeaafebfafffaaffbfabbfaffbfbfefeffaaffaeb) 12

def no1706 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x2feaaffaffaafebffeffaaffbfabbfaffbfbfefeffaaffaeb) 12

def no1707 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x2feaaffaffaafffaafeffaaffbfabbfaffbfbfefeffaaffaeb) 12

def no1708 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x2feaaffaffaafffafefeffaaffbfabbfaffbfbfefeffaaffaeb) 12

def no1709 : LOp :=
  .run [.go [] 0, .ink 2 iy114] 12 (bs 72 0xbffebffebfaaabaaab) 12

def no1710 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbffebffebfaaabaafeb) 12

def no1711 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffebffebfaafebaaaeb) 12

def no1712 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffebffebfaafebabfaeb) 12

def no1713 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffebffebfaafffaaabaeb) 12

def no1714 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffebffebfaafffaafebaeb) 12

def no1715 : LOp :=
  .far 0 (bs 85 0xfbefbffe03ffe0f800f80) [4] (bs 116 0xbfaabfffaaabaaabafeffaaaebaeb)

def no1716 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfffaaabaaabafeffabfaebaeb) 12

def no1717 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfaabfffaaabaafffaaeaaaabaebaeb) 12

def no1718 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfaabfffaaabaafffaaeaaafebaebaeb) 12

def no1719 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbfaabfffaaabaafffaaebfaaaebaebaeb) 12

def no1720 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbfaabfffaaabaafffaaebfabfaebaebaeb) 12

def no1721 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabfffaaabaafffaaffaaaabaebaebaeb) 12

def no1722 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfaabfffaaabaafffaaffaaafebaebaebaeb) 12

def no1723 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbfaabfffaaabaafffaaffbfaaaebaebaebaeb) 12

def no1724 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xbfaabfffaaabaafffaaffbfabfaebaebaebaeb) 12

def no1725 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbfaabfffaafebafeffaaffaaaabaebaebaebaeb) 12

def no1726 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbfaabfffaafebafeffaaffaaafebaebaebaebaeb) 12

def no1727 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xbfaabfffaafebafeffaaffbfaaaebaebaebaebaeb) 12

def no1728 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xbfaabfffaafebafeffaaffbfabfaebaebaebaebaeb) 12

def no1729 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xbfaabfffaafebfefeffaaffaaaabaebaebaebaebaeb) 12

def no1730 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xbfaabfffaafebfefeffaaffaaafebaebaebaebaebaeb) 12

def no1731 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xbfaabfffaafebfefeffaaffbfaaaebaebaebaebaebaeb) 12

def no1732 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xbfaabfffaafebfefeffaaffbfabfaebaebaebaebaebaeb) 12

def no1733 : LOp :=
  .far 0 (bs 177 0xfbefbefbefbefbefbeffffe3ffe03ff80fbffefe0f80) [4] (bs 208 0xbfaabfebaaababaafebfefeffaaffaaaabaebaebaebaebaebaeb)

def no1734 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xbfaabfebaaababaafebfefeffaaffaaafebaebaebaebaebaebaeb) 12

def no1735 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xbfaabfebaaababaafebfefeffaaffbfaaaebaebaebaebaebaebaeb) 12

def no1736 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xbfaabfebaaababaafebfefeffaaffbfabfaebaebaebaebaebaebaeb) 12

def no1737 : LOp :=
  .run [.go [] 0, .lev 15 my95] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl135 : List LOp :=
  [no1702, no1703, no1704, no1705, no1706, no1707, no1708, no1709, no1710, no1711, no1712, no1713, no1714, no1715, no1716, no1717, no1718, no1719, no1720, no1721, no1722,
    no1723, no1724, no1725, no1726, no1727, no1728, no1729, no1730, no1731, no1732, no1733, no1734, no1735, no1736, no1737]

def nk81 : Kind :=
  .fast nl135 nl10 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def nc234 : Cell :=
  ⟨[], 0, ns754, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns755 (List.flatten [[.go [] 0, .go [1, 1] 0], gs 10]) [1, 3] ns756 ns757 4 ns758 nk81⟩

def ns759 : List Bool :=
  bs 130 0x2abfeabfaaeaeffaaffaafffeafebabab

def ns760 : List Bool :=
  bs 110 0x2abfeabfaaeaeffaaffafebfbfab

def np273 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .ink 1 iy7], gs 3, [.go [1] 0], gs 5, [.ink 2 iy6], gs 24, [.lev 13 my13], gs 3, [.go [1] 2], gs 17, [.go [1] 2], gs 7])

def nc235 : Cell :=
  ⟨[1], 0, ns759, (gs 5), .turn (bs 40 0xaaffbfabab) ns760 np273 [1] ns749 ns750 4 ns751 nk80⟩

def ny77 : Key :=
  ⟨nm0, false, (bs 52 0xbfaaaaaaebfab), 141⟩

def np274 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy0], gs 10, [.lev 6 my3], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7, .go [] 0, .go [] 1], gs 7])

def no1738 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2aabfaebaebaeb) 12

def no1739 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feaabaebaebaeb) 12

def no1740 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feafebaebaebaeb) 12

def no1741 : LOp :=
  .run [.go [] 0, .lev 8 my3] 12 (bs 12 0xfeb) 11

def nl136 : List LOp :=
  [no1738, no1739, no1740, no1741, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na58 : SlowC :=
  ⟨(bs 52 0xbfaaaaaaebfab), np274, [1], (bs 56 0xfffbfabfaebaeb), (bs 50 0x1f7df7df7ffff), 0, (bs 50 0x2aaaaebaebaeb), nl136⟩

def np275 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy0], gs 10])

def ny78 : Key :=
  ⟨nm0, false, (bs 38 0x2fffaafeab), 130⟩

def ns761 : List Bool :=
  bs 62 0x2feffaebfafeffab

def nc236 : Cell :=
  ⟨[], 0, ns761, [.go [1] 0, .go [] 0, .go [1, 2] 2], .turn (bs 32 0xaaffbfab) (bs 48 0xfebfffaefeab) np165 [1] ns49 ns50 0 ns51 nk8⟩

def ns762 : List Bool :=
  bs 76 0xfebfffaeaefefebabab

def np276 : List Op :=
  (List.flatten [[.go [1] 3], gs 6, [.go [1] 2], gs 6])

def ns763 : List Bool :=
  bs 94 0x2feffbfbfefeffaaffbfabab

def np277 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 6, [.go [] 1, .ink 2 iy0], gs 4, [.ink 2 iy18], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc237 : Cell :=
  ⟨[1, 2], 2, ns762, np276, .turn ns763 (bs 60 0xfebfeaabbffeaab) np277 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns764 : List Bool :=
  bs 74 0x3fafffebababafeffab

def no1742 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xaaaeaabfaebaeb) 12

def no1743 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xaaaefeaabaebaeb) 12

def no1744 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xaaaefeafebaebaeb) 12

def no1745 : LOp :=
  .run [.go [] 0, .lev 6 my3] 12 (bs 10 0x3eb) 13

def nl137 : List LOp :=
  [no1742, no1743, no1744, no1745, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk82 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl137 1

def nc238 : Cell :=
  ⟨[1, 2], 2, ns764, (gs 3), .turn (bs 32 0xaaffbfab) (bs 54 0x3ffeaaaaaaabab) (List.flatten [gs 3, [.ink 1 iy1], gs 5]) [1] (bs 58 0x3ffeabfbfabfaeb) (bs 52
    0x7df7dffffdfff) 0 (bs 52 0xaaaeaaaaebaeb) nk82⟩

def ns765 : List Bool :=
  bs 64 0xbfbfebfeafebabab

def ns766 : List Bool :=
  bs 74 0x3ffffbfbfefeffbfeff

def ns767 : List Bool :=
  bs 68 0x7c07ffc07ff01ffc0

def ns768 : List Bool :=
  bs 84 0xfebbfefeffbfbfebfbfeb

def no1746 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebbfefeffbfbfffbfbfeb) 12

def no1747 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 92 0xfebaaaabfebafeaebffebab) 9

def nl138 : List LOp :=
  [no1746, no1747, no508, no509, no510, no511, no512, no513, no514, no515, no516, no517, no518, no519, no520, no521, no522, no523, no524, no525, no526, no527, no528,
    no529, no530, no531, no532, no533, no534, no535, no536, no537, no538, no539, no540, no541, no542, no543, no544, no545, no546, no547, no548, no549, no550, no551,
    no552, no553, no554, no555, no556]

def nk83 : Kind :=
  .fast nl138 nl20 (bs 80 0xbfaabfebaaabbfbffeab) 2 3 1

def nc239 : Cell :=
  ⟨[1], 0, ns765, (List.flatten [gs 4, [.go [1, 2] 2]]), .turn (bs 40 0xaaffbfabab) (bs 54 0x3fafffebabbfab) [.go [] 0, .go [1] 3, .go [] 0] [1] ns766 ns767 2 ns768 nk83⟩

def ns769 : List Bool :=
  bs 254 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaafffebaaaab

def ny79 : Key :=
  ⟨nm0, false, ns769, 150⟩

def np278 : List Op :=
  (List.flatten [[.lev 1 my3], gs 3, [.go [1] 0, .ink 2 iy1], gs 35, [.go [1, 1, 1] 0], gs 16, [.lev 27 my96], gs 4, [.go [1, 1, 0] 2, .ink 2 iy7, .go [] 0]])

def ns770 : List Bool :=
  bs 102 0x3ffefeaffaaeaefeabbfebbfff

def ns771 : List Bool :=
  bs 96 0x7c01fc01fc1f7f7f07c7ffff

def ns772 : List Bool :=
  bs 96 0xaabfaaabfebbffffaffaeaeb

def no1748 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xaabfaaabfebbffffaffaffaeb) 12

def no1749 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfeabfbfaeabfebbffeaaffaeb) 10

def no1750 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfaabfeabfbfaeabfebbffffaaffaeb) 12

def no1751 : LOp :=
  .run [.go [] 0, .ink 2 iy1] 12 (bs 100 0xbfabfaabffebfeabfeabfebab) 12

def no1752 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfabfaabffebfeabfeabfebfeb) 12

def no1753 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebfeaabaaabaabfeabfebfaabfeb) 11

def no1754 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebfeaabaaabaabfeabfebffeabfeb) 12

def no1755 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebfeaabaaabfeabfebfabfbfeabfeb) 12

def no1756 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebfeaabaaabfeabfebfbfbfbfeabfeb) 12

def no1757 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 92 0xfebfeaabaaabfeabfffbfab) 12

def no1758 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebfeaabaaabfeabfffbffeb) 12

def no1759 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebfeaabaaabfebffeaabbfeb) 12

def no1760 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebfeaabafebfabfbfeaabbfeb) 12

def no1761 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebfeaabafebfbfbfbfeaabbfeb) 12

def no1762 : LOp :=
  .run [.go [] 0, .ink 1 iy76] 12 (bs 64 0xfebfeaabafffbfab) 12

def no1763 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebfeaabafffbffeb) 12

def no1764 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebfefeabfeaabbfeb) 12

def no1765 : LOp :=
  .run [.go [] 0, .ink 1 iy115] 12 (bs 30 0x3ffebfab) 12

def nl139 : List LOp :=
  [no1748, no1749, no1750, no1751, no1752, no1753, no1754, no1755, no1756, no1757, no1758, no1759, no1760, no1761, no1762, no1763, no1764, no1765, no1680, no1681, no1682,
    no1683, no1684, no1685, no1686, no1687, no1688, no1689, no1690, no1691, no1692, no1693, no1694, no1695, no1696, no786, no787, no788, no21]

def na59 : SlowC :=
  ⟨ns769, np278, [1], ns770, ns771, 0, ns772, nl139⟩

def ns773 : List Bool :=
  bs 234 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaafffeb

def ny80 : Key :=
  ⟨nm0, false, ns773, 137⟩

def ns774 : List Bool :=
  bs 374 0x2abfaffbfabababbfebaeabfefeffbfabbfebaeabfefeffaebaaffbfbfefffaffaaffaabfaaabaafffaaeaaaeabfab

def ny81 : Key :=
  ⟨nm2, false, ns774, 120⟩

def np279 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy19], gs 9, [.ink 2 iy26], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy2], gs 7, [.go [1, 1] 0, .ink 1 iy15], gs 24, [.lev 13 my97], gs 6, [.lev 4
    my3], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9, [.go [1] 0], gs 12, [.lev 12 my13], gs 5, [.ink 2 iy7, .go [] 0, .go [1, 1] 0], gs 8, [.ink 1 iy116],
    gs 7, [.ink 2 iy0], gs 9, [.ink 2 iy76], gs 8, [.ink 1 iy83], gs 3, [.go [0] 2, .ink 1 iy2], gs 5, [.go [1] 2, .go [] 0, .go [] 1, .ink 2 iy27], gs 3])

def na60 : SlowC :=
  ⟨ns774, np279, [1], (bs 36 0xffffefeff), (bs 30 0x1f01ffc0), 2, (bs 46 0x3faeffbfbfeb), nl0⟩

def np280 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy19], gs 9, [.ink 2 iy26], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy2], gs 7, [.go [1, 1] 0, .ink 1 iy15], gs 24])

def nm25 : Mark :=
  ⟨bs 40 0xaafebfeaaa, bs 44 0xaafebfeaabf, bs 42 0x2abfaffbfaa, bs 46 0x2abfaffbfabf⟩

def ns775 : List Bool :=
  bs 224 0xaafebfefeaeaeaeffaebaaffbfbfefeaeffaebafebfbfaabfaafeaab

def ny82 : Key :=
  ⟨nm25, false, ns775, 141⟩

def ns776 : List Bool :=
  bs 282 0x2feffbfbfebaafebfebbfbfebaaffbfbfeabfefeffaebaafebfefeffaeabfebfafeffab

def ns777 : List Bool :=
  bs 258 0x2feffbfbfebaafebfebbfbfebaaffbfbfeabfefeffaebaafebfefeffaebffeaab

def np281 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 18, [.lev 10 my14], gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1] 0], gs 26, [.lev 15 my6], gs 5, [.go [1, 1, 1,
    1, 1] 0], gs 32, [.lev 20 my15], gs 4, [.ink 2 iy7], gs 9, [.lev 6 my3], gs 3, [.go [1, 2, 3] 3, .lev 3 my3], gs 32, [.lev 17 my44], gs 4, [.ink 2 iy18], gs 10, [.lev
    6 my3], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc240 : Cell :=
  ⟨[], 0, ns776, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns777 np281 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns778 : List Bool :=
  bs 286 0x2feffbfbfebaafebfebbfbfebaaffbfbfeabfefeffaebaafebfefeffaebfafefefebabab

def ns779 : List Bool :=
  bs 244 0xbfbfefeffaeabfaffaefeffaeabfefeffafebfababfaaabafeffababfeaab

def np282 : List Op :=
  (List.flatten [gs 42, [.lev 22 my17, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 iy2], gs 6, [.ink 2 iy0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 iy1], gs 4, [.go [1,
    1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy15, .go [] 0, .go [] 0, .lev 2 my3], gs 29, [.lev 16 my44], gs 9, [.go [1, 2, 3] 3, .lev 6 my3], gs 32, [.lev 17 my44], gs 4,
    [.ink 2 iy18], gs 10, [.lev 6 my3], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc241 : Cell :=
  ⟨[], 0, ns778, [.go [1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0], .turn (bs 58 0x2feffaaffbfabab) ns779 np282 [1] (bs
    32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns780 : List Bool :=
  bs 284 0xbfbfefeffaeabfaffaefeffaeabfefeffaaffbfbfebaeabfaffbfbfebafebfabafeffab

def ns781 : List Bool :=
  bs 248 0xbfbfefeffaeabfaffaefeffaeabfefeffaaffbfbfebfeababfbfebaafeffab

def np283 : List Op :=
  (List.flatten [gs 5, [.ink 2 iy20, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy4, .go [] 0, .go [1, 1, 1, 1, 1] 0], gs 6, [.ink 2 iy16], gs 12, [.lev 7 my1], gs 18,
    [.lev 10 my5, .go [] 0, .go [1, 2] 2], gs 6, [.ink 1 iy111], gs 5])

def ns782 : List Bool :=
  bs 64 0xffffefeaffbfbfeb

def ns783 : List Bool :=
  bs 74 0x3faeffaaabfefeffaeb

def no1766 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeffafeabfefeffaeb) 12

def no1767 : LOp :=
  .run [.go [] 0, .ink 2 iy6] 12 (bs 60 0xfebaaaabfebaaab) 9

def nl140 : List LOp :=
  [no1766, no1767, no649, no650, no70, no71, no72, no73, no74, no75, no76, no77, no78, no79, no80, no81, no82, no83, no84, no85, no86, no87, no88, no89, no90, no91, no92,
    no93, no94, no95, no96, no97]

def nk84 : Kind :=
  .fast nl140 nl2 (bs 16 0xbfeb) 2 0 1

def nc242 : Cell :=
  ⟨[], 0, ns780, [.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns781 np283 [1] ns782 (bs 58 0x1f7c07ff1ffffc0) 2 ns783 nk84⟩

def ns784 : List Bool :=
  bs 284 0xbfbfefeffaeabfaffaefeffaeabfefeffaaffbfbfebaeabfaffbfbfebaafffeafebabab

def ns785 : List Bool :=
  bs 264 0xbfbfefeffaeabfaffaefeffaeabfefeffaaffbfbfebaeabfaffbfbfebafebfbfab

def np284 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 18, [.lev 10 my14], gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1] 0], gs 26, [.lev 15 my6], gs 5, [.go [1, 1, 1,
    1, 1] 0], gs 32, [.lev 20 my15], gs 4, [.ink 2 iy7], gs 9, [.lev 6 my3], gs 3, [.go [1, 2, 3] 3, .lev 3 my3], gs 32, [.lev 17 my44], gs 4, [.ink 2 iy18], gs 10, [.lev
    6 my3], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc243 : Cell :=
  ⟨[1], 0, ns784, (gs 5), .turn (bs 40 0xaaffbfabab) ns785 np284 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns786 : List Bool :=
  bs 228 0xbfbfefeffaeabfaffaefeffaeabfefeffaaffbfbfebaeabfaffbfbfeb

def ns787 : List Bool :=
  bs 294 0x2aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefeabbfeafebab

def ny83 : Key :=
  ⟨nm2, true, ns787, 130⟩

def no1768 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feabbfeafebfeb) 42

def no1769 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2fefebaaaafebfeb) 12

def no1770 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2fefebabfaafebfeb) 12

def no1771 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 38 0x2fefffaaab) 12

def no1772 : LOp :=
  .run [.go [] 0] 12 (bs 42 0x2fefffaafeb) 12

def no1773 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaaaaeaeaeffaaaeb) 8

def no1774 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeaaaaeaeaeffabfaeb) 12

def no1775 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeaaaaeaffaeaaaabaeb) 12

def no1776 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaffaeaaafebaeb) 12

def no1777 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaffaebfaaaebaeb) 12

def no1778 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaffaebfabfaebaeb) 12

def no1779 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faeaaaaeaffaffaaaabaebaeb) 12

def no1780 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faeaaaaeaffaffaaafebaebaeb) 12

def no1781 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x3faeaaaaeaffaffbfaaaebaebaeb) 12

def no1782 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x3faeaaaaeaffaffbfabfaebaebaeb) 12

def no1783 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x3faeaaafeafeaaffaaaabaebaebaeb) 12

def no1784 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x3faeaaafeafeaaffaaafebaebaebaeb) 12

def no1785 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x3faeaaafeafeaaffbfaaaebaebaebaeb) 12

def no1786 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x3faeaaafeafeaaffbfabfaebaebaebaeb) 12

def no1787 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x3faeaaafeafffaaffaaaabaebaebaebaeb) 12

def no1788 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faeaaafeafffaaffaaafebaebaebaebaeb) 12

def no1789 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faeaaafeafffaaffbfaaaebaebaebaebaeb) 12

def no1790 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faeaaafeafffaaffbfabfaebaebaebaebaeb) 12

def no1791 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeaafeaafeffaaffaaaabaebaebaebaebaeb) 12

def no1792 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faeaafeaafeffaaffaaafebaebaebaebaebaeb) 12

def no1793 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faeaafeaafeffaaffbfaaaebaebaebaebaebaeb) 12

def no1794 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3faeaafeaafeffaaffbfabfaebaebaebaebaebaeb) 12

def no1795 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x3faeaafeafefeffaaffaaaabaebaebaebaebaebaeb) 12

def no1796 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x3faeaafeafefeffaaffaaafebaebaebaebaebaebaeb) 12

def no1797 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x3faeaafeafefeffaaffbfaaaebaebaebaebaebaebaeb) 12

def no1798 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x3faeaafeafefeffaaffbfabfaebaebaebaebaebaebaeb) 12

def no1799 : LOp :=
  .run [.go [] 0, .lev 15 my44] 12 (bs 44 0xfebabfaaaab) 12

def no1800 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfebabfaaafeb) 12

def no1801 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfebabfbfaaaeb) 12

def no1802 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebabfbfabfaeb) 12

def no1803 : LOp :=
  .run [.go [] 0, .lev 3 my3] 12 (bs 28 0xfffaaab) 12

def no1804 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebaaaababaaaeb) 9

def no1805 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebaaaabababfaeb) 12

def no1806 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebaaaabbfaaabaeb) 12

def no1807 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaaaabbfaafebaeb) 12

def no1808 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebafeaababaaaebaeb) 12

def no1809 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebafeaabababfaebaeb) 12

def no1810 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebafeaabbfaaabaebaeb) 12

def no1811 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebafeaabbfaafebaebaeb) 12

def no1812 : LOp :=
  .run [.go [] 0, .lev 6 my21] 12 (bs 42 0x2feaafffeab) 10

def nl141 : List LOp :=
  [no1768, no1769, no1770, no1771, no1772, no1773, no1774, no1775, no1776, no1777, no1778, no1779, no1780, no1781, no1782, no1783, no1784, no1785, no1786, no1787, no1788,
    no1789, no1790, no1791, no1792, no1793, no1794, no1795, no1796, no1797, no1798, no1799, no1800, no1801, no1802, no1803, .run [.go [] 0] 12 (bs 32 0xfffaafeb) 12,
    no1804, no1805, no1806, no1807, no1808, no1809, no1810, no1811, no1812, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19,
    no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def no1813 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x3faeafeaaaaefeffaaffaaaabaebaebaebaebaebaebaeb) 12

def nl142 : List LOp :=
  [no1768, no1769, no1770, no1771, no1772, no1773, no1774, no1775, no1776, no1777, no1778, no1779, no1780, no1781, no1782, no1783, no1784, no1785, no1786, no1787, no1788,
    no1789, no1790, no1791, no1792, no1793, no1794, no1795, no1796, no1797, no1798, no1813]

def nm26 : Mark :=
  ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩

def ny84 : Key :=
  ⟨nm26, true, (bs 44 0xfebabfaaaab), 128⟩

def ns788 : List Bool :=
  bs 86 0x2abfaffaeabfebfafeffab

def ns789 : List Bool :=
  bs 62 0x2abfaffaebffeaab

def np285 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 10, [.lev 6 my2], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc244 : Cell :=
  ⟨[], 0, ns788, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns789 np285 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns790 : List Bool :=
  bs 90 0x2abfaffaebfafefefebabab

def np286 : List Op :=
  (List.flatten [gs 9, [.go [1] 2], gs 7, [.go [1] 2], gs 8, [.lev 14 my23, .go [] 0]])

def nc245 : Cell :=
  ⟨[], 0, ns790, (List.flatten [[.go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [0] 2], gs 5]), .turn2 (bs 58 0x2feffaaffbfabab) (bs 58 0x3faaffbfabfeaab) ⟨np286, [1], (bs 34
    0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs 16 0xbfeb)⟩ nk3⟩

def ns791 : List Bool :=
  bs 88 0xaafebfebafebfabafeffab

def nc246 : Cell :=
  ⟨[], 0, ns791, [.go [] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) (bs 56 0xfefeffaafeffab) (List.flatten [gs 3, [.go [] 1], gs 3, [.go [1] 2, .ink 2 iy28,
    .lev 1 my3, .go [] 0]]) [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns792 : List Bool :=
  bs 88 0xaafebfebaafffeafebabab

def ns793 : List Bool :=
  bs 68 0xaafebfebafebfbfab

def np287 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 10, [.lev 6 my2], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc247 : Cell :=
  ⟨[1], 0, ns792, (gs 5), .turn (bs 40 0xaaffbfabab) ns793 np287 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns794 : List Bool :=
  bs 438 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebabaaaeabfafeabffeabfbffeaafebfaafefebffffafeaaaaebfeab

def ny85 : Key :=
  ⟨nm0, false, ns794, 120⟩

def np288 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy0, .go [] 0, .go [] 0, .ink 1 iy18], gs 4, [.ink 2 iy117], gs 5, [.go [1] 0, .ink 1 iy118], gs 20, [.lev 11 my1], gs 12, [.ink 2 iy58],
    gs 5, [.go [1] 0], gs 8, [.lev 8 my98], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15, .go [] 0, .go [1, 1, 1] 0], gs 6, [.go [1, 1] 0, .ink 2 iy119], gs 4, [.ink 2 iy18],
    gs 26, [.lev 14 my67, .go [] 0, .go [] 0, .ink 1 iy1], gs 7, [.go [0, 3] 2, .lev 5 my2], gs 3])

def no1814 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2feaeaaafebaeb) 12

def no1815 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feaebfaaaebaeb) 12

def no1816 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feaebfabfaebaeb) 12

def no1817 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2feaffaaaabaebaeb) 12

def no1818 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2feaffaaafebaebaeb) 12

def no1819 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feaffbfaaaebaebaeb) 12

def no1820 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaffbfabfaebaebaeb) 12

def no1821 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faeaaaffaaaabaebaebaeb) 11

def no1822 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faeaaaffaaafebaebaebaeb) 12

def no1823 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeaaaffbfaaaebaebaebaeb) 12

def no1824 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faeaaaffbfabfaebaebaebaeb) 12

def no1825 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x3faebfaaffaaaabaebaebaebaeb) 12

def no1826 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x3faebfaaffaaafebaebaebaebaeb) 12

def no1827 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x3faebfaaffbfaaaebaebaebaebaeb) 12

def no1828 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x3faebfaaffbfabfaebaebaebaebaeb) 12

def no1829 : LOp :=
  .run [.go [] 0, .lev 11 my1] 12 (bs 42 0x2feaafffeab) 10

def nl143 : List LOp :=
  [no1814, no1815, no1816, no1817, no1818, no1819, no1820, no1821, no1822, no1823, no1824, no1825, no1826, no1827, no1828, no1829, no3, no4, no5, no6, no7, no8, no9,
    no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na61 : SlowC :=
  ⟨ns794, np288, [1], (bs 56 0xfffbfbfbfeafeb), (bs 50 0x1f7dfffff07ff), 0, (bs 50 0x2feaeaaaabaeb), nl143⟩

def np289 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy0, .go [] 0, .go [] 0, .ink 1 iy18], gs 4, [.ink 2 iy117], gs 5, [.go [1] 0, .ink 1 iy118], gs 20])

def ns795 : List Bool :=
  bs 276 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeafebfeabfeaabfaeaefeab

def ny86 : Key :=
  ⟨nm2, false, ns795, 120⟩

def ns796 : List Bool :=
  bs 252 0xbfbfeabfaffaaffaeabfafeababbfeaabbfebaeaabbfebbfbfebaebfafeffab

def ns797 : List Bool :=
  bs 220 0xbfbfeabfaffaaffaeabfafeababbfeaabbfebfeaaaebabababfaaab

def np290 : List Op :=
  (List.flatten [gs 13, [.go [1] 0], gs 40, [.lev 28 my99], gs 4, [.ink 1 iy2], gs 7, [.go [1] 0, .go [1] 0], gs 5, [.ink 2 iy120], gs 3, [.ink 1 iy2], gs 9, [.go [1, 1]
    0, .lev 6 my3], gs 3, [.go [2] 2], gs 4])

def ns798 : List Bool :=
  bs 96 0xfffbfabffeabfefefeabbfeb

def ns799 : List Bool :=
  bs 90 0x1f7c7f07c1ffc7ffc07ffff

def ns800 : List Bool :=
  bs 90 0x2aafeffaaffbfbfaaeffaeb

def no1830 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3efeffaaffbfbfaaeffaeb) 13

def no1831 : LOp :=
  .run [.go [] 0, .ink 2 iy121] 12 (bs 24 0xbfaaab) 10

def nl144 : List LOp :=
  [no1830, no1831, .run [.go [] 0] 12 (bs 28 0xbfaafeb) 12, no1252]

def nk85 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl144 0

def nc248 : Cell :=
  ⟨[], 0, ns796, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns797 np290 [1] ns798 ns799 0 ns800 nk85⟩

def ns801 : List Bool :=
  bs 248 0xbfbfeabfaffaaffaeabfafeababbfeaabbfebfeaaaebababaabfefefebabab

def ns802 : List Bool :=
  bs 232 0xbfbfeabfaffaaffaeabfafeababbfeaabbfebfeaaaebbfbfaaabffebab

def np291 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy10], gs 8, [.ink 2 iy11], gs 6, [.go [1] 0, .ink 1 iy122], gs 5, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy16], gs 3, [.ink
    1 iy1], gs 5, [.ink 1 iy0], gs 8, [.ink 2 iy15, .go [] 0, .go [] 0, .go [1, 2] 2, .go [] 0, .go [] 0, .ink 1 iy0], gs 7, [.ink 2 iy0], gs 7, [.ink 2 iy0], gs 6, [.ink
    2 iy0, .go [] 0, .go [] 0, .ink 1 iy18], gs 7, [.ink 1 iy58], gs 5])

def nc249 : Cell :=
  ⟨[1, 1], 0, ns801, (gs 6), .turn (bs 40 0xaaffbfabab) ns802 np291 [1] (bs 58 0x3ffeabfbfabfaeb) (bs 52 0x7df7dffffdfff) 0 (bs 52 0xaaaeaaaaebaeb) nk82⟩

def ns803 : List Bool :=
  bs 246 0x2feffaafebfeabfebaafebfaaeaeffaaaeffaffaaabaeaeaeaaffabafeffab

def ns804 : List Bool :=
  bs 102 0x2feffbfbfeabfefeffaaffbfab

def ns805 : List Bool :=
  bs 188 0xbfbfeabfaffaaffaeabfafeabfebabfaafebfebfaafebab

def np292 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .ink 1 iy2], gs 3, [.go [1] 0], gs 12, [.lev 9 my6], gs 5, [.go [1, 1] 0, .ink 1 iy16, .go [] 0, .go [] 0, .go [1] 0, .ink 1 iy1,
    .go [] 0, .go [1, 2] 2], gs 22, [.lev 13 my13], gs 6, [.lev 4 my3], gs 4, [.ink 2 iy7], gs 9])

def nc250 : Cell :=
  ⟨[1, 1], 0, ns803, (List.flatten [gs 8, [.go [1] 0], gs 3]), .turn ns804 ns805 np292 [1] ns331 ns332 1 ns333 nk39⟩

def ns806 : List Bool :=
  bs 254 0x2feffaafebfeabfebaafebfaaeaeffaaaeffaebaaaeffaefeffaebfeafebabab

def ns807 : List Bool :=
  bs 226 0x2feffaafebfeabfebaafebfaaeaeffaaaeffaffaaabaeaeaeaaffbfab

def np293 : List Op :=
  (List.flatten [gs 4, [.go [1] 0], gs 10, [.ink 1 iy123], gs 4, [.ink 1 iy2], gs 7, [.go [1] 0, .go [1] 0], gs 5, [.ink 2 iy120], gs 3, [.ink 1 iy2], gs 9, [.go [1, 1]
    0, .lev 6 my3], gs 3, [.go [2] 2], gs 4])

def nc251 : Cell :=
  ⟨[1], 0, ns806, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns807 np293 [1] ns798 ns799 0 ns800 nk85⟩

def ns808 : List Bool :=
  bs 214 0x2feffaafebfeabfebaafebfaaeaeffaaaeffaebaaaeffaefeffaeb

def nl145 : List LOp :=
  [no1680, no1681, no1682, no1683, no1684, no1685, no1686, no1687, no1688, no1689, no1690, no1691, no1692, no1693, no1694, no1695, no1696, no786, no787, no788, no21]

def no1832 : LOp :=
  .run [.go [] 0, .ink 2 iy18] 12 (bs 56 0xfebaaafebaaaab) 12

def nl146 : List LOp :=
  [no1680, no1681, no1682, no1683, no1684, no1685, no1686, no1687, no1688, no1689, no1690, no1691, no1692, no1693, no1694, no1695, no1832]

def ny87 : Key :=
  ⟨nm0, true, (bs 36 0xfebaaafeb), 133⟩

def ns809 : List Bool :=
  bs 144 0xaaaeffaebbfbfebaefeffaeabfebfafeffab

def ns810 : List Bool :=
  bs 120 0xaaaeffaebbfbfebaefeffaebffeaab

def np294 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 1] 0, .lev 6 my3], gs 25, [.go [] 2, .lev 14 my84, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc252 : Cell :=
  ⟨[], 0, ns809, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns810 np294 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns811 : List Bool :=
  bs 148 0xaaaeffaebbfbfebaefeffaebfafefefebabab

def ns812 : List Bool :=
  bs 110 0x2afebabfbfaaaeaabaebfabfeaab

def np295 : List Op :=
  (List.flatten [gs 18, [.lev 10 my31, .go [] 0, .go [] 0, .ink 1 iy1, .go [] 0, .go [] 0, .go [2] 2, .ink 1 iy1], gs 4, [.ink 1 iy1, .go [] 0, .go [] 0]])

def ns813 : List Bool :=
  bs 68 0xfffaaffffeabfaaff

def ns814 : List Bool :=
  bs 62 0x1f1fff7ffc001fff

def ns815 : List Bool :=
  bs 70 0x3ffefebabaaaeabfeb

def no1833 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 52 0xfffbfaeaeafeb) 12

def no1834 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfffbfaefeaaaeb) 12

def no1835 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfffbfaefeabfaeb) 12

def no1836 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbffeaabbfeaeaabaeb) 11

def no1837 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbffeaabbfeaeafebaeb) 12

def no1838 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbffeaabbfefeaaaebaeb) 12

def no1839 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbffeaabbfefeabfaebaeb) 12

def no1840 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffeafebafeaeaabaebaeb) 12

def no1841 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffeafebafeaeafebaebaeb) 12

def no1842 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffeafebafefeaaaebaebaeb) 12

def no1843 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbffeafebafefeabfaebaebaeb) 12

def no1844 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbffeafebfefeaeaabaebaebaeb) 12

def no1845 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbffeafebfefeaeafebaebaebaeb) 12

def no1846 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbffeafebfefefeaaaebaebaebaeb) 12

def no1847 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbffeafebfefefeabfaebaebaebaeb) 12

def no1848 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaaaafebfefeaeaabaebaebaebaeb) 11

def no1849 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaaaaafebfefeaeafebaebaebaebaeb) 12

def no1850 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebaaaaafebfefefeaaaebaebaebaebaeb) 12

def no1851 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaaaaafebfefefeabfaebaebaebaebaeb) 12

def no1852 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaabfaafebfefeaeaabaebaebaebaebaeb) 12

def no1853 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaabfaafebfefeaeafebaebaebaebaebaeb) 12

def no1854 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaabfaafebfefefeaaaebaebaebaebaebaeb) 12

def no1855 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaabfaafebfefefeabfaebaebaebaebaebaeb) 12

def no1856 : LOp :=
  .run [.go [] 0, .lev 13 my100] 12 (bs 32 0xfebfeaab) 12

def nl147 : List LOp :=
  [no1833, no1834, no1835, no1836, no1837, no1838, no1839, no1840, no1841, no1842, no1843, no1844, no1845, no1846, no1847, no1848, no1849, no1850, no1851, no1852, no1853,
    no1854, no1855, no1856, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476,
    no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk86 : Kind :=
  .fast nl147 nl10 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def nc253 : Cell :=
  ⟨[], 0, ns811, (List.flatten [[.go [1, 1, 1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns812 np295 [1] ns813 ns814 1 ns815 nk86⟩

def ns816 : List Bool :=
  bs 146 0x2aabbfebaefeffaebbfbfebafebfabafeffab

def ns817 : List Bool :=
  bs 110 0x2afebabfaaafeaaaeaebaafeffab

def np296 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy28], gs 4, [.lev 3 my3], gs 4, [.lev 3 my3], gs 7, [.go [] 2, .lev 5 my2, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc254 : Cell :=
  ⟨[], 0, ns816, [.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns817 np296 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns818 : List Bool :=
  bs 146 0x2aabbfebaefeffaebbfbfebaafffeafebabab

def ns819 : List Bool :=
  bs 126 0x2aabbfebaefeffaebbfbfebafebfbfab

def np297 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1] 0, .ink 1 iy7], gs 25, [.go [] 2, .lev 14 my84, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc255 : Cell :=
  ⟨[1], 0, ns818, (gs 5), .turn (bs 40 0xaaffbfabab) ns819 np297 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns820 : List Bool :=
  bs 90 0x2aabbfebaefeffaebbfbfeb

def np298 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7, .go [] 0, .go [] 1], gs 7])

def na62 : SlowC :=
  ⟨(bs 38 0x2fffaafeab), np298, [1], (bs 56 0xfffbfabfaebaeb), (bs 50 0x1f7df7df7ffff), 0, (bs 50 0x2aaaaebaebaeb), nl136⟩

def no1857 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeaaaaebaebaebaeb) 11

def nl148 : List LOp :=
  [no1738, no1739, no1740, no1857]

def ny88 : Key :=
  ⟨nm0, true, (bs 12 0xfeb), 120⟩

def ns821 : List Bool :=
  bs 76 0xbfabbfebaebfafeffab

def ns822 : List Bool :=
  bs 78 0x2ffffffaafeabfaebaeb

def ns823 : List Bool :=
  bs 94 0x1f7df7df7ffdfff01fc7ffc0

def ns824 : List Bool :=
  bs 134 0x3faeaaaaeaeffaaffbfeaabaaaebaebaeb

def no1858 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x3faeaaaaeaeffaaffbfeaababfaebaebaeb) 12

def no1859 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x3faeaaaaeaeffaaffbfeabfaaabaebaebaeb) 12

def no1860 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faeaaaaeaeffaaffbfeabfaafebaebaebaeb) 12

def no1861 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeaaaaeaeffafebfbfeaabaaaebaebaebaeb) 12

def no1862 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faeaaaaeaeffafebfbfeaababfaebaebaebaeb) 12

def no1863 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faeaaaaeaeffafebfbfeabfaaabaebaebaebaeb) 12

def no1864 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3faeaaaaeaeffafebfbfeabfaafebaebaebaebaeb) 12

def no1865 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x3faeaaaaeaeffafffbfbfeaabaaaebaebaebaebaeb) 12

def no1866 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x3faeaaaaeaeffafffbfbfeaababfaebaebaebaebaeb) 12

def no1867 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x3faeaaaaeaeffafffbfbfeabfaaabaebaebaebaebaeb) 12

def no1868 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x3faeaaaaeaeffafffbfbfeabfaafebaebaebaebaebaeb) 12

def no1869 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x3faebfaaaffaeafeffbfbfeaabaaaebaebaebaebaebaeb) 12

def no1870 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x3faebfaaaffaeafeffbfbfeaababfaebaebaebaebaebaeb) 12

def no1871 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x3faebfaaaffaeafeffbfbfeabfaaabaebaebaebaebaebaeb) 12

def no1872 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x3faebfaaaffaeafeffbfbfeabfaafebaebaebaebaebaebaeb) 12

def no1873 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x3faebfaaaffaefefeffbfbfeaabaaaebaebaebaebaebaebaeb) 12

def no1874 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x3faebfaaaffaefefeffbfbfeaababfaebaebaebaebaebaebaeb) 12

def no1875 : LOp :=
  .run [.go [] 0] 12 (bs 206 0x3faebfaaaffaefefeffbfbfeabfaaabaebaebaebaebaebaebaeb) 12

def no1876 : LOp :=
  .run [.go [] 0] 12 (bs 210 0x3faebfaaaffaefefeffbfbfeabfaafebaebaebaebaebaebaebaeb) 12

def no1877 : LOp :=
  .run [.go [] 0, .lev 16 my30] 12 (bs 60 0xfebfefefeababab) 12

def nl149 : List LOp :=
  [no1858, no1859, no1860, no1861, no1862, no1863, no1864, no1865, no1866, no1867, no1868, no1869, no1870, no1871, no1872, no1873, no1874, no1875, no1876, no1877, no1318,
    no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333, no1334, no1335, no1336, no1337, no1338,
    no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470,
    no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk87 : Kind :=
  .fast nl149 nl10 (bs 60 0xbfaabfebaaabfeb) 4 6 2

def nc256 : Cell :=
  ⟨[], 0, ns821, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) (bs 48 0xbffebabfaaab) (gs 9) [2, 3, 3] ns822 ns823 5 ns824 nk87⟩

def ns825 : List Bool :=
  bs 76 0xbffebaabfefefebabab

def ns826 : List Bool :=
  bs 82 0x3ffffaaffbfaaabffebab

def np299 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy10], gs 4, [.go [] 1], gs 7])

def ns827 : List Bool :=
  bs 108 0xfffbfbffeabfaffbfabababbfeb

def ns828 : List Bool :=
  bs 102 0x1f7c7f7f7f07ff01f7ffc007ff

def ns829 : List Bool :=
  bs 91 0x3ef8fefefe0ffe03efff8fe

def ns830 : List Bool :=
  bs 90 0x2ffaafebfefeaeaeaeffaeb

def no1878 : LOp :=
  .far 0 (bs 83 0x3ef8fefefe0ffe03efff8) [1] (bs 90 0x2ffaafebfefeaeaeaeffaeb)

def nl150 : List LOp :=
  [no1878]

def nk88 : Kind :=
  .fast [] nl150 (bs 90 0x2ffaafebfefeaeaeaeffaeb) 0 0 1

def nc257 : Cell :=
  ⟨[1], 0, ns825, (List.flatten [gs 3, [.go [2, 3] 2, .go [] 0, .go [] 0]]), .turn2 (bs 40 0xaaffbfabab) ns826 ⟨np299, [1], ns827, ns828, 0, ns829, [0], ns830⟩ nk88⟩

def ns831 : List Bool :=
  bs 74 0x2fffaeaaffabafeffab

def ns832 : List Bool :=
  bs 128 0xffffebfafffbfbfeabfefeffaaffbfab

def ns833 : List Bool :=
  bs 123 0x7f07ff1fff01ffc7ffc07ff001f07c0

def ns834 : List Bool :=
  bs 148 0xbfaabfebaabffeffbfbfeabfefeffaaffbfab

def ns835 : List Bool :=
  bs 152 0xbfaabfebabfaafeffbfbfeabfefeffaaffbfab

def ns836 : List Bool :=
  bs 156 0xbfaabfebabfafefeffbfbfeabfefeffaaffbfab

def ns837 : List Bool :=
  bs 160 0xbfaabfffaabfaaefeffbfbfeabfefeffaaffbfab

def no1879 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feaafffeaafefeb) 12

def no1880 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2feaafffeafefeaeb) 12

def no1881 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2feaafffeafefffaeb) 12

def no1882 : LOp :=
  .far 0 (bs 63 0x3ef8fe0ffefe0f80) [4] (bs 94 0x2feaaffaeaaaeaefeaeffaeb)

def no1883 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl151 : List LOp :=
  [no1879, no1880, no1881, no1882, no1883]

def nk89 : Kind :=
  .fast nl151 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc258 : Cell :=
  ⟨[1], 0, ns831, (List.flatten [[.go [] 0, .go [] 0, .go [2, 3] 2], gs 5]), .cross ns832 [1] ns833 (.go 4) ns834 [.q 14 ns835 14, .q 14 ns836 14, .q 14 ns837 14] 1000 0
    ns804 (bs 58 0x2feaafffeaafeab) nk89⟩

def ns838 : List Bool :=
  bs 78 0x2feaeffaebfeafebabab

def ns839 : List Bool :=
  bs 76 0x7c7f07dfff01fc7ffc0

def ns840 : List Bool :=
  bs 116 0xfebaaaababbfeabfeffaafeabbfeb

def no1884 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaababbfebfafeffaafeabbfeb) 12

def no1885 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaaababbfebffefeffaafeabbfeb) 12

def no1886 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebafeaabfebabfbfefeffaafeabbfeb) 12

def no1887 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebafeaabfebbfbfbfefeffaafeabbfeb) 12

def no1888 : LOp :=
  .run [.go [] 0, .ink 1 iy43] 12 (bs 60 0xfebfefefeababab) 12

def nl152 : List LOp :=
  [no1884, no1885, no1886, no1887, no1888, no1318, no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333,
    no1334, no1335, no1336, no1337, no1338, no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465,
    no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488,
    no489]

def nk90 : Kind :=
  .fast nl152 nl10 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def nc259 : Cell :=
  ⟨[1], 0, ns838, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) (bs 54 0x2fffaeaaffbfab) (gs 3) [2, 3, 3] (bs 60 0xbfffffeabfaaeff) ns839 5 ns840 nk90⟩

def np300 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 2 iy1], gs 35, [.go [1, 1, 1] 0], gs 16, [.lev 27 my96], gs 4, [.go [1, 1, 0] 2, .ink 2 iy7, .go [] 0]])

def na63 : SlowC :=
  ⟨ns773, np300, [1], ns770, ns771, 0, ns772, nl139⟩

def np301 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 2 iy1], gs 35, [.go [1, 1, 1] 0], gs 16])

def nm27 : Mark :=
  ⟨bs 124 0xaaffbfabababbfeabfefeaefebfeaaa, bs 128 0xaaffbfabababbfeabfefeaefebfeaabf, bs 126 0x2abfefeaeaeaeffaaffbfabbfaffbfaa, bs 130
    0x2abfefeaeaeaeffaaffbfabbfaffbfabf⟩

def ns841 : List Bool :=
  bs 128 0xaaffaaffaefffaebfabbfffaeaaafeab

def ny89 : Key :=
  ⟨nm27, false, ns841, 120⟩

def np302 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9, [.go [1] 0], gs 12, [.lev 12 my13], gs 5, [.ink 2 iy7, .go [] 0, .go [1, 1]
    0], gs 8, [.ink 1 iy116], gs 7, [.ink 2 iy0], gs 9, [.ink 2 iy76], gs 8, [.ink 1 iy83], gs 3, [.go [0] 2, .ink 1 iy2], gs 5, [.go [1] 2, .go [] 0, .go [] 1, .ink 2
    iy27], gs 3])

def na64 : SlowC :=
  ⟨ns775, np302, [1], (bs 36 0xffffefeff), (bs 30 0x1f01ffc0), 2, (bs 46 0x3faeffbfbfeb), nl0⟩

def ns842 : List Bool :=
  bs 210 0x2abfaffbfabababbfebaeabfefeffbfabbfebaebfafefffaafeab

def ny90 : Key :=
  ⟨nm0, false, ns842, 130⟩

def ns843 : List Bool :=
  bs 64 0xaafebfebfafeffab

def np303 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc260 : Cell :=
  ⟨[], 0, ns843, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 40 0xaaffffeaab) np303 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns844 : List Bool :=
  bs 68 0xaafffafefefebabab

def np304 : List Op :=
  (List.flatten [gs 5, [.go [] 1, .go [] 0, .go [] 0, .ink 2 iy19], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc261 : Cell :=
  ⟨[], 0, ns844, (List.flatten [[.go [1, 0] 2], gs 5, [.go [1] 2, .go [] 0, .go [] 0]]), .turn (bs 58 0x2feffaaffbfabab) (bs 52 0xfffaabfbffeab) np304 [1] (bs 26
    0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns845 : List Bool :=
  bs 66 0x2abffebfabafeffab

def nc262 : Cell :=
  ⟨[], 0, ns845, [.go [] 0, .go [] 0, .go [1, 0] 2], .turn (bs 32 0xaaffbfab) (bs 44 0xfebfaafebab) [.go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0] [1] (bs 26 0x3ffeabf) (bs
    20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns846 : List Bool :=
  bs 66 0x2abfafffeafebabab

def np305 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy7], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc263 : Cell :=
  ⟨[1], 0, ns846, (gs 5), .turn (bs 40 0xaaffbfabab) (bs 46 0x2abffebfbfab) np305 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def nl153 : List LOp :=
  [no1800, no1801, no1802, no1803, .run [.go [] 0] 12 (bs 32 0xfffaafeb) 12, no1804, no1805, no1806, no1807, no1808, no1809, no1810, no1811, no1812, no3, no4, no5, no6,
    no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def no1889 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfffaaabaaaabaeb) 12

def nl154 : List LOp :=
  [no1800, no1801, no1802, no1889]

def ny91 : Key :=
  ⟨nm0, true, (bs 28 0xfffaaab), 149⟩

def ns847 : List Bool :=
  bs 72 0xbfbfeabfebfafeffab

def np306 : List Op :=
  (List.flatten [gs 9, [.go [1, 2] 2, .lev 6 my3, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 2 iy15, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.go [1] 3], gs 15])

def nc264 : Cell :=
  ⟨[], 0, ns847, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 48 0xbfbfebffeaab) np306 [1] ns49 ns50 0 ns51 nk8⟩

def ns848 : List Bool :=
  bs 76 0xbfbfebfafefefebabab

def ns849 : List Bool :=
  bs 64 0xfffaaaaffbffeaab

def np307 : List Op :=
  (List.flatten [gs 9, [.go [] 1, .lev 6 my3], gs 13])

def nc265 : Cell :=
  ⟨[], 0, ns848, (List.flatten [[.go [1, 2] 2], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns849 np307 [1] ns466 ns467 0 ns468 nk54⟩

def ns850 : List Bool :=
  bs 74 0x2feffafebfabafeffab

def ns851 : List Bool :=
  bs 64 0xfebfeafffefeffab

def np308 : List Op :=
  (List.flatten [[.go [] 0, .go [] 1], gs 6, [.ink 2 iy16], gs 11, [.go [] 1, .lev 7 my1], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc266 : Cell :=
  ⟨[], 0, ns850, [.go [] 0, .go [] 0, .go [1, 2] 2], .turn (bs 32 0xaaffbfab) ns851 np308 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns852 : List Bool :=
  bs 74 0x2feffaafffeafebabab

def np309 : List Op :=
  (List.flatten [gs 3, [.go [1, 2] 2, .ink 1 iy7, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 2 iy15, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.go [1] 3], gs 15])

def nc267 : Cell :=
  ⟨[1], 0, ns852, (gs 5), .turn (bs 40 0xaaffbfabab) (bs 54 0x2feffafebfbfab) np309 [1] ns49 ns50 0 ns51 nk8⟩

def np310 : List Op :=
  (List.flatten [gs 12, [.ink 2 iy58], gs 5, [.go [1] 0], gs 8, [.lev 8 my98], gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15, .go [] 0, .go [1, 1, 1] 0], gs 6, [.go [1, 1] 0,
    .ink 2 iy119], gs 4, [.ink 2 iy18], gs 26, [.lev 14 my67, .go [] 0, .go [] 0, .ink 1 iy1], gs 7, [.go [0, 3] 2, .lev 5 my2], gs 3])

def na65 : SlowC :=
  ⟨ns795, np310, [1], (bs 56 0xfffbfbfbfeafeb), (bs 50 0x1f7dfffff07ff), 0, (bs 50 0x2feaeaaaabaeb), nl143⟩

def np311 : List Op :=
  (List.flatten [gs 12, [.ink 2 iy58], gs 5, [.go [1] 0], gs 8])

def nm28 : Mark :=
  ⟨bs 70 0x2abfefefebfafeabaa, bs 74 0x2abfefefebfafeababf, bs 72 0xaaffbfbfafebfafeaa, bs 76 0xaaffbfbfafebfafeabf⟩

def ns853 : List Bool :=
  bs 196 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaffffeaabab

def ny92 : Key :=
  ⟨nm28, false, ns853, 120⟩

def ns854 : List Bool :=
  bs 116 0xaaffaaffbfbfebaeabfebfafeffab

def ns855 : List Bool :=
  bs 92 0xaaffaaffbfbfebaebffeaab

def np312 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1] 0], gs 26, [.lev 15 my6], gs 5])

def ns856 : List Bool :=
  bs 62 0x1f7df7ffdfdf001f

def ns857 : List Bool :=
  bs 70 0x2fffbfebabaaaebaeb

def no1890 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2fffbfebababfaebaeb) 12

def no1891 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2fffbfebbfaaabaebaeb) 12

def no1892 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2fffbfebbfaafebaebaeb) 12

def no1893 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2feaaffaeafebababaaaebaebaeb) 9

def no1894 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2feaaffaeafebabababfaebaebaeb) 12

def no1895 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2feaaffaeafebabbfaaabaebaebaeb) 12

def no1896 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feaaffaeafebabbfaafebaebaebaeb) 12

def no1897 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feaafffeafeffababaaaebaebaebaeb) 12

def no1898 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feaafffeafeffabababfaebaebaebaeb) 12

def no1899 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feaafffeafeffabbfaaabaebaebaebaeb) 12

def no1900 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x2feaafffeafeffabbfaafebaebaebaebaeb) 12

def no1901 : LOp :=
  .run [.go [] 0] 12 (bs 142 0x2feafeaaaaaaebfababaaaebaebaebaebaeb) 12

def no1902 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x2feafeaaaaaaebfabababfaebaebaebaebaeb) 12

def no1903 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x2feafeaaaaaaebfabbfaaabaebaebaebaebaeb) 12

def no1904 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x2feafeaaaaaaebfabbfaafebaebaebaebaebaeb) 12

def no1905 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x2feafeaaaaaaffbfababaaaebaebaebaebaebaeb) 12

def no1906 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x2feafeaaaaaaffbfabababfaebaebaebaebaebaeb) 12

def no1907 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x2feafeaaaaaaffbfabbfaaabaebaebaebaebaebaeb) 12

def no1908 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x2feafeaaaaaaffbfabbfaafebaebaebaebaebaebaeb) 12

def no1909 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x2feafeaaabfaaffbfababaaaebaebaebaebaebaebaeb) 12

def no1910 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x2feafeaaabfaaffbfabababfaebaebaebaebaebaebaeb) 12

def no1911 : LOp :=
  .run [.go [] 0] 12 (bs 182 0x2feafeaaabfaaffbfabbfaaabaebaebaebaebaebaebaeb) 12

def no1912 : LOp :=
  .run [.go [] 0] 12 (bs 186 0x2feafeaaabfaaffbfabbfaafebaebaebaebaebaebaebaeb) 12

def no1913 : LOp :=
  .run [.go [] 0, .lev 16 my101] 12 (bs 46 0x2feafeafeaab) 12

def nl155 : List LOp :=
  [no1890, no1891, no1892, no1893, no1894, no1895, no1896, no1897, no1898, no1899, no1900, no1901, no1902, no1903, no1904, no1905, no1906, no1907, no1908, no1909, no1910,
    no1911, no1912, no1913, no90, no91, no92, no93, no94, no95, no96, no97]

def nk91 : Kind :=
  .fast nl155 nl2 (bs 16 0xbfeb) 2 0 1

def nc268 : Cell :=
  ⟨[], 0, ns854, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns855 np312 [1, 3] (bs 60 0xfefeffffeabfaeb) ns856 1 ns857 nk91⟩

def ns858 : List Bool :=
  bs 120 0xaaffaaffbfbfebaebfafefefebabab

def ns859 : List Bool :=
  bs 90 0x2abfebfafeaeafffbffeaab

def np313 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 5, [.go [1] 1], gs 31])

def ns860 : List Bool :=
  bs 224 0xfebfbfafffafebfbfbfefeaefeabfaebaebaebaebaebaebaebaebaeb

def ns861 : List Bool :=
  bs 218 0x1f7df7df7df7df7df7df7df7df7df7ffdfc1ffc07ff07dfffc007ff

def ns862 : List Bool :=
  bs 207 0x3efbefbefbefbefbefbefbefbefbefffbf83ff80ffe0fbfff8fe

def ns863 : List Bool :=
  bs 206 0x2ffaabfaaefeffbfababaaaebaebaebaebaebaebaebaebaebaeb

def no1914 : LOp :=
  .run [.go [] 0] 12 (bs 210 0x2ffaabfaaefeffbfabababfaebaebaebaebaebaebaebaebaebaeb) 12

def no1915 : LOp :=
  .run [.go [] 0] 12 (bs 214 0x2ffaabfaaefeffbfabbfaaabaebaebaebaebaebaebaebaebaebaeb) 12

def no1916 : LOp :=
  .run [.go [] 0] 12 (bs 218 0x2ffaabfaaefeffbfabbfaafebaebaebaebaebaebaebaebaebaebaeb) 12

def no1917 : LOp :=
  .run [.go [] 0, .lev 22 my15] 12 (bs 40 0xbfeaafefeb) 12

def no1918 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xbfeafefeaeb) 12

def no1919 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xbfeafefffaeb) 12

def no1920 : LOp :=
  .far 0 (bs 41 0xfbe3f83ff8) [1] (bs 48 0xbfefeaeffaeb)

def nl156 : List LOp :=
  [no1914, no1915, no1916, no1917, no1918, no1919, no1920]

def nl157 : List LOp :=
  [no1920]

def nk92 : Kind :=
  .fast nl156 nl157 (bs 48 0xbfefeaeffaeb) 1 0 1

def nc269 : Cell :=
  ⟨[], 0, ns858, (List.flatten [[.go [1, 1] 0], gs 8]), .turn2 (bs 58 0x2feffaaffbfabab) ns859 ⟨np313, [1], ns860, ns861, 0, ns862, [0], ns863⟩ nk92⟩

def ns864 : List Bool :=
  bs 118 0x2abfeabfefeffaebafebfabafeffab

def ns865 : List Bool :=
  bs 90 0x2abfebfafeaeafefefeffab

def np314 : List Op :=
  (List.flatten [gs 7, [.go [1] 0, .ink 2 iy16], gs 3, [.ink 1 iy1], gs 8, [.lev 5 my2], gs 5, [.go [1] 2, .lev 4 my2, .go [] 0]])

def nc270 : Cell :=
  ⟨[], 0, ns864, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns865 np314 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns866 : List Bool :=
  bs 118 0x2abfeabfefeffaebaafffeafebabab

def ns867 : List Bool :=
  bs 98 0x2abfeabfefeffaebafebfbfab

def np315 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7, .go [] 0, .go [1, 1] 0], gs 26, [.lev 15 my6], gs 5])

def nc271 : Cell :=
  ⟨[1], 0, ns866, (gs 5), .turn (bs 40 0xaaffbfabab) ns867 np315 [1, 3] (bs 60 0xfefeffffeabfaeb) ns856 1 ns857 nk91⟩

def ns868 : List Bool :=
  bs 62 0x2abfeabfefeffaeb

def nl158 : List LOp :=
  [no786, no787, no788, no21]

def nl159 : List LOp :=
  [no786, no787, no789]

def nl160 : List LOp :=
  [.run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def nl161 : List LOp :=
  [.run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21, no811, no812, no813, no814, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18,
    no19, no671]

def na66 : SlowC :=
  ⟨ns841, (List.flatten [gs 4, [.go [1, 1, 0] 2, .ink 2 iy7, .go [] 0]]), [1], ns770, ns771, 0, ns772, nl139⟩

def nl162 : List LOp :=
  [no1748, no1749, no1750, no1751, no1752, no1753, no1754, no1755, no1756, no1757, no1758, no1759, no1760, no1761, no1762, no1763, no1764, no1765, no1680, no1681, no1682,
    no1683, no1684, no1685, no1686, no1687, no1688, no1689, no1690, no1691, no1692, no1693, no1694, no1695, no1832]

def ns869 : List Bool :=
  bs 438 0x2aabbfebaefeffaebbfbfebaaffaaaeffaefeffaaaeffaefeffaaffaeabfebaefeaeffaebaaffbfabababbfeabfefeaefebfebfafeffab

def ns870 : List Bool :=
  bs 414 0x2aabbfebaefeffaebbfbfebaaffaaaeffaefeffaaaeffaefeffaaffaeabfebaefeaeffaebaaffbfabababbfeabfefeaeffffeaab

def np316 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 9, [.go [1] 0], gs 24, [.lev 18 my8], gs 3, [.go [1] 0], gs 3, [.ink 1 iy15, .go [] 0, .go [] 0, .lev 2 my3, .go [] 0, .go [1]
    0], gs 3, [.go [1, 1] 0], gs 27, [.go [1, 1, 1, 1, 1] 0, .lev 18 my67], gs 4, [.ink 2 iy18, .ink 1 iy5], gs 22, [.lev 13 my6], gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0],
    gs 5, [.ink 1 iy124, .go [] 0, .go [1] 0], gs 3, [.ink 1 iy0], gs 3, [.go [1, 1, 1] 0], gs 9, [.go [2] 2, .ink 1 iy125, .go [] 0, .ink 1 iy2, .go [] 0]])

def nc272 : Cell :=
  ⟨[], 0, ns869, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns870 np316 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns871 : List Bool :=
  bs 442 0x2aabbfebaefeffaebbfbfebaaffaaaeffaefeffaaaeffaefeffaaffaeabfebaefeaeffaebaaffbfabababbfeabfefeaefffafefefebabab

def ns872 : List Bool :=
  bs 412 0xaaaeffaebbfbfebaefeffaeabfeaabbfebbfbfeaabbfebbfbfeabfebaaffaebbfabbfebaeabfefeaeaffaffafefeaebbfbffeab

def np317 : List Op :=
  (List.flatten [gs 10, [.go [1, 1] 0, .ink 2 iy126, .ink 2 iy7, .ink 2 iy1, .ink 1 iy16, .ink 1 iy76, .ink 1 iy115, .ink 1 iy0, .ink 2 iy0, .ink 2 iy18]])

def nc273 : Cell :=
  ⟨[], 0, ns871, (List.flatten [[.go [1, 1] 0], gs 8]), .calm (bs 58 0x2feffaaffbfabab) ns872 np317⟩

def ns873 : List Bool :=
  bs 440 0xaaaeffaebbfbfebaefeffaeabfeaabbfebbfbfeaabbfebbfbfeabfebaaffaebbfabbfebaeabfefeaeaeaeffaaffbfabbffebfabafeffab

def ns874 : List Bool :=
  bs 412 0xaaaeffaebbfbfebaefeffaeabfeaabbfebbfbfeaabbfebbfbfeabfebaaffaebbfabbfebaeabfefeaeaffaeaafeabbfffaafebab

def np318 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .ink 1 iy2], gs 8, [.go [1] 0], gs 3, [.go [1] 0], gs 5, [.ink 1 iy54], gs 3, [.go [1] 0, .ink 1 iy7, .go [] 0, .go [1, 1] 0], gs 9,
    [.go [1, 1, 1, 1, 1] 0], gs 16, [.lev 15 my6], gs 22, [.lev 12 my102], gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0], gs 5, [.ink 1 iy124, .go [] 0, .go [1] 0], gs 3, [.ink
    1 iy0], gs 3, [.go [1, 1, 1] 0], gs 9, [.go [2] 2, .ink 1 iy125, .go [] 0, .ink 1 iy2, .go [] 0]])

def nc274 : Cell :=
  ⟨[], 0, ns873, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns874 np318 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns875 : List Bool :=
  bs 440 0xaaaeffaebbfbfebaefeffaeabfeaabbfebbfbfeaabbfebbfbfeabfebaaffaebbfabbfebaeabfefeaeaeaeffaaffbfabbfafffeafebabab

def ns876 : List Bool :=
  bs 420 0xaaaeffaebbfbfebaefeffaeabfeaabbfebbfbfeaabbfebbfbfeabfebaaffaebbfabbfebaeabfefeaeaeaeffaaffbfabbffebfbfab

def np319 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy7], gs 9, [.go [1] 0], gs 24, [.lev 18 my8], gs 3, [.go [1] 0], gs 3, [.ink 1 iy15, .go [] 0, .go [] 0, .lev 2 my3, .go [] 0, .go [1] 0],
    gs 3, [.go [1, 1] 0], gs 27, [.go [1, 1, 1, 1, 1] 0, .lev 18 my67], gs 4, [.ink 2 iy18, .ink 1 iy5], gs 22, [.lev 13 my6], gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0], gs
    5, [.ink 1 iy124, .go [] 0, .go [1] 0], gs 3, [.ink 1 iy0], gs 3, [.go [1, 1, 1] 0], gs 9, [.go [2] 2, .ink 1 iy125, .go [] 0, .ink 1 iy2, .go [] 0]])

def nc275 : Cell :=
  ⟨[1], 0, ns875, (gs 5), .turn (bs 40 0xaaffbfabab) ns876 np319 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns877 : List Bool :=
  bs 290 0x2aabbfebaefeffaebbfbfebaaffaaaeffaefeffaaaeffaefeffaaffaeabfebaefeaeffaeb

def np320 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9, [.go [1] 0], gs 12, [.lev 12 my13], gs 5, [.ink 2 iy7, .go [] 0, .go [1, 1] 0], gs 8, [.ink 1
    iy116], gs 7, [.ink 2 iy0], gs 9, [.ink 2 iy76], gs 8, [.ink 1 iy83], gs 3, [.go [0] 2, .ink 1 iy2], gs 5, [.go [1] 2, .go [] 0, .go [] 1, .ink 2 iy27], gs 3])

def na67 : SlowC :=
  ⟨ns842, np320, [1], (bs 36 0xffffefeff), (bs 30 0x1f01ffc0), 2, (bs 46 0x3faeffbfbfeb), nl0⟩

def np321 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9, [.go [1] 0], gs 12])

def ns878 : List Bool :=
  bs 172 0xaafebfefeaeaeaeffaebaaffbfbfefffaefeaaafeab

def ny93 : Key :=
  ⟨nm4, false, ns878, 120⟩

def nl163 : List LOp :=
  [.run [.go [] 0] 12 (bs 32 0xfffaafeb) 12, no1804, no1805, no1806, no1807, no1808, no1809, no1810, no1811, no1812, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12,
    no13, no14, no15, no16, no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def no1921 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfffaaeaababaaaebaebaeb) 10

def nl164 : List LOp :=
  [.run [.go [] 0] 12 (bs 32 0xfffaafeb) 12, no1804, no1805, no1806, no1807, no1808, no1809, no1810, no1811, no1921]

def np322 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15, .go [] 0, .go [1, 1, 1] 0], gs 6, [.go [1, 1] 0, .ink 2 iy119], gs 4, [.ink 2 iy18], gs 26, [.lev 14 my67, .go []
    0, .go [] 0, .ink 1 iy1], gs 7, [.go [0, 3] 2, .lev 5 my2], gs 3])

def na68 : SlowC :=
  ⟨ns853, np322, [1], (bs 56 0xfffbfbfbfeafeb), (bs 50 0x1f7dfffff07ff), 0, (bs 50 0x2feaeaaaabaeb), nl143⟩

def np323 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 7, [.ink 1 iy15, .go [] 0, .go [1, 1, 1] 0], gs 6, [.go [1, 1] 0, .ink 2 iy119], gs 4, [.ink 2 iy18], gs 26])

def ns879 : List Bool :=
  bs 74 0x2bfafebfabfaafeabab

def ny94 : Key :=
  ⟨nm11, false, ns879, 146⟩

def ns880 : List Bool :=
  bs 266 0x2aabbfebaeaababbfaffbfbfebaefeffbfbfebaaffaeabfefefebfafefebafeffab

def ns881 : List Bool :=
  bs 234 0x2aabbfebaeaababbfaffbfbfebaefeffbfbfebaaffaebfafffaeaabaaab

def np324 : List Op :=
  (List.flatten [gs 20, [.lev 11 my1], gs 6, [.lev 4 my3], gs 7, [.go [1] 0, .lev 5 my3], gs 9, [.go [1, 1] 0, .lev 6 my2], gs 34, [.lev 18 my103], gs 9, [.go [1] 0], gs
    15, [.go [] 1], gs 8, [.lev 18 my27], gs 3, [.go [] 1, .ink 1 iy10], gs 13, [.go [1] 2, .lev 8 my1, .go [] 0]])

def nc276 : Cell :=
  ⟨[], 0, ns880, [.go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0], .turn (bs 48 0xaaffaaffbfab) ns881 np324 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34
    0x2feabbfeb) nk11⟩

def ns882 : List Bool :=
  bs 270 0x2aabbfebaeaababbfaffbfbfebaefeffbfbfebaaffaeabfefefebfafffaaafebabab

def ns883 : List Bool :=
  bs 246 0x2aabbfebaeaababbfaffbfbfebaefeffbfbfebaaffaeabfefefebffebfbfab

def np325 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy7], gs 10, [.lev 6 my3], gs 17, [.go [1] 0, .lev 10 my31], gs 9, [.go [1, 1] 0, .lev 6 my2], gs 34, [.lev 18 my103], gs 9, [.go [1] 0],
    gs 15, [.go [] 1], gs 8, [.lev 18 my27], gs 3, [.go [] 1, .ink 1 iy10], gs 13, [.go [1] 2, .lev 8 my1, .go [] 0]])

def nc277 : Cell :=
  ⟨[], 0, ns882, (gs 4), .turn (bs 40 0xaaffbfabab) ns883 np325 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns884 : List Bool :=
  bs 268 0xaaaeffaebaaaeaefebfefeffaebbfbfefeffaeabfebaaffbfbfafebfafffafeffab

def ns885 : List Bool :=
  bs 240 0xaaaeffaebaaaeaefebfefeffaebbfbfefeffaeabfebafebfabbfeaabaaab

def np326 : List Op :=
  (List.flatten [gs 19, [.go [1] 0, .lev 11 my1, .go [] 0, .go [1, 1] 0, .go [1] 0], gs 3, [.ink 1 iy11], gs 10, [.lev 6 my3, .lev 1 my3], gs 34, [.lev 18 my104], gs 9,
    [.go [1] 0], gs 15, [.go [] 1], gs 8, [.lev 18 my27], gs 3, [.go [] 1, .ink 1 iy10], gs 13, [.go [1] 2, .lev 8 my1, .go [] 0]])

def nc278 : Cell :=
  ⟨[], 0, ns884, [.go [1, 1] 0, .go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns885 np326 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns886 : List Bool :=
  bs 268 0xaaaeffaebaaaeaefebfefeffaebbfbfefeffaeabfebaaffbfbfafebfbffefebabab

def ns887 : List Bool :=
  bs 238 0x2aabbfebaeaababbfaffbfbfebaefeffbfbfebaaffaebfafffaebfbfebab

def np327 : List Op :=
  (List.flatten [gs 5, [.go [1, 1, 1, 1] 0, .ink 1 iy10], gs 20, [.lev 11 my1], gs 28, [.lev 15 my44], gs 3, [.ink 1 iy1], gs 8, [.lev 5 my2], gs 4, [.lev 3 my3], gs 16,
    [.lev 9 my14], gs 9, [.go [1] 0], gs 15, [.go [] 1], gs 8, [.lev 18 my27], gs 3, [.go [] 1, .ink 1 iy10], gs 13, [.go [1] 2, .lev 8 my1, .go [] 0]])

def nc279 : Cell :=
  ⟨[1], 0, ns886, (List.flatten [[.go [1] 0], gs 5]), .turn (bs 50 0x2abfaffbfabab) ns887 np327 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns888 : List Bool :=
  bs 172 0xaaaeffaebaaaeaefebfefeffaebbfbfefeffaeabfeb

def np328 : List Op :=
  (List.flatten [gs 5, [.ink 2 iy7, .go [] 0, .go [1, 1] 0], gs 8, [.ink 1 iy116], gs 7, [.ink 2 iy0], gs 9, [.ink 2 iy76], gs 8, [.ink 1 iy83], gs 3, [.go [0] 2, .ink 1
    iy2], gs 5, [.go [1] 2, .go [] 0, .go [] 1, .ink 2 iy27], gs 3])

def na69 : SlowC :=
  ⟨ns878, np328, [1], (bs 36 0xffffefeff), (bs 30 0x1f01ffc0), 2, (bs 46 0x3faeffbfbfeb), nl0⟩

def ns889 : List Bool :=
  bs 528 0xaafebfebbfbfebaeaababbfefeffaefeffbfabbfebaeabfaffaefeffbfbfefefebfebbfbfeaabbfebaefeffaebaaaeaefebfefeaeffaefeaeffaebbfbfebfafeffab

def ns890 : List Bool :=
  bs 500 0xaafebfebbfbfebaeaababbfefeffaefeffbfabbfebaeabfaffaefeffbfbfefefebfebbfbfeaabbfebaefeffaebaaaeaefebfefeaeffaefffaeaaffabfeaab

def np329 : List Op :=
  (List.flatten [gs 17, [.go [1, 1] 0], gs 12, [.lev 16 my105], gs 7, [.ink 1 iy109, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy0], gs 3, [.ink 1 iy5], gs 4,
    [.lev 3 my3], gs 7, [.go [1, 1, 1, 1] 0, .lev 5 my2], gs 4, [.ink 1 iy2], gs 5, [.go [1] 0, .ink 2 iy0, .go [] 0, .ink 1 iy5], gs 6, [.ink 2 iy1, .go [] 0, .go [1]
    0], gs 3, [.ink 1 iy10, .go [] 0, .go [1] 0], gs 6, [.ink 2 iy6], gs 7, [.ink 1 iy127], gs 5, [.go [1, 1, 1] 0, .ink 1 iy11], gs 11, [.go [0] 2, .ink 2 iy27], gs 8,
    [.go [1, 3] 2, .ink 2 iy105], gs 7, [.go [] 1, .ink 1 iy76], gs 4, [.ink 2 iy7], gs 4, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc280 : Cell :=
  ⟨[], 0, ns889, [.go [1, 1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns890 np329 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns891 : List Bool :=
  bs 528 0xaafebfebbfbfebaeaababbfefeffaefeffbfabbfebaeabfaffaefeffbfbfefefebfebbfbfeaabbfebaefeffaebaaaeaefebfefeaeffaefffaeaaffabafefefebabab

def ns892 : List Bool :=
  bs 498 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfefeaeffaebaafebfebbfbfefeffbfbfaffaefeffaaaeffaebbfbfebaefeabfebfeafebaabfffaabffebfbfefeab

def np330 : List Op :=
  (List.flatten [gs 13, [.ink 2 iy128], gs 12, [.lev 7 my13], gs 5, [.go [1, 1] 0, .ink 1 iy6], gs 24, [.lev 13 my13, .go [] 0, .go [] 0, .ink 1 iy18], gs 9, [.go [1, 1,
    1, 1] 0, .lev 6 my3], gs 7, [.ink 2 iy0], gs 7, [.ink 2 iy0], gs 4, [.ink 2 iy18], gs 5, [.ink 2 iy7], gs 8, [.ink 1 iy48], gs 3, [.ink 1 iy10], gs 6, [.ink 2 iy7,
    .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [1] 0], gs 8, [.ink 2 iy74], gs 9, [.ink 2 iy6], gs 4, [.ink 2 iy7], gs 4, [.lev 3 my3], gs 13, [.go [1] 0], gs 20, [.lev
    18 my106], gs 8, [.ink 2 iy15, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .ink 1 iy7, .go [] 0, .go [0] 2], gs 7, [.ink 2 iy46, .go [] 0]])

def nc281 : Cell :=
  ⟨[1], 0, ns891, (List.flatten [[.go [1, 1] 0], gs 8]), .turn2 (bs 58 0x2feffaaffbfabab) ns892 ⟨np330, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe),
    [0], (bs 16 0xbfeb)⟩ nk3⟩

def ns893 : List Bool :=
  bs 526 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfefeaeffaebaafebfebbfbfefeffbfbfaffaefeffaaaeffaebbfbfebaeaababbfaffbfabbfebbffebaabfeaebfabafeffab

def ns894 : List Bool :=
  bs 498 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfefeaeffaebaafebfebbfbfefeffbfbfaffaefeffaaaeffaebbfbfebaefeabfebfeafebaabfffaaababfaebfebab

def np331 : List Op :=
  (List.flatten [gs 18, [.ink 1 iy129], gs 4, [.ink 2 iy7], gs 5, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy6], gs 11, [.ink 2 iy14], gs 8, [.go [1, 1, 1, 1] 0, .ink 2
    iy15], gs 34, [.lev 18 my67], gs 5, [.ink 2 iy7], gs 5, [.ink 1 iy72, .go [] 0, .go [1] 0], gs 8, [.lev 6 my3], gs 6, [.ink 2 iy0], gs 3, [.ink 1 iy1], gs 5, [.ink 1
    iy0], gs 4, [.ink 2 iy7], gs 4, [.ink 1 iy0], gs 3, [.go [1, 1] 0, .ink 2 iy7], gs 7, [.ink 1 iy6], gs 7, [.ink 1 iy130], gs 6, [.go [1, 1, 1] 0, .ink 1 iy6], gs 7,
    [.ink 1 iy6], gs 3, [.go [0] 2, .ink 1 iy7, .go [] 0, .go [1] 2], gs 6, [.ink 1 iy34], gs 5, [.go [1] 2], gs 8, [.lev 8 my67, .go [] 0]])

def nc282 : Cell :=
  ⟨[1], 0, ns893, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn2 (bs 32 0xaaffbfab) ns894 ⟨np331, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs 16
    0xbfeb)⟩ nk3⟩

def ns895 : List Bool :=
  bs 530 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfefeaeffaebaafebfebbfbfefeffbfbfaffaefeffaaaeffaebbfbfebaeaababbfaffbfabbfebbfabbfebaefefffeafebabab

def ns896 : List Bool :=
  bs 506 0x2abfaffaefeffaebaaaeaeffbfbfebbfbfefeaeffaebaafebfebbfbfefeffbfbfaffaefeffaaaeffaebbfbfebaeaababbfaffbfabbfebbffebaabfeaebfbfab

def np332 : List Op :=
  (List.flatten [gs 5, [.go [1, 1] 0], gs 3, [.ink 1 iy131], gs 7, [.ink 1 iy109, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy0], gs 3, [.ink 1 iy5], gs 4, [.lev
    3 my3], gs 7, [.go [1, 1, 1, 1] 0, .lev 5 my2], gs 4, [.ink 1 iy2], gs 5, [.go [1] 0, .ink 2 iy0, .go [] 0, .ink 1 iy5], gs 6, [.ink 2 iy1, .go [] 0, .go [1] 0], gs
    3, [.ink 1 iy10, .go [] 0, .go [1] 0], gs 6, [.ink 2 iy6], gs 7, [.ink 1 iy127], gs 5, [.go [1, 1, 1] 0, .ink 1 iy11], gs 11, [.go [0] 2, .ink 2 iy27], gs 8, [.go [1,
    3] 2, .ink 2 iy105], gs 7, [.go [] 1, .ink 1 iy76], gs 4, [.ink 2 iy7], gs 4, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc283 : Cell :=
  ⟨[1], 0, ns895, (List.flatten [[.go [1] 0], gs 4]), .turn (bs 40 0xaaffbfabab) ns896 np332 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns897 : List Bool :=
  bs 472 0xaafebfebbfbfebaeaababbfefeffaefeffbfabbfebaeabfaffaefeffbfbfefefebfebbfbfeaabbfebaefeffaebaaaeaefebfefeaeffaefeaeffaeb

def np333 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .ink 1 iy1], gs 7, [.go [0, 3] 2, .lev 5 my2], gs 3])

def na70 : SlowC :=
  ⟨ns879, np333, [1], (bs 56 0xfffbfbfbfeafeb), (bs 50 0x1f7dfffff07ff), 0, (bs 50 0x2feaeaaaabaeb), nl143⟩

def ny95 : Key :=
  ⟨nm6, false, (bs 50 0x3ffeafeffaaab), 133⟩

def ns898 : List Bool :=
  bs 88 0xaaffaefeffbffebafeffab

def ns899 : List Bool :=
  bs 66 0x3ffeaabfaefeaebab

def ns900 : List Bool :=
  bs 68 0xfffaaafebbffffaff

def ns901 : List Bool :=
  bs 68 0x7c07dfc07ff1fdfff

def ns902 : List Bool :=
  bs 68 0xaaaeffbfbfefebfeb

def no1922 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfaebfabafefebfeb) 13

def no1923 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfaebfabfefefebfeb) 12

def no1924 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfaffaaabfefefebfeb) 12

def no1925 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfaffafeabfefefebfeb) 12

def no1926 : LOp :=
  .run [.go [] 0, .ink 1 iy132] 12 (bs 46 0x2feaafffaaab) 10

def no1927 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2feaafffaafeb) 12

def no1928 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2fffafeffaaaeb) 12

def no1929 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2fffafeffabfaeb) 12

def no1930 : LOp :=
  .far 0 (bs 51 0x3efbffffe0f80) [4] (bs 82 0x2feaaffaeaaaeaaaabaeb)

def no1931 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaaffaeaaaeaaafebaeb) 12

def no1932 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaaffaeaaaebfaaaebaeb) 12

def no1933 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaaffaeaaaebfabfaebaeb) 12

def no1934 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2feaaffaeaaaffaaaabaebaeb) 12

def no1935 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2feaaffaeaaaffaaafebaebaeb) 12

def no1936 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2feaaffaeaaaffbfaaaebaebaeb) 12

def no1937 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2feaaffaeaaaffbfabfaebaebaeb) 12

def no1938 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2feaaffaebfaaffaaaabaebaebaeb) 12

def no1939 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2feaaffaebfaaffaaafebaebaebaeb) 12

def no1940 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feaaffaebfaaffbfaaaebaebaebaeb) 12

def no1941 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feaaffaebfaaffbfabfaebaebaebaeb) 12

def no1942 : LOp :=
  .run [.go [] 0, .lev 9 my1] 12 (bs 46 0x2fffaafffeab) 12

def nl165 : List LOp :=
  [no1922, no1923, no1924, no1925, no1926, no1927, no1928, no1929, no1930, no1931, no1932, no1933, no1934, no1935, no1936, no1937, no1938, no1939, no1940, no1941, no1942]

def nk93 : Kind :=
  .fast nl165 nl26 (bs 46 0x2fffaafffeab) 1 6 2

def nc284 : Cell :=
  ⟨[], 0, ns898, [.go [1, 0] 2, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns899 [.go [] 0, .go [] 0] [2] ns900 ns901 0 ns902 nk93⟩

def ns903 : List Bool :=
  bs 90 0x3faaeaeaebfabaaafebabab

def ns904 : List Bool :=
  bs 66 0x3faaefeaaffbfabab

def ns905 : List Bool :=
  bs 66 0x3ffeabfaeffafeabf

def no1943 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfefeffaaababfaeb) 12

def no1944 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfefeffaabfaaabaeb) 12

def no1945 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfefeffaabfaafebaeb) 12

def no1946 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfefefffeaabaaaebaeb) 12

def no1947 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfefefffeaababfaebaeb) 12

def no1948 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfefefffeabfaaabaebaeb) 12

def no1949 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfefefffeabfaafebaebaeb) 12

def no1950 : LOp :=
  .run [.go [] 0, .lev 6 my2] 12 (bs 50 0x2feafebffebab) 10

def nl166 : List LOp :=
  [no1943, no1944, no1945, no1946, no1947, no1948, no1949, no1950, no658, no659, no660, no661, no662, no663, no664, no665, no666, no667, no668, no669, no670, no458,
    no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481,
    no482, no483, no484, no485, no486, no487, no488, no489]

def nk94 : Kind :=
  .fast nl166 nl10 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def nc285 : Cell :=
  ⟨[1, 0], 2, ns903, (gs 4), .turn (bs 40 0xaaffbfabab) ns904 (List.flatten [gs 3, [.go [1] 2, .ink 1 iy1, .go [] 0]]) [1] ns905 (bs 60 0x7dfff07c7f01fff) 0 (bs 60
    0xfefeffaaabaaaeb) nk94⟩

def ns906 : List Bool :=
  bs 90 0x2abfebbfbfefefffafeffab

def ns907 : List Bool :=
  bs 68 0xfeababffffefffeab

def ns908 : List Bool :=
  bs 82 0x3ffeaabfaefffffbfbfeb

def ns909 : List Bool :=
  bs 82 0x1f7c07ff1fc07ff1fdfff

def ns910 : List Bool :=
  bs 82 0x2aabbfefeffbfefeffaeb

def no1951 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3ebafeaebfbfefeffaeb) 13

def no1952 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3ebafeaffbfbfefeffaeb) 12

def no1953 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3ebfeaaaffbfbfefeffaeb) 12

def no1954 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3ebfebfaaffbfbfefeffaeb) 12

def no1955 : LOp :=
  .run [.go [] 0, .ink 2 iy133] 12 (bs 46 0x2feaafffaaab) 10

def nl167 : List LOp :=
  [no1951, no1952, no1953, no1954, no1955, no1927, no1928, no1929, no1930, no1931, no1932, no1933, no1934, no1935, no1936, no1937, no1938, no1939, no1940, no1941, no1942]

def nk95 : Kind :=
  .fast nl167 nl26 (bs 46 0x2fffaafffeab) 1 6 2

def nc286 : Cell :=
  ⟨[], 0, ns906, (List.flatten [[.go [1, 1, 0] 2], gs 3]), .turn (bs 32 0xaaffbfab) ns907 (gs 5) [2] ns908 ns909 0 ns910 nk95⟩

def ns911 : List Bool :=
  bs 90 0x2abfebbfbfeffffefebabab

def ns912 : List Bool :=
  bs 90 0x3ffeabfaaffaafeababbfeb

def ns913 : List Bool :=
  bs 84 0x7df1fdfc1f7ffc7ffdfff

def ns914 : List Bool :=
  bs 84 0xaaaeabfeabfaaeaeffaeb

def no1956 : LOp :=
  .run [.go [] 0, .ink 2 iy71] 12 (bs 10 0x3eb) 13

def nl168 : List LOp :=
  [no1956, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk96 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl168 1

def nc287 : Cell :=
  ⟨[1], 0, ns911, (List.flatten [[.go [1] 0], gs 4, [.go [1, 1, 0] 2]]), .turn (bs 50 0x2abfaffbfabab) (bs 54 0x3faaeaffaefeab) (List.flatten [gs 3, [.go [1] 3], gs 3])
    [1] ns912 ns913 0 ns914 nk96⟩

def na71 : SlowC :=
  ⟨(bs 50 0x3ffeafeffaaab), (gs 3), [1], (bs 56 0xfffbfbfbfeafeb), (bs 50 0x1f7dfffff07ff), 0, (bs 50 0x2feaeaaaabaeb), nl143⟩

def no1957 : LOp :=
  .run [.go [] 0] 12 (bs 138 0x2feaafffeabaaffaaaabaebaebaebaebaeb) 10

def nl169 : List LOp :=
  [no1814, no1815, no1816, no1817, no1818, no1819, no1820, no1821, no1822, no1823, no1824, no1825, no1826, no1827, no1828, no1957]

def ny96 : Key :=
  ⟨nm2, true, (bs 42 0x2feaafffeab), 120⟩

def ns915 : List Bool :=
  bs 116 0xaafebfebbfbfebaeabfebfafeffab

def nc288 : Cell :=
  ⟨[], 0, ns915, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns453 np160 [1] ns454 ns455 0 ns456 nk53⟩

def ns916 : List Bool :=
  bs 120 0xaafebfebbfbfebaebfafefefebabab

def ns917 : List Bool :=
  bs 82 0x2bfbfeaeaeafffbffeaab

def np334 : List Op :=
  (List.flatten [gs 9, [.go [0] 2, .lev 6 my3], gs 5, [.go [1] 2], gs 3, [.go [1] 2], gs 11])

def ns918 : List Bool :=
  bs 168 0xffffebfaafffaaffaaaeaefeabfaebaebaebaebaeb

def ns919 : List Bool :=
  bs 162 0x1f7df7df7df7df7df7ffdfdfdfff1fff01fff07c0

def ns920 : List Bool :=
  bs 194 0x2feaaffaeaaaebfbfeabfeaabababaaaebaebaebaebaebaeb

def no1958 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x2feaaffaeaaaebfbfeabfeaababababfaebaebaebaebaebaeb) 12

def no1959 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x2feaaffaeaaaebfbfeabfeaababbfaaabaebaebaebaebaebaeb) 12

def no1960 : LOp :=
  .run [.go [] 0] 12 (bs 206 0x2feaaffaeaaaebfbfeabfeaababbfaafebaebaebaebaebaebaeb) 12

def no1961 : LOp :=
  .run [.go [] 0] 12 (bs 210 0x2feaaffaeaaaffbfbfeabfeaabababaaaebaebaebaebaebaebaeb) 12

def no1962 : LOp :=
  .run [.go [] 0] 12 (bs 214 0x2feaaffaeaaaffbfbfeabfeaababababfaebaebaebaebaebaebaeb) 12

def no1963 : LOp :=
  .run [.go [] 0] 12 (bs 218 0x2feaaffaeaaaffbfbfeabfeaababbfaaabaebaebaebaebaebaebaeb) 12

def no1964 : LOp :=
  .run [.go [] 0] 12 (bs 222 0x2feaaffaeaaaffbfbfeabfeaababbfaafebaebaebaebaebaebaebaeb) 12

def no1965 : LOp :=
  .run [.go [] 0] 12 (bs 226 0x2feaaffaebfaaffbfbfeabfeaabababaaaebaebaebaebaebaebaebaeb) 12

def no1966 : LOp :=
  .run [.go [] 0] 12 (bs 230 0x2feaaffaebfaaffbfbfeabfeaababababfaebaebaebaebaebaebaebaeb) 12

def no1967 : LOp :=
  .run [.go [] 0] 12 (bs 234 0x2feaaffaebfaaffbfbfeabfeaababbfaaabaebaebaebaebaebaebaebaeb) 12

def no1968 : LOp :=
  .run [.go [] 0] 12 (bs 238 0x2feaaffaebfaaffbfbfeabfeaababbfaafebaebaebaebaebaebaebaebaeb) 12

def no1969 : LOp :=
  .run [.go [] 0, .lev 18 my107] 12 (bs 46 0x2fffaafffeab) 12

def nl170 : List LOp :=
  [no1958, no1959, no1960, no1961, no1962, no1963, no1964, no1965, no1966, no1967, no1968, no1969]

def nk97 : Kind :=
  .fast nl170 nl26 (bs 46 0x2fffaafffeab) 1 6 2

def nc289 : Cell :=
  ⟨[], 0, ns916, (List.flatten [[.go [1, 1, 1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns917 np334 [1] ns918 ns919 4 ns920 nk97⟩

def ns921 : List Bool :=
  bs 118 0x2abfaffaefeffaebafebfabafeffab

def ns922 : List Bool :=
  bs 82 0x2bfbfeaeaeafefefeffab

def np335 : List Op :=
  (List.flatten [[.go [] 0, .go [0] 2], gs 6, [.ink 2 iy16], gs 3, [.ink 1 iy1, .lev 1 my29, .go [] 0, .go [1] 2, .go [] 0, .go [1] 2, .go [] 0]])

def nc290 : Cell :=
  ⟨[], 0, ns921, [.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns922 np335 [1] (bs 60 0xfffaabfffbfbfeb) (bs 54 0x1f7c07ff7f07c0) 4 ns202 nk27⟩

def ns923 : List Bool :=
  bs 118 0x2abfaffaefeffaebaafffeafebabab

def ns924 : List Bool :=
  bs 98 0x2abfaffaefeffaebafebfbfab

def np336 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7, .go [] 0, .go [1, 1, 1, 0] 2], gs 30, [.lev 17 my44], gs 9, [.go [1] 3, .lev 6 my3], gs 15])

def nc291 : Cell :=
  ⟨[1], 0, ns923, (gs 5), .turn (bs 40 0xaaffbfabab) ns924 np336 [1] ns454 ns455 0 ns456 nk53⟩

def ns925 : List Bool :=
  bs 312 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeaabbfebaefeaaaebafeffaaaeaafeab

def ny97 : Key :=
  ⟨nm11, false, ns925, 120⟩

def np337 : List Op :=
  (List.flatten [gs 4, [.ink 2 iy7], gs 8, [.go [1] 0, .lev 6 my108], gs 4, [.go [1] 0, .ink 2 iy1], gs 35, [.go [1, 1, 1] 0], gs 16, [.lev 27 my96], gs 4, [.go [1, 1, 0]
    2, .ink 2 iy7, .go [] 0]])

def na72 : SlowC :=
  ⟨ns925, np337, [1], ns770, ns771, 0, ns772, nl139⟩

def np338 : List Op :=
  (List.flatten [gs 4, [.ink 2 iy7], gs 8, [.go [1] 0]])

def nm29 : Mark :=
  ⟨bs 56 0xaafebfeabfeaaa, bs 60 0xaafebfeabfeaabf, bs 58 0x2abfaffaaffbfaa, bs 62 0x2abfaffaaffbfabf⟩

def ns926 : List Bool :=
  bs 230 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaaffab

def ny98 : Key :=
  ⟨nm29, false, ns926, 124⟩

def ns927 : List Bool :=
  bs 104 0xbfabbfebaefeffbffebafeffab

def ns928 : List Bool :=
  bs 102 0x3ffffafeaaaababfaebaaaebab

def np339 : List Op :=
  (List.flatten [gs 6, [.ink 1 iy10], gs 10, [.lev 6 my3], gs 10, [.lev 6 my3], gs 3])

def ns929 : List Bool :=
  bs 74 0x3ffffafebfaafebffeb

def ns930 : List Bool :=
  bs 68 0x7df001f7ffc1f07c0

def ns931 : List Bool :=
  bs 100 0xbfaabfebaabfaaeabffeffaeb

def no1970 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebaabfaaebfaafeffaeb) 12

def no1971 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebaabfaaebfafefeffaeb) 12

def no1972 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 82 0x2feaaffaeaafefffafeab) 12

def no1973 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaaffaeaafefffafefeb) 12

def no1974 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaaffaeaafeffffefeaeb) 12

def no1975 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaaffaeaafeffffefffaeb) 12

def no1976 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2feaaffaffaaaebfaaaeffaeb) 12

def no1977 : LOp :=
  .run [.go [] 0, .ink 2 iy18] 12 (bs 66 0x2feaaffaffabffeab) 12

def no1978 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2feaaffaffabffefeb) 12

def no1979 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feaaffaffbfaafeaeb) 12

def no1980 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaaffaffbfaafffaeb) 12

def no1981 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feaafffebfabafeffaeb) 12

def no1982 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaafffebfabfefeffaeb) 12

def no1983 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaafffffaaabfefeffaeb) 12

def no1984 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaafffffafeabfefeffaeb) 12

def no1985 : LOp :=
  .far 0 (bs 87 0x3ef80ffe3ffe0f80fe0f80) [4] (bs 118 0x2fffaaffaeaabaeaaaeabfefeffaeb)

def no1986 : LOp :=
  .run [.go [] 0, .ink 2 iy6] 12 (bs 76 0xbffeabfebaaaebaafeb) 12

def nl171 : List LOp :=
  [no1970, no1971, no1972, no1973, no1974, no1975, no1976, no1977, no1978, no1979, no1980, no1981, no1982, no1983, no1984, no1985, no1986, no51, no52, no53, no54, no55,
    no56, no57, no58, no59, no60, no61, no62, no63, no64, no65, no66, no67, no68, no69, no70, no71, no72, no73, no74, no75, no76, no77, no78, no79, no80, no81, no82,
    no83, no84, no85, no86, no87, no88, no89, no90, no91, no92, no93, no94, no95, no96, no97]

def nk98 : Kind :=
  .fast nl171 nl2 (bs 16 0xbfeb) 3 0 1

def nc292 : Cell :=
  ⟨[], 0, ns927, [.go [1] 0, .go [] 0, .go [2, 3] 2], .turn (bs 32 0xaaffbfab) ns928 np339 [1] ns929 ns930 4 ns931 nk98⟩

def ns932 : List Bool :=
  bs 104 0xbffebaabfeaebfabaaafebabab

def ns933 : List Bool :=
  bs 80 0xbffebabfaaaaffbfabab

def np340 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy1], gs 5, [.go [2, 3] 2], gs 8, [.lev 8 my61, .go [] 0, .go [] 0, .go [] 1, .go [] 0]])

def ns934 : List Bool :=
  bs 82 0x3faabffffafffaaaeaeff

def ns935 : List Bool :=
  bs 76 0x7c7f7f7ffc007c1fc1f

def ns936 : List Bool :=
  bs 84 0xbfbfaefffbfeaababbfeb

def no1987 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebbfabaeabfbfeaababbfeb) 11

def no1988 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebbfabaebfbfbfeaababbfeb) 12

def no1989 : LOp :=
  .run [.go [] 0, .ink 1 iy31] 12 (bs 48 0xfebbffebfeab) 12

def no1990 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfebbffebfefeb) 12

def no1991 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebbffffafeaeb) 12

def no1992 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebbffffafffaeb) 12

def no1993 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebaaaeabfebbffeffaeb) 7

def no1994 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebabfaeabfebaafeffaeb) 12

def no1995 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfebabfaeabfebafefeffaeb) 12

def no1996 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 86 0x2feaafffeaaaebaafffeab) 12

def nl172 : List LOp :=
  [no1987, no1988, no1989, no1990, no1991, no1992, no1993, no1994, no1995, no1996, no888, no889, no890, no891, no892, no893, no894, no895, no896, no897, no898, no899,
    no900, no901, no902, no903, no904, no905, no906, no907, no908, no909, no910, no911, no912, no913, no914, no915, no916, no917, no918, no919, no920, no921, no922,
    no923, no924, no925, no926, no927, no928, no929, no930, no931, no932, no933, no934, no935, no936, no937, no938, no939, no940, no941, no942, no943, no944, no945,
    no946, no947, no948, no949, no950, no951, no952, no953, no954, no955, no956, no483, no484, no485, no486, no487, no488, no489]

def nk99 : Kind :=
  .fast nl172 nl10 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def nc293 : Cell :=
  ⟨[1], 0, ns932, (gs 4), .turn (bs 40 0xaaffbfabab) ns933 np340 [1] ns934 ns935 1 ns936 nk99⟩

def ns937 : List Bool :=
  bs 106 0x2feaeffaebbfbfefefffafeffab

def ns938 : List Bool :=
  bs 82 0x2fffaeaaffffffefffeab

def np341 : List Op :=
  (List.flatten [[.go [] 0, .go [2, 3] 2], gs 4, [.ink 2 iy0], gs 3, [.ink 1 iy1], gs 10, [.lev 6 my3], gs 10, [.lev 6 my3], gs 3])

def nc294 : Cell :=
  ⟨[], 0, ns937, (List.flatten [[.go [1, 1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns938 np341 [1] ns929 ns930 4 ns931 nk98⟩

def ns939 : List Bool :=
  bs 106 0x2feaeffaebbfbfeffffefebabab

def ns940 : List Bool :=
  bs 68 0xbffebaabfffaefeab

def np342 : List Op :=
  (List.flatten [[.go [] 0, .go [2, 3] 2], gs 7, [.ink 2 iy15], gs 3, [.ink 1 iy1], gs 5, [.ink 1 iy0], gs 3])

def nc295 : Cell :=
  ⟨[1], 0, ns939, (List.flatten [[.go [1] 0], gs 4, [.go [1, 1] 0]]), .turn (bs 50 0x2abfaffbfabab) ns940 np342 [1] ns221 ns222 4 ns223 nk29⟩

def ns941 : List Bool :=
  bs 270 0x2abfebbfbfeabfeabfebaefeffaaffaeabfebaefeffaebaaffbfbfebaeafffaaabab

def ny99 : Key :=
  ⟨nm0, false, ns941, 133⟩

def np343 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 7, [.go [1] 0], gs 7, [.go [1, 1, 1] 0, .lev 9 my1], gs 12, [.ink 2 iy14], gs 42, [.lev 22 my7, .go [] 0, .go [1] 0], gs 8, [.lev
    6 my3], gs 29, [.go [1] 0, .lev 16 my27], gs 11, [.go [1, 1, 1, 0] 2, .ink 1 iy134], gs 4, [.ink 2 iy7], gs 10])

def ns942 : List Bool :=
  bs 94 0x3ffebfaaaefeabfaebaebaeb

def ns943 : List Bool :=
  bs 88 0x7df7df7df7dfff7f7ffc1f

def ns944 : List Bool :=
  bs 96 0xbfaaeaababaaaebaebaebaeb

def no1997 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaaeaabababfaebaebaebaeb) 12

def no1998 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaaeaabbfaaabaebaebaebaeb) 12

def no1999 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaaeaabbfaafebaebaebaebaeb) 12

def no2000 : LOp :=
  .run [.go [] 0, .lev 10 my21] 12 (bs 22 0x2fefeb) 12

def nl173 : List LOp :=
  [no1997, no1998, no1999, no2000, no271, no272, no273, no274, no21]

def na73 : SlowC :=
  ⟨ns941, np343, [1], ns942, ns943, 1, ns944, nl173⟩

def ns945 : List Bool :=
  bs 224 0xaaffaefeffaaffaaffaebbfbfeabfebafeaaffababfbfbfbfeaefeab

def ny100 : Key :=
  ⟨nm2, false, ns945, 120⟩

def ns946 : List Bool :=
  bs 368 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeaabbfebaeaeafebaafebfafeababfaeaaffaeaabfeaab

def ny101 : Key :=
  ⟨nm26, false, ns946, 120⟩

def np344 : List Op :=
  (List.flatten [gs 34, [.lev 18 my64], gs 4, [.go [1] 0, .ink 1 iy6], gs 20, [.lev 11 my1], gs 7, [.ink 1 iy19], gs 6, [.lev 4 my3], gs 5, [.ink 1 iy87, .go [] 0, .go
    [1] 0], gs 4, [.ink 1 iy6], gs 4, [.lev 3 my3], gs 5, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy10], gs 4, [.go [1, 1] 0, .ink 1 iy20, .go [] 0, .go [0] 2], gs
    22, [.lev 13 my13, .go [] 0, .go [] 0, .lev 2 my3], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy91], gs 3, [.ink 1 iy7, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy1],
    gs 3, [.go [] 1, .go [] 0, .go [1] 2, .ink 1 iy15], gs 9])

def na74 : SlowC :=
  ⟨ns946, np344, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def np345 : List Op :=
  (gs 34)

def nm30 : Mark :=
  ⟨bs 66 0x2feffaaffbfbfeaaa, bs 70 0x2feffaaffbfbfeaabf, bs 68 0xbfbfeabfefeffbfaa, bs 72 0xbfbfeabfefeffbfabf⟩

def ns947 : List Bool :=
  bs 330 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebababfaeabfafebfafffafeabfab

def ny102 : Key :=
  ⟨nm30, false, ns947, 130⟩

def ns948 : List Bool :=
  bs 364 0xbfabbfebaeabfebbfbfefeffbfbfaffaefefebfefeffaebaaffbfbfefffaffaaffaabfaaabaafffaaeaaaeabfab

def ny103 : Key :=
  ⟨nm2, false, ns948, 120⟩

def np346 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy19], gs 9, [.ink 2 iy26], gs 4, [.ink 1 iy0], gs 3, [.ink 1 iy2], gs 7, [.go [1, 1] 0, .ink 1 iy15], gs 24, [.lev 13 my97], gs 6, [.lev 4
    my3], gs 3, [.go [1, 1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 18, [.lev 10 my13], gs 3, [.ink 1 iy1, .lev 1 my2], gs 3, [.ink 1 iy0], gs 6, [.lev 4 my3, .go
    [] 0, .go [1] 0], gs 3, [.ink 1 iy0], gs 6, [.ink 2 iy0], gs 3])

def ns949 : List Bool :=
  bs 74 0x2ffffffafffbffebfeb

def ns950 : List Bool :=
  bs 90 0x1f7c07c7f7ffc001fc7ffc0

def ns951 : List Bool :=
  bs 146 0x2feaafffeabaaaeaeffaaffababfaeaaffaeb

def no2001 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x2feaafffeabaaaeaeffaaffababfaffaaffaeb) 12

def no2002 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x2feaafffeabaaaeaeffaaffbfaabfaffaaffaeb) 12

def no2003 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x2feaafffeabaaaeaeffaaffbffeabfaffaaffaeb) 12

def no2004 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x2feaafffefebaaaffaeaafeabbfeabfaffaaffaeb) 12

def no2005 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x2feaafffefebaaaffaffaafeabbfeabfaffaaffaeb) 12

def no2006 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x2feaafffefebbfafeaaffaafeabbfeabfaffaaffaeb) 12

def no2007 : LOp :=
  .run [.go [] 0] 12 (bs 174 0x2feaafffefebbfafffaaffaafeabbfeabfaffaaffaeb) 12

def no2008 : LOp :=
  .run [.go [] 0] 12 (bs 178 0x2feafffaaaeffbffeffaaffaafeabbfeabfaffaaffaeb) 12

def no2009 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x3faeaafeffaaaeffaafeffaaffaafeabbfeabfaffaaffaeb) 11

def no2010 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x3faeaafeffaaaeffafefeffaaffaafeabbfeabfaffaaffaeb) 12

def no2011 : LOp :=
  .run [.go [] 0, .ink 2 iy135] 12 (bs 76 0xfebabfbfbfeafebaaab) 12

def no2012 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebabfbfbfeafebaafeb) 12

def no2013 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebbfbfabaaaaaebaaaeb) 12

def no2014 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebbfbfabaaaaaebabfaeb) 12

def no2015 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebbfbfabaaaaaffaaabaeb) 12

def no2016 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebbfbfabaaaaaffaafebaeb) 12

def no2017 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebbfbfabaabfaaffaaaebaeb) 12

def no2018 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebbfbfabaabfaaffabfaebaeb) 12

def no2019 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebbfbfabaabfafeaaaabaebaeb) 12

def no2020 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebbfbfabaabfafeaaafebaebaeb) 12

def no2021 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebbfbfabaabfafebfaaaebaebaeb) 12

def no2022 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebbfbfabaabfafebfabfaebaebaeb) 12

def no2023 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebbfbfabaabfafffaaaabaebaebaeb) 12

def no2024 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebbfbfabaabfafffaaafebaebaebaeb) 12

def no2025 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebbfbfabaabfafffbfaaaebaebaebaeb) 12

def no2026 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebbfbfabaabfafffbfabfaebaebaebaeb) 12

def no2027 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebbfbfabfeabffeffaaaabaebaebaebaeb) 12

def no2028 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebbfbfabfeabffeffaaafebaebaebaebaeb) 12

def no2029 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebbfbfabfeabffeffbfaaaebaebaebaebaeb) 12

def no2030 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebbfbfabfeabffeffbfabfaebaebaebaebaeb) 12

def no2031 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebbfbfabfebfaafeffaaaabaebaebaebaebaeb) 12

def no2032 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebbfbfabfebfaafeffaaafebaebaebaebaebaeb) 12

def no2033 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebbfbfabfebfaafeffbfaaaebaebaebaebaebaeb) 12

def no2034 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebbfbfabfebfaafeffbfabfaebaebaebaebaebaeb) 12

def no2035 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebbfbfabfebfafefeffaaaabaebaebaebaebaebaeb) 12

def no2036 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebbfbfabfebfafefeffaaafebaebaebaebaebaebaeb) 12

def no2037 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebbfbfabfebfafefeffbfaaaebaebaebaebaebaebaeb) 12

def no2038 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebbfbfabfebfafefeffbfabfaebaebaebaebaebaebaeb) 12

def no2039 : LOp :=
  .run [.go [] 0, .lev 15 my13] 12 (bs 90 0x3faeaaaaeaeaeaafeaafeab) 9

def no2040 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaeaafeaafefeb) 12

def no2041 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaeaafeafefeaeb) 12

def no2042 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faeaaaaeaeaeaafeafefffaeb) 12

def no2043 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 68 0xfebaaaabababfeaab) 12

def no2044 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaaaabababfeafeb) 12

def no2045 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaaaababbfaaaaaeb) 12

def no2046 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebaaaababbfaaabfaeb) 12

def no2047 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebaaaababbfafeaabaeb) 12

def no2048 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebaaaababbfafeafebaeb) 12

def no2049 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebaaaababbffeaaaaebaeb) 12

def no2050 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebaaaababbffeaabfaebaeb) 12

def no2051 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebaaaababbffefeaabaebaeb) 12

def no2052 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaaababbffefeafebaebaeb) 12

def no2053 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebafeaabfebbfeaaaaebaebaeb) 12

def no2054 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebafeaabfebbfeaabfaebaebaeb) 12

def no2055 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebafeaabfebbfefeaabaebaebaeb) 12

def no2056 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebafeaabfebbfefeafebaebaebaeb) 12

def no2057 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebfefefeababbfeaaaaebaebaebaeb) 12

def no2058 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebfefefeababbfeaabfaebaebaebaeb) 12

def no2059 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebfefefeababbfefeaabaebaebaebaeb) 12

def no2060 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebfefefeababbfefeafebaebaebaebaeb) 12

def no2061 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbfabfaabfefefeababbfeaaaaebaebaebaebaeb) 10

def no2062 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbfabfaabfefefeababbfeaabfaebaebaebaebaeb) 12

def no2063 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xbfabfaabfefefeababbfefeaabaebaebaebaebaeb) 12

def no2064 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xbfabfaabfefefeababbfefeafebaebaebaebaebaeb) 12

def no2065 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xbfabffeabfefefeababbfeaaaaebaebaebaebaebaeb) 12

def no2066 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xbfabffeabfefefeababbfeaabfaebaebaebaebaebaeb) 12

def no2067 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xbfabffeabfefefeababbfefeaabaebaebaebaebaebaeb) 12

def no2068 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xbfabffeabfefefeababbfefeafebaebaebaebaebaebaeb) 12

def no2069 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebaabfbfeabfefefeababbfeaaaaebaebaebaebaebaebaeb) 11

def no2070 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebaabfbfeabfefefeababbfeaabfaebaebaebaebaebaebaeb) 12

def no2071 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xfebaabfbfeabfefefeababbfefeaabaebaebaebaebaebaebaeb) 12

def no2072 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xfebaabfbfeabfefefeababbfefeafebaebaebaebaebaebaebaeb) 12

def no2073 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xfebabfbfbfeabfefefeababbfeaaaaebaebaebaebaebaebaebaeb) 12

def no2074 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xfebabfbfbfeabfefefeababbfeaabfaebaebaebaebaebaebaebaeb) 12

def no2075 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xfebabfbfbfeabfefefeababbfefeaabaebaebaebaebaebaebaebaeb) 12

def no2076 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xfebabfbfbfeabfefefeababbfefeafebaebaebaebaebaebaebaebaeb) 12

def no2077 : LOp :=
  .run [.go [] 0, .lev 18 my109] 12 (bs 28 0xfffaaab) 12

def nl174 : List LOp :=
  [no2001, no2002, no2003, no2004, no2005, no2006, no2007, no2008, no2009, no2010, no2011, no2012, no2013, no2014, no2015, no2016, no2017, no2018, no2019, no2020, no2021,
    no2022, no2023, no2024, no2025, no2026, no2027, no2028, no2029, no2030, no2031, no2032, no2033, no2034, no2035, no2036, no2037, no2038, no2039, no2040, no2041,
    no2042, no2043, no2044, no2045, no2046, no2047, no2048, no2049, no2050, no2051, no2052, no2053, no2054, no2055, no2056, no2057, no2058, no2059, no2060, no2061,
    no2062, no2063, no2064, no2065, no2066, no2067, no2068, no2069, no2070, no2071, no2072, no2073, no2074, no2075, no2076, no2077, .run [.go [] 0] 12 (bs 32 0xfffaafeb)
    12, no1804, no1805, no1806, no1807, no1808, no1809, no1810, no1811, no1812, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18,
    no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def na75 : SlowC :=
  ⟨ns948, np346, [2, 3, 3], ns949, ns950, 7, ns951, nl174⟩

def ns952 : List Bool :=
  bs 214 0x2feaeffaebaaffaefeffbfbfefefebfebbfbffebfbfaabfaafeaab

def ny104 : Key :=
  ⟨nm25, false, ns952, 162⟩

def ns953 : List Bool :=
  bs 252 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeafffabfbfeafeaab

def ny105 : Key :=
  ⟨nm4, false, ns953, 173⟩

def np347 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0], gs 10, [.lev 6 my3], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9, [.go [1] 0, .lev 6 my3], gs 3,
    [.ink 1 iy1], gs 20, [.lev 11 my1, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy0], gs 13, [.go [0] 2, .lev 8 my21], gs 15, [.go [] 1, .lev 9
    my1], gs 4, [.go [] 2], gs 5, [.ink 1 iy136], gs 5, [.go [] 1, .ink 1 iy16], gs 7, [.ink 1 iy16, .go [] 0, .go [1] 2], gs 8, [.lev 6 my3, .go [] 0]])

def no2078 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2feaeaafffaeb) 12

def no2079 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2feaffafeffaeb) 12

def no2080 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feafffefeffaeb) 12

def no2081 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 40 0xfebfeaabab) 11

def no2082 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xfebfeaabfeb) 12

def no2083 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfebfefeabfeb) 12

def no2084 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 30 0x3ffebfab) 12

def nl175 : List LOp :=
  [no2078, no2079, no2080, no2081, no2082, no2083, no2084, no1680, no1681, no1682, no1683, no1684, no1685, no1686, no1687, no1688, no1689, no1690, no1691, no1692, no1693,
    no1694, no1695, no1696, no786, no787, no788, no21]

def na76 : SlowC :=
  ⟨ns953, np347, [1], (bs 52 0xfffbfbfbfffbf), (bs 46 0x1f07ffff07ff), 0, (bs 46 0x2feaeaafeaeb), nl175⟩

def ns954 : List Bool :=
  bs 238 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebbfaaaaaaebfab

def ny106 : Key :=
  ⟨nm0, false, ns954, 163⟩

def nm31 : Mark :=
  ⟨bs 78 0x2abfeabfeabfeabfeaaa, bs 82 0x2abfeabfeabfeabfeaabf, bs 80 0xaaffaaffaaffaaffbfaa, bs 84 0xaaffaaffaaffaaffbfabf⟩

def ns955 : List Bool :=
  bs 306 0x2abfefeffbfbfeabfebbfbfeabfefeffaebbfabbfebaeffaafffaafebfaaeffaeaefebfbfbfab

def ny107 : Key :=
  ⟨nm31, false, ns955, 120⟩

def np348 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 7, [.go [1] 0], gs 3, [.ink 1 iy137], gs 3, [.ink 1 iy28], gs 9, [.ink 2 iy6], gs 3, [.go [1, 1, 1] 0], gs 60, [.lev 33 my110],
    gs 6, [.lev 4 my3], gs 4, [.ink 1 iy0], gs 4, [.ink 1 iy1], gs 8, [.ink 2 iy6], gs 3, [.go [1] 2, .ink 2 iy18], gs 8])

def na77 : SlowC :=
  ⟨ns955, np348, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def np349 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 7, [.go [1] 0], gs 3, [.ink 1 iy137], gs 3, [.ink 1 iy28], gs 9, [.ink 2 iy6], gs 3, [.go [1, 1, 1] 0], gs 60])

def nm32 : Mark :=
  ⟨bs 126 0x2feffaaffbfabbfaffaaffbfbfeaabaa, bs 130 0x2feffaaffbfabbfaffaaffbfbfeaababf, bs 128 0xbfbfeabfefeaefebfeabfefeffaafeaa, bs 132
    0xbfbfeabfefeaefebfeabfefeffaafeabf⟩

def ns956 : List Bool :=
  bs 90 0x2bffeaafeaafffbfeafeaab

def ny108 : Key :=
  ⟨nm32, false, ns956, 125⟩

def ns957 : List Bool :=
  bs 330 0x2abfefeffaebaafebfeabfebaaffbfababbfefeffbfababbfaaeaeffaeabfeabfeabfeabfebfafeffab

def ns958 : List Bool :=
  bs 306 0x2abfefeffaebaafebfeabfebaaffbfababbfefeffbfababbfaaeaeffaeabfeabfeabfebffeaab

def np350 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 my3], gs 3, [.go [1] 0], gs 4, [.go [1, 1, 1] 0, .ink 2 iy6], gs 7, [.go [1] 0], gs 12, [.lev 11 my1], gs 6, [.ink 2 iy0], gs
    6, [.ink 2 iy5], gs 11, [.go [1, 1, 1] 0, .lev 7 my1], gs 36, [.lev 19 my111], gs 7, [.go [1, 1] 0, .lev 5 my3], gs 4, [.ink 2 iy18, .go [] 0, .go [1] 0, .go [1] 0],
    gs 4, [.ink 2 iy6], gs 3, [.go [1] 0, .ink 2 iy7], gs 17, [.go [1] 2, .lev 10 my14, .go [] 0]])

def nc296 : Cell :=
  ⟨[], 0, ns957, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns958 np350 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns959 : List Bool :=
  bs 334 0x2abfefeffaebaafebfeabfebaaffbfababbfefeffbfababbfaaeaeffaeabfeabfeabfebfafefefebabab

def ns960 : List Bool :=
  bs 304 0xaaffbfbfebaeabfaffaaffaeabfefeaeaeffbfbfefeaeaefeababbfebaaffafeafeffbffeaab

def np351 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 my3], gs 9, [.go [1, 1] 0], gs 20, [.lev 16 my9, .go [] 0, .go [] 0, .lev 2 my3, .go [] 0, .go [1] 0, .ink 1 iy1], gs 3,
    [.ink 1 iy1, .go [] 0, .go [1, 1] 0], gs 3, [.go [1, 1, 1, 1, 1] 0], gs 6, [.ink 2 iy38], gs 6, [.ink 2 iy5, .go [] 0, .go [1] 0], gs 3, [.go [0, 3] 4, .go [] 0, .go
    [] 0, .ink 2 iy15], gs 5, [.ink 1 iy0, .go [] 0, .go [] 0, .lev 2 my3, .go [] 0, .go [] 0, .ink 1 iy1], gs 8])

def ns961 : List Bool :=
  bs 122 0x3faabfaabfbffebbfebababababbfeb

def ns962 : List Bool :=
  bs 116 0x7df1fdfdfdfdfc01fdfdf1fdfdfff

def ns963 : List Bool :=
  bs 124 0xfebaaaffaeaaffaeaeaeaeaeaeffaeb

def no2085 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebbfafeafeaaaeaeaeaeaeaeaeffaeb) 12

def no2086 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebbfafeafffaaaeaeaeaeaeaeaeffaeb) 12

def no2087 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebbffeaafeffaaaeaeaeaeaeaeaeffaeb) 12

def no2088 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebbffeafefeffaaaeaeaeaeaeaeaeffaeb) 12

def no2089 : LOp :=
  .run [.go [] 0, .ink 2 iy138] 12 (bs 58 0x2feaaffaeaaaaab) 10

def no2090 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feaaffaeaaaafeb) 12

def no2091 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2feaaffaeabfaaaeb) 12

def no2092 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2feaaffaeabfabfaeb) 12

def no2093 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feaaffaebfaaaabaeb) 12

def no2094 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaaffaebfaaafebaeb) 12

def no2095 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feaaffaebfbfaaaebaeb) 12

def no2096 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaaffaebfbfabfaebaeb) 12

def no2097 : LOp :=
  .run [.go [] 0, .lev 5 my3] 12 (bs 46 0x2fffaafffeab) 12

def nl176 : List LOp :=
  [no2085, no2086, no2087, no2088, no2089, no2090, no2091, no2092, no2093, no2094, no2095, no2096, no2097]

def nk100 : Kind :=
  .fast nl176 nl26 (bs 46 0x2fffaafffeab) 1 6 2

def nc297 : Cell :=
  ⟨[], 0, ns959, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns960 np351 [1] ns961 ns962 1 ns963 nk100⟩

def ns964 : List Bool :=
  bs 332 0xaaffbfbfebaeabfaffaaffaeabfefeaeaeffbfbfefeaeaefeababbfebaaffaaffaaffafebfabafeffab

def ns965 : List Bool :=
  bs 308 0xaaffbfbfebaeabfaffaaffaeabfefeaeaeffbfbfefeaeaefeababbfebaaffaaffaffffefeffab

def np352 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 13, [.go [1, 1] 0, .ink 2 iy139], gs 3, [.ink 1 iy1], gs 5, [.go [1] 0], gs 8, [.lev 8 my21], gs 6, [.go [1, 1, 1] 0], gs 7,
    [.ink 2 iy140], gs 16, [.lev 9 my3], gs 9, [.ink 1 iy141, .go [] 0, .go [1] 0], gs 5, [.ink 1 iy19], gs 6, [.lev 4 my2], gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go
    [1, 0] 2], gs 17])

def ns966 : List Bool :=
  bs 130 0x3ffffbfabfeabfefeafebaebaebaebaeb

def ns967 : List Bool :=
  bs 124 0x7df7df7df7df7df7ffff1fff1ffffc0

def ns968 : List Bool :=
  bs 140 0xfebbfeaaaffaaffaaaabaebaebaebaebaeb

def no2098 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebbfeaaaffaaffaaafebaebaebaebaebaeb) 12

def no2099 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebbfeaaaffaaffbfaaaebaebaebaebaebaeb) 12

def no2100 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebbfeaaaffaaffbfabfaebaebaebaebaebaeb) 12

def no2101 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebbfebfaaffaaffaaaabaebaebaebaebaebaeb) 12

def no2102 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebbfebfaaffaaffaaafebaebaebaebaebaebaeb) 12

def no2103 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebbfebfaaffaaffbfaaaebaebaebaebaebaebaeb) 12

def no2104 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebbfebfaaffaaffbfabfaebaebaebaebaebaebaeb) 12

def no2105 : LOp :=
  .run [.go [] 0, .lev 15 my6] 12 (bs 60 0xfebaaaabfebaaab) 9

def nl177 : List LOp :=
  [no2098, no2099, no2100, no2101, no2102, no2103, no2104, no2105, no649, no650, no70, no71, no72, no73, no74, no75, no76, no77, no78, no79, no80, no81, no82, no83, no84,
    no85, no86, no87, no88, no89, no90, no91, no92, no93, no94, no95, no96, no97]

def nk101 : Kind :=
  .fast nl177 nl2 (bs 16 0xbfeb) 3 0 1

def nc298 : Cell :=
  ⟨[], 0, ns964, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns965 np352 [1] ns966 ns967 2 ns968 nk101⟩

def ns969 : List Bool :=
  bs 332 0xaaffbfbfebaeabfaffaaffaeabfefeaeaeffbfbfefeaeaefeababbfebaaffaaffaaffaafffeafebabab

def ns970 : List Bool :=
  bs 312 0xaaffbfbfebaeabfaffaaffaeabfefeaeaeffbfbfefeaeaefeababbfebaaffaaffaaffafebfbfab

def np353 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .ink 1 iy7], gs 3, [.go [1] 0], gs 4, [.go [1, 1, 1] 0, .ink 2 iy6], gs 7, [.go [1] 0], gs 12, [.lev 11 my1], gs 6, [.ink 2 iy0], gs
    6, [.ink 2 iy5], gs 11, [.go [1, 1, 1] 0, .lev 7 my1], gs 36, [.lev 19 my111], gs 7, [.go [1, 1] 0, .lev 5 my3], gs 4, [.ink 2 iy18, .go [] 0, .go [1] 0, .go [1] 0],
    gs 4, [.ink 2 iy6], gs 3, [.go [1] 0, .ink 2 iy7], gs 17, [.go [1] 2, .lev 10 my14, .go [] 0]])

def nc299 : Cell :=
  ⟨[1], 0, ns969, (gs 5), .turn (bs 40 0xaaffbfabab) ns970 np353 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns971 : List Bool :=
  bs 228 0xaaffbfbfebaeabfaffaaffaeabfefeaeaeffbfbfefeaeaefeababbfeb

def np354 : List Op :=
  (List.flatten [gs 4, [.go [1] 0, .ink 2 iy1], gs 35, [.go [1, 1, 1] 0], gs 16, [.lev 27 my96], gs 4, [.go [1, 1, 0] 2, .ink 2 iy7, .go [] 0]])

def na78 : SlowC :=
  ⟨ns926, np354, [1], ns770, ns771, 0, ns772, nl139⟩

def np355 : List Op :=
  (List.flatten [gs 4, [.go [1] 0, .ink 2 iy1], gs 35, [.go [1, 1, 1] 0], gs 16])

def ns972 : List Bool :=
  bs 108 0xaaffaebaafebfeabfebfafeffab

def ns973 : List Bool :=
  bs 84 0xaaffaebaafebfebffeaab

def np356 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 my3], gs 4, [.go [1] 0, .go [] 0, .go [0] 2, .go [] 0, .go [] 0, .ink 2 iy37, .go [] 0, .go [2] 2, .go [] 0, .go [] 0, .go []
    1, .go [] 0, .go [] 0, .ink 1 iy19], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc300 : Cell :=
  ⟨[], 0, ns972, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns973 np356 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns974 : List Bool :=
  bs 112 0xaaffaebaafebfebfafefefebabab

def ns975 : List Bool :=
  bs 78 0x2abfebfefebabbffeaab

def np357 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 7, [.go [] 1, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .ink 2 iy142], gs 3, [.go [] 1, .go [] 0, .go [] 0, .ink 2 iy7], gs 5,
    [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc301 : Cell :=
  ⟨[], 0, ns974, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1, 1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns975 np357 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0
    (bs 20 0xaaaeb) nk0⟩

def ns976 : List Bool :=
  bs 110 0x2abfebaeabfaffafebfabafeffab

def ns977 : List Bool :=
  bs 86 0x2abfebaeabfffffefeffab

def np358 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1] 0, .go [] 0, .go [1, 0] 3], gs 5, [.go [1] 2, .ink 2 iy34], gs 3])

def ns978 : List Bool :=
  bs 74 0x3ffeafefffffbfbfaff

def ns979 : List Bool :=
  bs 68 0x7c07c1ffc007f07ff

def ns980 : List Bool :=
  bs 72 0xfebbfebbfefefebfeb

def no2106 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebaafeabfebabbfefefebfeb) 9

def no2107 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfaabfebabffeabababbfefefebfeb) 10

def no2108 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfabfaaaaaabaaabababbfefefebfeb) 12

def no2109 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfabfaaaaaabfeaabababbfefefebfeb) 12

def no2110 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbfabfaaaafeabfeaabababbfefefebfeb) 12

def no2111 : LOp :=
  .run [.go [] 0, .ink 1 iy143] 12 (bs 46 0x2feafeafeaab) 12

def nl178 : List LOp :=
  [no2106, no2107, no2108, no2109, no2110, no2111, no90, no91, no92, no93, no94, no95, no96, no97]

def nk102 : Kind :=
  .fast nl178 nl2 (bs 16 0xbfeb) 1 0 1

def nc302 : Cell :=
  ⟨[], 0, ns976, [.go [] 0, .go [] 0, .go [1] 0], .turn2 (bs 32 0xaaffbfab) ns977 ⟨np358, [1], ns978, ns979, 0, (bs 57 0xf80f83ff8fef80), [2], ns980⟩ nk102⟩

def ns981 : List Bool :=
  bs 110 0x2abfebaeabfaffaafffeafebabab

def ns982 : List Bool :=
  bs 90 0x2abfebaeabfaffafebfbfab

def np359 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .ink 1 iy7], gs 4, [.go [1] 0, .go [] 0, .go [0] 2, .go [] 0, .go [] 0, .ink 2 iy37, .go [] 0, .go [2] 2, .go [] 0, .go [] 0, .go []
    1, .go [] 0, .go [] 0, .ink 1 iy19], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc303 : Cell :=
  ⟨[1], 0, ns981, (gs 5), .turn (bs 40 0xaaffbfabab) ns982 np359 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def np360 : List Op :=
  (List.flatten [gs 12, [.ink 2 iy14], gs 42, [.lev 22 my7, .go [] 0, .go [1] 0], gs 8, [.lev 6 my3], gs 29, [.go [1] 0, .lev 16 my27], gs 11, [.go [1, 1, 1, 0] 2, .ink 1
    iy134], gs 4, [.ink 2 iy7], gs 10])

def na79 : SlowC :=
  ⟨ns945, np360, [1], ns942, ns943, 1, ns944, nl173⟩

def ns983 : List Bool :=
  bs 170 0x2abfebbfbfeabfeabfebaefeffaaffafffeffffeaab

def ny109 : Key :=
  ⟨nm3, false, ns983, 132⟩

def np361 : List Op :=
  (List.flatten [gs 4, [.go [1] 0, .ink 1 iy6], gs 20, [.lev 11 my1], gs 7, [.ink 1 iy19], gs 6, [.lev 4 my3], gs 5, [.ink 1 iy87, .go [] 0, .go [1] 0], gs 4, [.ink 1
    iy6], gs 4, [.lev 3 my3], gs 5, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy10], gs 4, [.go [1, 1] 0, .ink 1 iy20, .go [] 0, .go [0] 2], gs 22, [.lev 13 my13, .go
    [] 0, .go [] 0, .lev 2 my3], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy91], gs 3, [.ink 1 iy7, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy1], gs 3, [.go [] 1, .go []
    0, .go [1] 2, .ink 1 iy15], gs 9])

def na80 : SlowC :=
  ⟨ns947, np361, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def np362 : List Op :=
  (List.flatten [gs 4, [.go [1] 0, .ink 1 iy6], gs 20])

def ns984 : List Bool :=
  bs 290 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaaffababfaebfefebbfab

def ny110 : Key :=
  ⟨nm2, false, ns984, 120⟩

def ns985 : List Bool :=
  bs 130 0x2abfefeffaefeffaaffbfbfebfafeffab

def ns986 : List Bool :=
  bs 106 0x2abfefeffaefeffafebfabfeaab

def np363 : List Op :=
  (List.flatten [gs 17, [.go [1, 1] 0, .lev 10 my31], gs 3, [.go [0, 3] 3, .go [] 1], gs 3, [.go [] 1, .go [] 1], gs 7, [.go [] 1, .ink 2 iy144], gs 5, [.go [] 1, .ink 2
    iy0], gs 3, [.go [1] 2], gs 3])

def nc304 : Cell :=
  ⟨[], 0, ns985, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns986 np363 [1] ns489 ns490 0 ns491 nk56⟩

def ns987 : List Bool :=
  bs 134 0x2abfefeffaefeffafebfabafefefebabab

def ns988 : List Bool :=
  bs 104 0xafebffebabbfaabfabfeafeaab

def np364 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0], gs 6, [.go [0, 3] 2, .go [] 0, .go [] 0, .ink 2 iy15], gs 5])

def ns989 : List Bool :=
  bs 98 0x3ffeafeffaabfebbfbfabfaeb

def ns990 : List Bool :=
  bs 92 0x7df7dffffdfdfc1f07f07ff

def ns991 : List Bool :=
  bs 92 0xbffebbfaaeaeaeaaaaebaeb

def no2112 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffebbfaaeaeaeaabfaebaeb) 12

def no2113 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbffebbfaaeaeaefeaabaebaeb) 12

def no2114 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbffebbfaaeaeaefeafebaebaeb) 12

def no2115 : LOp :=
  .run [.go [] 0, .lev 6 my3] 12 (bs 58 0x2fffaefeababfeb) 12

def no2116 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2fffaefebfaabfeb) 12

def no2117 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2fffaefebffeabfeb) 12

def no2118 : LOp :=
  .far 0 (bs 59 0x3e3ffe003efe000) [4] (bs 90 0x2fffaaffaeaefffbfeabfeb)

def no2119 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2fffaaffaffaeabfbfeabfeb) 12

def no2120 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2fffaaffaffaebfbfbfeabfeb) 12

def no2121 : LOp :=
  .far 0 (bs 91 0x3e3ffe03ff83ef80f8fff80) [2] (bs 106 0x3faeffafeaafffeabbfbfeabfeb)

def no2122 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 70 0x3faeffafeaafffefeb) 12

def no2123 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeffafeafeaafeaeb) 12

def no2124 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeffafeafeaafffaeb) 12

def no2125 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeffafeafffafeffaeb) 12

def no2126 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeffafeaffffefeffaeb) 12

def no2127 : LOp :=
  .run [.go [] 0, .ink 2 iy0] 12 (bs 60 0xfebbffffeafebab) 12

def no2128 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebbffffeafebfeb) 12

def no2129 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaaaaaafebfeb) 10

def no2130 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfebaaaabfaafebfeb) 12

def no2131 : LOp :=
  .run [.go [] 0, .ink 1 iy2] 12 (bs 60 0xbfaabfebaafeaab) 12

def no2132 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbfaabfebaafeafeb) 12

def no2133 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbfaabfebafeaaaaeb) 12

def no2134 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbfaabfebafeaabfaeb) 12

def no2135 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfaabfebafefeaabaeb) 12

def no2136 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebafefeafebaeb) 12

def no2137 : LOp :=
  .run [.go [] 0, .lev 4 my3] 12 (bs 46 0x2fffaafffeab) 12

def nl179 : List LOp :=
  [no2112, no2113, no2114, no2115, no2116, no2117, no2118, no2119, no2120, no2121, no2122, no2123, no2124, no2125, no2126, no2127, no2128, no2129, no2130, no2131, no2132,
    no2133, no2134, no2135, no2136, no2137]

def nk103 : Kind :=
  .fast nl179 nl26 (bs 46 0x2fffaafffeab) 2 6 2

def nc305 : Cell :=
  ⟨[], 0, ns987, (List.flatten [[.go [1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns988 np364 [1] ns989 ns990 0 ns991 nk103⟩

def ns992 : List Bool :=
  bs 132 0xaaffbfbfebbfbfebfafeaebfabafeffab

def ns993 : List Bool :=
  bs 106 0x3fafffbfebafeaabababafeffab

def ns994 : List Bool :=
  bs 120 0xfffaafefffefebaaaffaefffeabfeb

def ns995 : List Bool :=
  bs 114 0x1f7c7ffc01fdfc1f7f001ffffdfff

def ns996 : List Bool :=
  bs 114 0x2aabfeafebafeaeabfebabaaffaeb

def no2138 : LOp :=
  .run [.go [] 0, .ink 2 iy1] 12 (bs 90 0x2aabfeafebafeaeabfebfeb) 12

def no2139 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2aabfeafebafffaebfaabfeb) 12

def no2140 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2aabfeafebafffaebffeabfeb) 12

def no2141 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2abfaaaaafffefffffbfeabfeb) 12

def no2142 : LOp :=
  .run [.go [] 0] 12 (bs 106 0x2abffeabfaaeaeaaabfbfeabfeb) 12

def no2143 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2abffeabfaaeaeaabfbfbfeabfeb) 12

def no2144 : LOp :=
  .run [.go [] 0, .ink 1 iy16] 12 (bs 74 0x2abffeabfaaeaefeaab) 12

def no2145 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2abffeabfaaeaefeafeb) 12

def no2146 : LOp :=
  .run [.go [] 0, .lev 2 my3] 12 (bs 56 0xaafffaafeabfeb) 12

def no2147 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 46 0x3faebfbfeaab) 11

def no2148 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x3faebfbfeafeb) 12

def no2149 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2feaafffeabaaaaaeb) 10

def no2150 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feaafffeabaaabfaeb) 12

def no2151 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaafffeabafeaabaeb) 12

def no2152 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feaafffeabafeafebaeb) 12

def no2153 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaafffeabfeaaaaebaeb) 12

def no2154 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaafffeabfeaabfaebaeb) 12

def no2155 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaafffeabfefeaabaebaeb) 12

def no2156 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2feaafffeabfefeafebaebaeb) 12

def no2157 : LOp :=
  .far 0 (bs 91 0x3efbefbeffffe3ffefe0f80) [4] (bs 122 0x2feaaffaeaaaeaeabfeaaaaebaebaeb)

def no2158 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feaaffaeaaaeaeabfeaabfaebaebaeb) 12

def no2159 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feaaffaeaaaeaeabfefeaabaebaebaeb) 12

def no2160 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feaaffaeaaaeaeabfefeafebaebaebaeb) 12

def no2161 : LOp :=
  .run [.go [] 0, .lev 8 my1] 12 (bs 60 0xbfaabfebaaabfeb) 12

def nl180 : List LOp :=
  [no2138, no2139, no2140, no2141, no2142, no2143, no2144, no2145, no2146, no2147, no2148, no2149, no2150, no2151, no2152, no2153, no2154, no2155, no2156, no2157, no2158,
    no2159, no2160, no2161]

def nk104 : Kind :=
  .fast nl180 nl10 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def nc306 : Cell :=
  ⟨[], 0, ns992, [.go [] 0, .go [] 0, .go [1, 1, 0] 2], .turn (bs 32 0xaaffbfab) ns993 (gs 5) [1] ns994 ns995 0 ns996 nk104⟩

def ns997 : List Bool :=
  bs 132 0xaaffbfbfebbfbfeabfefefffeafebabab

def ns998 : List Bool :=
  bs 112 0xaaffbfbfebbfbfebfafeaebfbfab

def np365 : List Op :=
  (List.flatten [gs 5, [.go [1, 1] 0, .ink 1 iy48], gs 3, [.go [0, 3] 3, .go [] 1], gs 3, [.go [] 1, .go [] 1], gs 7, [.go [] 1, .ink 2 iy144], gs 5, [.go [] 1, .ink 2
    iy0], gs 3, [.go [1] 2], gs 3])

def nc307 : Cell :=
  ⟨[1], 0, ns997, (gs 5), .turn (bs 40 0xaaffbfabab) ns998 np365 [1] ns489 ns490 0 ns491 nk56⟩

def np366 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 3, [.go [1, 1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 18, [.lev 10 my13], gs 3, [.ink 1 iy1, .lev 1 my2], gs 3, [.ink 1
    iy0], gs 6, [.lev 4 my3, .go [] 0, .go [1] 0], gs 3, [.ink 1 iy0], gs 6, [.ink 2 iy0], gs 3])

def na81 : SlowC :=
  ⟨ns952, np366, [2, 3, 3], ns949, ns950, 7, ns951, nl174⟩

def ns999 : List Bool :=
  bs 200 0xbfabbfebaeabfebbfbfefeffbfbfaffaefefffafefffaafeab

def ny111 : Key :=
  ⟨nm0, false, ns999, 151⟩

def np367 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy0], gs 10, [.lev 6 my3], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9, [.go [1] 0, .lev 6 my3], gs 3, [.ink 1 iy1], gs 20,
    [.lev 11 my1, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy0], gs 13, [.go [0] 2, .lev 8 my21], gs 15, [.go [] 1, .lev 9 my1], gs 4, [.go []
    2], gs 5, [.ink 1 iy136], gs 5, [.go [] 1, .ink 1 iy16], gs 7, [.ink 1 iy16, .go [] 0, .go [1] 2], gs 8, [.lev 6 my3, .go [] 0]])

def na82 : SlowC :=
  ⟨ns954, np367, [1], (bs 52 0xfffbfbfbfffbf), (bs 46 0x1f07ffff07ff), 0, (bs 46 0x2feaeaafeaeb), nl175⟩

def ns1000 : List Bool :=
  bs 224 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaefffaafeab

def ny112 : Key :=
  ⟨nm0, false, ns1000, 152⟩

def np368 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 4, [.ink 1 iy0], gs 4, [.ink 1 iy1], gs 8, [.ink 2 iy6], gs 3, [.go [1] 2, .ink 2 iy18], gs 8])

def na83 : SlowC :=
  ⟨ns956, np368, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def ns1001 : List Bool :=
  bs 76 0xafffaabffebfbfebfab

def ny113 : Key :=
  ⟨nm0, false, ns1001, 120⟩

def ns1002 : List Bool :=
  bs 150 0x2feffaaffbfabbfaffaaffbfbfeafebafeffab

def ns1003 : List Bool :=
  bs 118 0x2feffaaffbfabbfaffafebfabfeaab

def np369 : List Op :=
  (List.flatten [gs 17, [.go [1, 1] 0, .lev 10 my31, .go [] 0, .go [1, 2] 2, .go [] 0, .go [] 0]])

def ns1004 : List Bool :=
  bs 102 0x3faffababfbffffafffeabbfeb

def ns1005 : List Bool :=
  bs 110 0x1f7c7f07dfc07f07f7fff07ffc1f

def ns1006 : List Bool :=
  bs 118 0x2feabafeaeabfaffaeffbfaaeffaeb

def no2162 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feabafffaeabfaffaebfbfaaeffaeb) 12

def no2163 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feabafffaeabfaffaffbfbfaaeffaeb) 12

def no2164 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feffffeffaeabffeaaffbfbfaaeffaeb) 12

def no2165 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feffffeffaeabffffaaffbfbfaaeffaeb) 12

def no2166 : LOp :=
  .far 0 (bs 127 0x3ef8fe0f83ff8fff8003ffef80fffffe) [0] (bs 126 0x2aafefefffefebabaaffbfbfaaeffaeb)

def no2167 : LOp :=
  .run [.go [] 0, .ink 2 iy37] 12 (bs 66 0x2aafefefffefebfeb) 12

def no2168 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3efeaeaafefebfeb) 13

def no2169 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3efeaeafefefebfeb) 12

def no2170 : LOp :=
  .run [.go [] 0, .ink 1 iy5] 12 (bs 36 0xfbfbfaaab) 12

def no2171 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xfbfbfaafeb) 12

def no2172 : LOp :=
  .run [.go [] 0, .lev 2 my29] 12 (bs 24 0xbfaaab) 10

def nl181 : List LOp :=
  [no2162, no2163, no2164, no2165, no2166, no2167, no2168, no2169, no2170, no2171, no2172, .run [.go [] 0] 12 (bs 28 0xbfaafeb) 12, no1252]

def nk105 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl181 0

def nc308 : Cell :=
  ⟨[], 0, ns1002, (gs 4), .turn (bs 48 0xaaffaaffbfab) ns1003 np369 [1, 4] ns1004 ns1005 1 ns1006 nk105⟩

def ns1007 : List Bool :=
  bs 154 0x2feffaaffbfabbfaffaaffbfbfebfaaafebabab

def ns1008 : List Bool :=
  bs 126 0x2feffaaffbfabbfaffafebffebabbfab

def np370 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 iy72], gs 4, [.ink 1 iy1], gs 5, [.go [1, 2] 2, .go [] 0, .go [] 0, .ink 2 iy6], gs 6, [.ink 2 iy0], gs
    5])

def ns1009 : List Bool :=
  bs 98 0x3ffebfbfbffeabfeabfeabfeb

def ns1010 : List Bool :=
  bs 92 0x7df1fff1fff1fff001ffc1f

def ns1011 : List Bool :=
  bs 89 0xfbe3ffe3ffe3ffe3fbf83e

def ns1012 : List Bool :=
  bs 96 0xbfaaeaeffaaffaaffaaffaeb

def no2173 : LOp :=
  .far 0 (bs 89 0xfbe3ffe3ffe3ffe3fbf83e) [1] (bs 96 0xbfaaeaeffaaffaaffaaffaeb)

def nl182 : List LOp :=
  [no2173]

def nk106 : Kind :=
  .fast [] nl182 (bs 96 0xbfaaeaeffaaffaaffaaffaeb) 0 0 1

def nc309 : Cell :=
  ⟨[], 0, ns1007, (List.flatten [gs 3, [.go [1] 0]]), .turn2 (bs 40 0xaaffbfabab) ns1008 ⟨np370, [1], ns1009, ns1010, 1, ns1011, [1], ns1012⟩ nk106⟩

def ns1013 : List Bool :=
  bs 152 0xbfbfeabfefeaefebfeabfefeffaafffafeffab

def ns1014 : List Bool :=
  bs 128 0xbfbfeabfefeaefebfebfafeaeabffeab

def np371 : List Op :=
  (List.flatten [gs 5, [.go [1] 0, .ink 2 iy6, .go [] 0, .go [1, 1, 2] 2, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 2 iy1], gs 5, [.ink 2 iy1], gs 4, [.ink 2 iy7, .go
    [] 0, .go [] 1], gs 9, [.ink 2 iy14], gs 5, [.go [1] 2, .lev 4 my97, .go [] 0]])

def nc310 : Cell :=
  ⟨[], 0, ns1013, (List.flatten [[.go [1, 1] 0], gs 3]), .turn (bs 32 0xaaffbfab) ns1014 np371 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns1015 : List Bool :=
  bs 152 0xbfbfeabfefeaefebfeabfefeffabffefebabab

def ns1016 : List Bool :=
  bs 102 0x2feaeffbfabbfeabfaffbfabab

def ns1017 : List Bool :=
  bs 82 0x2feffaaffbffebbfefeab

def nc311 : Cell :=
  ⟨[1], 0, ns1015, (List.flatten [gs 9, [.go [1, 1] 0]]), .turn ns1016 ns1017 [.go [] 0, .go [1, 2] 2, .go [] 0, .go [] 0] [1, 4] ns1004 ns1005 1 ns1006 nk105⟩

def np372 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 8, [.lev 6 my3], gs 29, [.go [1] 0, .lev 16 my27], gs 11, [.go [1, 1, 1, 0] 2, .ink 1 iy134], gs 4, [.ink 2 iy7], gs 10])

def na84 : SlowC :=
  ⟨ns983, np372, [1], ns942, ns943, 1, ns944, nl173⟩

def ns1018 : List Bool :=
  bs 156 0xaaffaefeffaaffaaffaebbfbfffaaaababfeaab

def ny114 : Key :=
  ⟨nm0, false, ns1018, 133⟩

def np373 : List Op :=
  (List.flatten [gs 7, [.ink 1 iy19], gs 6, [.lev 4 my3], gs 5, [.ink 1 iy87, .go [] 0, .go [1] 0], gs 4, [.ink 1 iy6], gs 4, [.lev 3 my3], gs 5, [.go [1, 1, 1] 0, .go []
    0, .go [] 0, .ink 2 iy10], gs 4, [.go [1, 1] 0, .ink 1 iy20, .go [] 0, .go [0] 2], gs 22, [.lev 13 my13, .go [] 0, .go [] 0, .lev 2 my3], gs 6, [.go [1] 2, .go [] 0,
    .go [] 0, .ink 2 iy91], gs 3, [.ink 1 iy7, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy1], gs 3, [.go [] 1, .go [] 0, .go [1] 2, .ink 1 iy15], gs 9])

def na85 : SlowC :=
  ⟨ns984, np373, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def np374 : List Op :=
  (List.flatten [gs 7, [.ink 1 iy19], gs 6])

def ns1019 : List Bool :=
  bs 254 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaaffbfbfbfab

def ny115 : Key :=
  ⟨nm0, false, ns1019, 120⟩

def ns1020 : List Bool :=
  bs 104 0xaafebfefeffaeabfebfafeffab

def ns1021 : List Bool :=
  bs 80 0xaafebfefeffaebffeaab

def np375 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 18, [.lev 10 my14], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc312 : Cell :=
  ⟨[], 0, ns1020, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns1021 np375 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1022 : List Bool :=
  bs 108 0xaafebfefeffaebfafefefebabab

def ns1023 : List Bool :=
  bs 84 0xfffaaabafeffababfeaab

def ns1024 : List Bool :=
  bs 130 0x3ffeabffeabafffaeffbfabfaebaebaeb

def ns1025 : List Bool :=
  bs 124 0x7df7df7df7dffffc7f07f007f7ffc1f

def ns1026 : List Bool :=
  bs 132 0xbfafeaaaebfebabbfeaaaaebaebaebaeb

def no2174 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbfafeaaaebfebabbfeaabfaebaebaebaeb) 12

def no2175 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfafeaaaebfebabbfefeaabaebaebaebaeb) 12

def no2176 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfafeaaaebfebabbfefeafebaebaebaebaeb) 12

def no2177 : LOp :=
  .far 0 (bs 137 0xfbefbefbefbefbffff8fefefe000fff83e) [1] (bs 144 0xbfbffefebabababbfeaaaaebaebaebaebaeb)

def no2178 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbfbffefebabababbfeaabfaebaebaebaebaeb) 12

def no2179 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xbfbffefebabababbfefeaabaebaebaebaebaeb) 12

def no2180 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbfbffefebabababbfefeafebaebaebaebaebaeb) 12

def no2181 : LOp :=
  .far 0 (bs 149 0xfbefbefbefbefbefbffff8fefefefe003fffe) [1] (bs 156 0xfebaaaeffabababbfeaaaaebaebaebaebaebaeb)

def no2182 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaaaeffabababbfeaabfaebaebaebaebaebaeb) 12

def no2183 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebaaaeffabababbfefeaabaebaebaebaebaebaeb) 12

def no2184 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaaaeffabababbfefeafebaebaebaebaebaebaeb) 12

def no2185 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebabfaebfabababbfeaaaaebaebaebaebaebaebaeb) 12

def no2186 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebabfaebfabababbfeaabfaebaebaebaebaebaebaeb) 12

def no2187 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebabfaebfabababbfefeaabaebaebaebaebaebaebaeb) 12

def no2188 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebabfaebfabababbfefeafebaebaebaebaebaebaebaeb) 12

def no2189 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebabfaffbfabababbfeaaaaebaebaebaebaebaebaebaeb) 12

def no2190 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebabfaffbfabababbfeaabfaebaebaebaebaebaebaebaeb) 12

def no2191 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebabfaffbfabababbfefeaabaebaebaebaebaebaebaebaeb) 12

def no2192 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebabfaffbfabababbfefeafebaebaebaebaebaebaebaebaeb) 12

def no2193 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xfffaabfaffbfabababbfeaaaaebaebaebaebaebaebaebaebaeb) 12

def no2194 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xfffaabfaffbfabababbfeaabfaebaebaebaebaebaebaebaebaeb) 12

def no2195 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xfffaabfaffbfabababbfefeaabaebaebaebaebaebaebaebaebaeb) 12

def no2196 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xfffaabfaffbfabababbfefeafebaebaebaebaebaebaebaebaebaeb) 12

def no2197 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xffffeabfaffbfabababbfeaaaaebaebaebaebaebaebaebaebaebaeb) 12

def no2198 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xffffeabfaffbfabababbfeaabfaebaebaebaebaebaebaebaebaebaeb) 12

def no2199 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xffffeabfaffbfabababbfefeaabaebaebaebaebaebaebaebaebaebaeb) 12

def no2200 : LOp :=
  .run [.go [] 0] 12 (bs 232 0xffffeabfaffbfabababbfefeafebaebaebaebaebaebaebaebaebaebaeb) 12

def no2201 : LOp :=
  .run [.go [] 0] 12 (bs 260 0xfebaaafebbfeabfaffbfabababbfeaaaaebaebaebaebaebaebaebaebaebaebaeb) 9

def no2202 : LOp :=
  .run [.go [] 0] 12 (bs 264 0xfebaaafebbfeabfaffbfabababbfeaabfaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2203 : LOp :=
  .run [.go [] 0] 12 (bs 268 0xfebaaafebbfeabfaffbfabababbfefeaabaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2204 : LOp :=
  .run [.go [] 0] 12 (bs 272 0xfebaaafebbfeabfaffbfabababbfefeafebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2205 : LOp :=
  .run [.go [] 0] 12 (bs 276 0xfebbfafeffbfeabfaffbfabababbfeaaaaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2206 : LOp :=
  .run [.go [] 0] 12 (bs 280 0xfebbfafeffbfeabfaffbfabababbfeaabfaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2207 : LOp :=
  .run [.go [] 0] 12 (bs 284 0xfebbfafeffbfeabfaffbfabababbfefeaabaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2208 : LOp :=
  .run [.go [] 0] 12 (bs 288 0xfebbfafeffbfeabfaffbfabababbfefeafebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2209 : LOp :=
  .run [.go [] 0] 12 (bs 316 0xfebaaaababbfaaebfbfeabfaffbfabababbfeaaaaebaebaebaebaebaebaebaebaebaebaebaebaeb) 9

def no2210 : LOp :=
  .run [.go [] 0] 12 (bs 320 0xfebaaaababbfaaebfbfeabfaffbfabababbfeaabfaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2211 : LOp :=
  .run [.go [] 0] 12 (bs 324 0xfebaaaababbfaaebfbfeabfaffbfabababbfefeaabaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2212 : LOp :=
  .run [.go [] 0] 12 (bs 328 0xfebaaaababbfaaebfbfeabfaffbfabababbfefeafebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2213 : LOp :=
  .run [.go [] 0] 12 (bs 332 0xfebaaaababbfaaffbfbfeabfaffbfabababbfeaaaaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2214 : LOp :=
  .run [.go [] 0] 12 (bs 336 0xfebaaaababbfaaffbfbfeabfaffbfabababbfeaabfaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2215 : LOp :=
  .run [.go [] 0] 12 (bs 340 0xfebaaaababbfaaffbfbfeabfaffbfabababbfefeaabaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2216 : LOp :=
  .run [.go [] 0] 12 (bs 344 0xfebaaaababbfaaffbfbfeabfaffbfabababbfefeafebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2217 : LOp :=
  .run [.go [] 0, .lev 30 my112] 12 (bs 52 0xfebafeaababab) 12

def nl183 : List LOp :=
  [no2174, no2175, no2176, no2177, no2178, no2179, no2180, no2181, no2182, no2183, no2184, no2185, no2186, no2187, no2188, no2189, no2190, no2191, no2192, no2193, no2194,
    no2195, no2196, no2197, no2198, no2199, no2200, no2201, no2202, no2203, no2204, no2205, no2206, no2207, no2208, no2209, no2210, no2211, no2212, no2213, no2214,
    no2215, no2216, no2217, no483, no484, no485, no486, no487, no488, no489]

def nk107 : Kind :=
  .fast nl183 nl10 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def nc313 : Cell :=
  ⟨[], 0, ns1022, [.go [1, 1] 0, .go [] 0, .go [] 0, .go [1, 0] 2, .go [] 0, .go [] 0, .go [1] 2, .go [] 0, .go [] 0], .turn (bs 58 0x2feffaaffbfabab) ns1023 np227 [1]
    ns1024 ns1025 1 ns1026 nk107⟩

def ns1027 : List Bool :=
  bs 106 0x2abfaffbfbfebafebfabafeffab

def ns1028 : List Bool :=
  bs 76 0xfeababfbfebaafeffab

def np376 : List Op :=
  (List.flatten [gs 5, [.ink 2 iy20, .go [2] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 1 iy19], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc314 : Cell :=
  ⟨[], 0, ns1027, [.go [] 0, .go [] 0, .go [1, 1, 1, 0] 2], .turn (bs 32 0xaaffbfab) ns1028 np376 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1029 : List Bool :=
  bs 106 0x2abfaffbfbfebaafffeafebabab

def ns1030 : List Bool :=
  bs 86 0x2abfaffbfbfebafebfbfab

def np377 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 18, [.lev 10 my14], gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]])

def nc315 : Cell :=
  ⟨[1], 0, ns1029, (gs 5), .turn (bs 40 0xaaffbfabab) ns1030 np377 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def np378 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 18, [.lev 10 my13], gs 3, [.ink 1 iy1, .lev 1 my2], gs 3, [.ink 1 iy0], gs 6, [.lev 4
    my3, .go [] 0, .go [1] 0], gs 3, [.ink 1 iy0], gs 6, [.ink 2 iy0], gs 3])

def na86 : SlowC :=
  ⟨ns999, np378, [2, 3, 3], ns949, ns950, 7, ns951, nl174⟩

def np379 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 18])

def ns1031 : List Bool :=
  bs 146 0x2feaeffaffaaeaeaebfabafffaeabfaaaabab

def ny116 : Key :=
  ⟨nm4, false, ns1031, 141⟩

def np380 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9, [.go [1] 0, .lev 6 my3], gs 3, [.ink 1 iy1], gs 20, [.lev 11 my1, .go [] 0, .go [1, 1, 1] 0, .go
    [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy0], gs 13, [.go [0] 2, .lev 8 my21], gs 15, [.go [] 1, .lev 9 my1], gs 4, [.go [] 2], gs 5, [.ink 1 iy136], gs 5, [.go [] 1,
    .ink 1 iy16], gs 7, [.ink 1 iy16, .go [] 0, .go [1] 2], gs 8, [.lev 6 my3, .go [] 0]])

def na87 : SlowC :=
  ⟨ns1000, np380, [1], (bs 52 0xfffbfbfbfffbf), (bs 46 0x1f07ffff07ff), 0, (bs 46 0x2feaeaafeaeb), nl175⟩

def np381 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9, [.go [1] 0]])

def ns1032 : List Bool :=
  bs 192 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeafffaaabab

def ny117 : Key :=
  ⟨nm0, false, ns1032, 142⟩

def np382 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy0], gs 4, [.ink 1 iy1], gs 8, [.ink 2 iy6], gs 3, [.go [1] 2, .ink 2 iy18], gs 8])

def na88 : SlowC :=
  ⟨ns1001, np382, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def ns1033 : List Bool :=
  bs 166 0x2aabbfebaeabfefeffaebaaffaefeffaebfafeffab

def ns1034 : List Bool :=
  bs 130 0x2aabbfebaeabfefeffaffaaeaffaefeab

def np383 : List Op :=
  (List.flatten [gs 3, [.go [1] 0], gs 3, [.go [1] 0, .ink 2 iy71, .go [] 0, .go [1] 0], gs 5, [.ink 1 iy11], gs 5, [.go [2] 2, .ink 2 iy0, .go [] 0, .go [] 0, .ink 1
    iy1], gs 3, [.go [1] 2], gs 9, [.go [] 1], gs 8, [.lev 12 my1, .go [] 0, .go [1] 2], gs 3])

def nc316 : Cell :=
  ⟨[], 0, ns1033, [.go [1] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns1034 np383 [1] ns65 ns66 0 ns67 nk9⟩

def ns1035 : List Bool :=
  bs 158 0x2aabbfebaeabfefeffaffaaeaffaeaefefebabab

def ns1036 : List Bool :=
  bs 132 0xaaaeffaebaaffbfbfebfebfbfabfaaaab

def np384 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .lev 3 my3, .lev 1 my3], gs 17, [.go [1] 0, .lev 10 my14, .go [] 0, .go [1] 1, .go [] 0, .go [1] 2], gs 19, [.go [] 1, .lev 13 my1], gs
    3, [.ink 1 iy5], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc317 : Cell :=
  ⟨[1, 1, 1], 0, ns1035, (gs 8), .turn (bs 58 0x2feffaaffbfabab) ns1036 np384 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1037 : List Bool :=
  bs 156 0xaaaeffaebaaffbfbfebfeababfebababafeffab

def ns1038 : List Bool :=
  bs 136 0xaaaeffaebaaffbfbfebfeabbfaaaaaabab

def np385 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 6, [.lev 4 my3, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 iy4, .go [] 0, .go [] 1], gs 5])

def ns1039 : List Bool :=
  bs 92 0xfeafefffebfffbfbfeabfeb

def ns1040 : List Bool :=
  bs 94 0x1f7c7ffc07ff7f01fc01fc1f

def ns1041 : List Bool :=
  bs 110 0x3faefeaebfebbfeaefeffaaffaeb

def no2218 : LOp :=
  .run [.go [] 0, .ink 2 iy16] 12 (bs 68 0xfebbfabaffaefffeb) 12

def no2219 : LOp :=
  .far 5 (bs 101 0xfbfbefef8fff80fbffefe0f80) [4] (bs 132 0xbfaabfebaaababaafebfeabfebabaeaeb)

def no2220 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbfaabfebaaababaafebfeabfebabaffaeb) 12

def no2221 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabfebaaababaafebfeabfebfffaffaeb) 12

def no2222 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfaabfebaaabfebaafebfffaaaabbfaffaeb) 12

def no2223 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbfaabfebaaabfebaafebfffafeaabbfaffaeb) 12

def no2224 : LOp :=
  .run [.go [] 0, .ink 2 iy145] 12 (bs 106 0x2fffaafffeabaaffaebfbfefeab) 12

def no2225 : LOp :=
  .run [.go [] 0] 12 (bs 110 0x2fffaafffeabaaffaebfbfefefeb) 12

def no2226 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x2fffaafffeabaaffaffbfbfefeaeb) 12

def no2227 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x2fffaafffeabaaffaffbfbfefffaeb) 12

def no2228 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2fffaafffeabaafffebffffaaeffaeb) 12

def no2229 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2fffafeafffaaaebfbfeffbfaaeffaeb) 12

def no2230 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2fffafeafffaaaffbfbfebfbfaaeffaeb) 12

def no2231 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2fffafeafffaaaffbfbfffbfbfaaeffaeb) 12

def no2232 : LOp :=
  .run [.go [] 0, .ink 2 iy146] 12 (bs 90 0x2fffafeafffbfafebffebab) 12

def no2233 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2fffafeafffbfafebffebfeb) 12

def no2234 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x2fffafefebfbfbffeffaabfeb) 12

def no2235 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x2fffafefebfbfbffefffeabfeb) 12

def no2236 : LOp :=
  .run [.go [] 0, .ink 1 iy1] 12 (bs 84 0xbffebfbffefffaeafebab) 12

def no2237 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbffebfbffefffaeafebfeb) 12

def no2238 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbffebfbffeffffeaafebfeb) 12

def no2239 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbffebfbffeffffffaafebfeb) 12

def no2240 : LOp :=
  .far 0 (bs 89 0xf80fbffe000003fffe0f80) [4] (bs 120 0xbfaabfebaafffaafebaeffaafebfeb)

def no2241 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbffeabfebafeffaafebfeffaafebfeb) 12

def no2242 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbffeabfebafeffaafffafeffaafebfeb) 12

def no2243 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbffeabfebafeffaaffffefeffaafebfeb) 12

def no2244 : LOp :=
  .far 0 (bs 125 0xf80fbffe03ff83f83e03ff80f8fff80) [2] (bs 140 0xfebbfebfabfafeaeabfaeaefeffaafebfeb)

def no2245 : LOp :=
  .run [.go [] 0, .ink 1 iy35, .ink 1 iy2] 12 (bs 62 0x3faeffafeafebfab) 12

def no2246 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeffafeafebffeb) 12

def no2247 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faefffeaaafffbfeb) 12

def no2248 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faefffeaafeabfbfeb) 12

def no2249 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faefffeaafebfbfbfeb) 12

def no2250 : LOp :=
  .run [.go [] 0, .ink 1 iy0] 12 (bs 58 0x3faefffffaafeab) 12

def no2251 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x3faefffffaafefeb) 12

def no2252 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faefffffafefeaeb) 12

def no2253 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faefffffafefffaeb) 12

def no2254 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaaffaeaaaaafeaeffaeb) 10

def no2255 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaaffaeaaaafefeaeffaeb) 12

def no2256 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 60 0xbfaabfebaafeaab) 12

def nl184 : List LOp :=
  [no2218, no2219, no2220, no2221, no2222, no2223, no2224, no2225, no2226, no2227, no2228, no2229, no2230, no2231, no2232, no2233, no2234, no2235, no2236, no2237, no2238,
    no2239, no2240, no2241, no2242, no2243, no2244, no2245, no2246, no2247, no2248, no2249, no2250, no2251, no2252, no2253, no2254, no2255, no2256, no2132, no2133,
    no2134, no2135, no2136, no2137]

def nk108 : Kind :=
  .fast nl184 nl26 (bs 46 0x2fffaafffeab) 1 6 2

def nc318 : Cell :=
  ⟨[1, 1, 1], 0, ns1037, (gs 3), .turn (bs 32 0xaaffbfab) ns1038 np385 [1, 3] ns1039 ns1040 2 ns1041 nk108⟩

def ns1042 : List Bool :=
  bs 168 0xaaaeffaebaaffbfbfebaeabfebbfbfebfeafebabab

def ns1043 : List Bool :=
  bs 136 0xaaaeffaebaaffbfbfebfeababfebabbfab

def np386 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy72], gs 6, [.ink 2 iy7], gs 5, [.go [1] 0, .lev 4 my3, .go [] 0, .go [1] 0, .go [] 0, .go [1] 0], gs 5, [.ink 2 iy11], gs 5, [.go [2] 2,
    .ink 2 iy0, .go [] 0, .go [] 0, .ink 1 iy1], gs 3, [.go [1] 2], gs 9, [.go [] 1], gs 8, [.lev 12 my1, .go [] 0, .go [1] 2], gs 3])

def nc319 : Cell :=
  ⟨[1], 0, ns1042, (List.flatten [gs 4, [.go [1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns1043 np386 [1] ns65 ns66 0 ns67 nk9⟩

def ns1044 : List Bool :=
  bs 128 0xaaaeffaebaaffbfbfebaeabfebbfbfeb

def np387 : List Op :=
  (List.flatten [gs 29, [.go [1] 0, .lev 16 my27], gs 11, [.go [1, 1, 1, 0] 2, .ink 1 iy134], gs 4, [.ink 2 iy7], gs 10])

def na89 : SlowC :=
  ⟨ns1018, np387, [1], ns942, ns943, 1, ns944, nl173⟩

def np388 : List Op :=
  (List.flatten [gs 29, [.go [1] 0]])

def ns1045 : List Bool :=
  bs 128 0xaaffaefeffaaffafeaaffabaaaaabfab

def ny118 : Key :=
  ⟨nm14, false, ns1045, 120⟩

def np389 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy87, .go [] 0, .go [1] 0], gs 4, [.ink 1 iy6], gs 4, [.lev 3 my3], gs 5, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy10], gs 4, [.go
    [1, 1] 0, .ink 1 iy20, .go [] 0, .go [0] 2], gs 22, [.lev 13 my13, .go [] 0, .go [] 0, .lev 2 my3], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy91], gs 3, [.ink 1
    iy7, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy1], gs 3, [.go [] 1, .go [] 0, .go [1] 2, .ink 1 iy15], gs 9])

def na90 : SlowC :=
  ⟨ns1019, np389, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def np390 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy87, .go [] 0, .go [1] 0], gs 4, [.ink 1 iy6], gs 4])

def ns1046 : List Bool :=
  bs 180 0xaaffaaffaefeaeffbfbfaffaefeffafebfabaaafeffab

def ny119 : Key :=
  ⟨nm0, false, ns1046, 134⟩

def ns1047 : List Bool :=
  bs 136 0xaaffbfbfebbfbfefeaeaeffaebfafeffab

def ns1048 : List Bool :=
  bs 104 0xaaffbfbfebbfbfeaaaffaefeab

def np391 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0], gs 5, [.ink 2 iy46], gs 16, [.lev 9 my3, .go [] 0, .go [] 0]])

def ns1049 : List Bool :=
  bs 70 0x2bffffaafffbfbfaff

def ns1050 : List Bool :=
  bs 74 0x3faeaebfbfefefebfeb

def no2257 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaffbfbfefefebfeb) 12

def no2258 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3ffeaaffbfbfefefebfeb) 12

def no2259 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3ffffaaffbfbfefefebfeb) 12

def no2260 : LOp :=
  .run [.go [] 0] 12 (bs 114 0x3faeaabfaeffaaffbfbfefefebfeb) 9

def no2261 : LOp :=
  .run [.go [] 0] 12 (bs 118 0x3faefebfbfeffaaffbfbfefefebfeb) 12

def no2262 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faeaaaaeaefeabafeffaaffbfbfefefebfeb) 9

def no2263 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeaaaaeaefeabfefeffaaffbfbfefefebfeb) 12

def no2264 : LOp :=
  .run [.go [] 0, .ink 1 iy147] 12 (bs 52 0xfebafeaababab) 12

def nl185 : List LOp :=
  [no2257, no2258, no2259, no2260, no2261, no2262, no2263, no2264, no483, no484, no485, no486, no487, no488, no489]

def nk109 : Kind :=
  .fast nl185 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc320 : Cell :=
  ⟨[], 0, ns1047, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns1048 np391 [0] ns1049 (bs 58 0x1f01f07ff01fff0) 2 ns1050 nk109⟩

def ns1051 : List Bool :=
  bs 132 0xaaffbfbfebbfbfeaaaffaeaefefebabab

def ns1052 : List Bool :=
  bs 106 0x2abfefeffaefeffafffabfaaaab

def np392 : List Op :=
  (List.flatten [gs 4, [.lev 3 my3], gs 7, [.go [1, 1] 0, .lev 5 my3], gs 3, [.go [0, 3] 3, .go [] 1], gs 3, [.go [] 1, .go [] 1], gs 7, [.go [] 1, .ink 2 iy144], gs 5,
    [.go [] 1, .ink 2 iy0], gs 3, [.go [1] 2], gs 3])

def nc321 : Cell :=
  ⟨[1, 1], 0, ns1051, (gs 8), .turn (bs 58 0x2feffaaffbfabab) ns1052 np392 [1] ns489 ns490 0 ns491 nk56⟩

def ns1053 : List Bool :=
  bs 130 0x2abfefeffaefeffaaabfebababafeffab

def ns1054 : List Bool :=
  bs 110 0x2abfefeffaefeffaabfaaaaaabab

def np393 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 6, [.lev 4 my3, .go [] 0, .go [1] 0, .ink 1 iy27, .ink 1 iy6]])

def nc322 : Cell :=
  ⟨[1, 1], 0, ns1053, (gs 3), .calm (bs 32 0xaaffbfab) ns1054 np393⟩

def ns1055 : List Bool :=
  bs 138 0x2abfefeffaefeffbfababbfebfeafebabab

def ns1056 : List Bool :=
  bs 110 0x2abfefeffaefeffaaabfebabbfab

def np394 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1] 0], gs 3, [.ink 1 iy72], gs 5, [.go [0] 2], gs 17])

def ns1057 : List Bool :=
  bs 172 0xfebffeffaefffbfbfeabfefeafebaebaebaebaebaeb

def ns1058 : List Bool :=
  bs 166 0x1f7df7df7df7df7df7dffffc7ffc07ff01fc1fdfff

def ns1059 : List Bool :=
  bs 166 0x2afebfebbfefeffaaffaaaabaebaebaebaebaebaeb

def no2265 : LOp :=
  .run [.go [] 0] 12 (bs 162 0x3ebfebbfefeffaaffaaafebaebaebaebaebaebaeb) 13

def no2266 : LOp :=
  .run [.go [] 0] 12 (bs 166 0x3ebfebbfefeffaaffbfaaaebaebaebaebaebaebaeb) 12

def no2267 : LOp :=
  .run [.go [] 0] 12 (bs 170 0x3ebfebbfefeffaaffbfabfaebaebaebaebaebaebaeb) 12

def no2268 : LOp :=
  .run [.go [] 0] 12 (bs 190 0x2fffafeffabbfefeffaaffaaaabaebaebaebaebaebaebaeb) 10

def no2269 : LOp :=
  .run [.go [] 0] 12 (bs 194 0x2fffafeffabbfefeffaaffaaafebaebaebaebaebaebaebaeb) 12

def no2270 : LOp :=
  .run [.go [] 0] 12 (bs 198 0x2fffafeffabbfefeffaaffbfaaaebaebaebaebaebaebaebaeb) 12

def no2271 : LOp :=
  .run [.go [] 0] 12 (bs 202 0x2fffafeffabbfefeffaaffbfabfaebaebaebaebaebaebaebaeb) 12

def no2272 : LOp :=
  .far 0 (bs 195 0x3efbefbefbefbefbefbefbefbffff8fff80ffe3f83ffe0f80) [4] (bs 226 0x2feaaffaeaaaebfabbfefeffaaffaaaabaebaebaebaebaebaebaebaeb)

def no2273 : LOp :=
  .run [.go [] 0] 12 (bs 230 0x2feaaffaeaaaebfabbfefeffaaffaaafebaebaebaebaebaebaebaebaeb) 12

def no2274 : LOp :=
  .run [.go [] 0] 12 (bs 234 0x2feaaffaeaaaebfabbfefeffaaffbfaaaebaebaebaebaebaebaebaebaeb) 12

def no2275 : LOp :=
  .run [.go [] 0] 12 (bs 238 0x2feaaffaeaaaebfabbfefeffaaffbfabfaebaebaebaebaebaebaebaebaeb) 12

def no2276 : LOp :=
  .run [.go [] 0] 12 (bs 242 0x2feaaffaeaaaffbfabbfefeffaaffaaaabaebaebaebaebaebaebaebaebaeb) 12

def no2277 : LOp :=
  .run [.go [] 0] 12 (bs 246 0x2feaaffaeaaaffbfabbfefeffaaffaaafebaebaebaebaebaebaebaebaebaeb) 12

def no2278 : LOp :=
  .run [.go [] 0] 12 (bs 250 0x2feaaffaeaaaffbfabbfefeffaaffbfaaaebaebaebaebaebaebaebaebaebaeb) 12

def no2279 : LOp :=
  .run [.go [] 0] 12 (bs 254 0x2feaaffaeaaaffbfabbfefeffaaffbfabfaebaebaebaebaebaebaebaebaebaeb) 12

def no2280 : LOp :=
  .run [.go [] 0] 12 (bs 258 0x2feaaffaebfaaffbfabbfefeffaaffaaaabaebaebaebaebaebaebaebaebaebaeb) 12

def no2281 : LOp :=
  .run [.go [] 0] 12 (bs 262 0x2feaaffaebfaaffbfabbfefeffaaffaaafebaebaebaebaebaebaebaebaebaebaeb) 12

def no2282 : LOp :=
  .run [.go [] 0] 12 (bs 266 0x2feaaffaebfaaffbfabbfefeffaaffbfaaaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2283 : LOp :=
  .run [.go [] 0] 12 (bs 270 0x2feaaffaebfaaffbfabbfefeffaaffbfabfaebaebaebaebaebaebaebaebaebaebaeb) 12

def no2284 : LOp :=
  .run [.go [] 0, .lev 23 my45] 12 (bs 46 0x2fffaafffeab) 12

def nl186 : List LOp :=
  [no2265, no2266, no2267, no2268, no2269, no2270, no2271, no2272, no2273, no2274, no2275, no2276, no2277, no2278, no2279, no2280, no2281, no2282, no2283, no2284]

def nk110 : Kind :=
  .fast nl186 nl26 (bs 46 0x2fffaafffeab) 1 6 2

def nc323 : Cell :=
  ⟨[1], 0, ns1055, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns1056 np394 [1] ns1057 ns1058 0 ns1059 nk110⟩

def ns1060 : List Bool :=
  bs 98 0x2abfefeffaefeffbfababbfeb

def np395 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1, .lev 1 my2], gs 3, [.ink 1 iy0], gs 6, [.lev 4 my3, .go [] 0, .go [1] 0], gs 3, [.ink 1 iy0], gs 6, [.ink 2 iy0], gs 3])

def na91 : SlowC :=
  ⟨ns1031, np395, [2, 3, 3], ns949, ns950, 7, ns951, nl174⟩

def ns1061 : List Bool :=
  bs 108 0xbfabbfebfeabababaffffffbfeb

def ny120 : Key :=
  ⟨nm6, false, ns1061, 132⟩

def ns1062 : List Bool :=
  bs 78 0x2abfebbfbfebfafeffab

def np396 : List Op :=
  (List.flatten [gs 9, [.go [1] 2], gs 3])

def ns1063 : List Bool :=
  bs 106 0x3ffeaaaffaeffbfabfaebaebaeb

def ns1064 : List Bool :=
  bs 100 0x7df7df7df7dffffc7f7f07c1f

def ns1065 : List Bool :=
  bs 108 0xbfafeababbfeaaaaebaebaebaeb

def nk111 : Kind :=
  .third ⟨bs 60 0xbfafeababbfeaaa, bs 86 0x2aefebfaaeaeffbfabfaeb, bs 85 0xfbefbffff8fefe0f83efe⟩ [] 6

def nc324 : Cell :=
  ⟨[], 0, ns1062, [.go [1, 1, 0] 2, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 52 0xfeabababfeaab) np396 [1] ns1063 ns1064 1 ns1065 nk111⟩

def ns1066 : List Bool :=
  bs 80 0xfeabababafefefebabab

def no2285 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feabaaaeaabfaeb) 12

def no2286 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2feabaaaefeaabaeb) 12

def no2287 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x2feabaaaefeafebaeb) 12

def no2288 : LOp :=
  .run [.go [] 0, .lev 4 my3] 12 (bs 36 0xbfaaeafeb) 12

def no2289 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xbfafeaaaeb) 12

def no2290 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xbfafeabfaeb) 12

def no2291 : LOp :=
  .far 0 (bs 37 0xfbefff83e) [1] (bs 44 0xbfaaeaabaeb)

def nl187 : List LOp :=
  [no2285, no2286, no2287, no2288, no2289, no2290, no2291]

def nk112 : Kind :=
  .third ⟨bs 26 0x2feabaa, bs 52 0xabbfafeabfaeb, bs 51 0x3efbefff83efe⟩ nl187 1

def nc325 : Cell :=
  ⟨[1, 0], 2, ns1066, (gs 9), .turn (bs 58 0x2feffaaffbfabab) (bs 58 0x3ffebfaafefeaab) [.go [] 0] [1] (bs 56 0xfffafeabfbfabf) (bs 50 0x1f7ffff7ffc1f) 1 (bs 58
    0x2feabaaaeaaaaeb) nk112⟩

def ns1067 : List Bool :=
  bs 78 0x3faaeaeaebfabafeffab

def np397 : List Op :=
  (List.flatten [[.go [] 0, .go [] 1], gs 4, [.ink 2 iy5, .go [] 0, .go [] 1], gs 7, [.ink 2 iy15], gs 9, [.go [] 1, .lev 6 my3], gs 4, [.go [1] 2, .ink 2 iy7, .go []
    0]])

def nc326 : Cell :=
  ⟨[1, 0], 2, ns1067, (gs 3), .turn (bs 32 0xaaffbfab) (bs 58 0x3ffefebfbfeffab) np397 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1068 : List Bool :=
  bs 80 0xaaffaefefffeafebabab

def nc327 : Cell :=
  ⟨[1], 0, ns1068, (List.flatten [[.go [1, 0] 2], gs 4]), .turn (bs 40 0xaaffbfabab) (bs 58 0x3faaeaeaebfbfab) (List.flatten [gs 3, [.go [1] 2]]) [1] ns683 ns684 1 ns685
    nk75⟩

def np398 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 20, [.lev 11 my1, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy0], gs 13, [.go [0] 2, .lev 8 my21], gs
    15, [.go [] 1, .lev 9 my1], gs 4, [.go [] 2], gs 5, [.ink 1 iy136], gs 5, [.go [] 1, .ink 1 iy16], gs 7, [.ink 1 iy16, .go [] 0, .go [1] 2], gs 8, [.lev 6 my3, .go []
    0]])

def na92 : SlowC :=
  ⟨ns1032, np398, [1], (bs 52 0xfffbfbfbfffbf), (bs 46 0x1f07ffff07ff), 0, (bs 46 0x2feaeaafeaeb), nl175⟩

def np399 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 20])

def ns1069 : List Bool :=
  bs 166 0x2abfeabfebbfabbfefefebfebbfbfebfaffffebfab

def ny121 : Key :=
  ⟨nm2, false, ns1069, 129⟩

def np400 : List Op :=
  (List.flatten [gs 11, [.go [1, 1, 1, 0] 2, .ink 1 iy134], gs 4, [.ink 2 iy7], gs 10])

def na93 : SlowC :=
  ⟨ns1045, np400, [1], ns942, ns943, 1, ns944, nl173⟩

def no2292 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfbfaeaababaaaebaebaebaebaeb) 12

def nl188 : List LOp :=
  [no1997, no1998, no1999, no2292]

def ny122 : Key :=
  ⟨nm10, true, (bs 22 0x2fefeb), 120⟩

def ns1070 : List Bool :=
  bs 194 0x2feaeffaebaaffbfabbfefeffbfbfebaaffbfbfebfafeffab

def ns1071 : List Bool :=
  bs 170 0x2feaeffaebaaffbfabbfefeffbfbfebafebfabfeaab

def np401 : List Op :=
  (List.flatten [gs 17, [.go [1] 0, .lev 10 my31], gs 25, [.go [1] 0], gs 24, [.lev 26 my113], gs 6, [.ink 1 iy6], gs 3, [.go [2, 3] 2, .go [] 0, .go [] 0, .ink 2 iy7,
    .go [] 0, .go [] 1], gs 4, [.ink 2 iy0], gs 4, [.ink 1 iy16], gs 3, [.go [1] 2, .lev 3 my3, .go [] 0]])

def nc328 : Cell :=
  ⟨[], 0, ns1070, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns1071 np401 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1072 : List Bool :=
  bs 198 0x2feaeffaebaaffbfabbfefeffbfbfebafebfabafefefebabab

def ns1073 : List Bool :=
  bs 168 0xbfabbfebaeabfefffaffaaaaafeffaeaabfeafeaab

def np402 : List Op :=
  (List.flatten [gs 6, [.lev 4 my3], gs 5, [.ink 1 iy0], gs 5, [.ink 2 iy18, .go [] 0, .go [] 0, .lev 2 my21], gs 6, [.go [1] 0], gs 24, [.lev 17 my8], gs 6, [.ink 1
    iy6], gs 3, [.go [2, 3] 2, .go [] 0, .go [] 0, .ink 2 iy7, .go [] 0, .go [] 1], gs 4, [.ink 2 iy0], gs 4, [.ink 1 iy16], gs 3, [.go [1] 2, .lev 3 my3, .go [] 0]])

def nc329 : Cell :=
  ⟨[], 0, ns1072, (List.flatten [[.go [1, 1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns1073 np402 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1074 : List Bool :=
  bs 196 0xbfabbfebaeabfefeaeffbfbfefeffaebfafeaebfabafeffab

def ns1075 : List Bool :=
  bs 168 0xbfabbfebaeabfefffaebfffffeffaffbfabafeffab

def np403 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy1], gs 12, [.ink 1 iy148, .go [] 0, .go [1] 0], gs 30, [.lev 17 my114], gs 6, [.ink 1 iy6], gs 3, [.go [2, 3] 2, .go [] 0, .go [] 0, .ink
    2 iy7, .go [] 0, .go [] 1], gs 4, [.ink 2 iy0], gs 4, [.ink 1 iy16], gs 3, [.go [1] 2, .lev 3 my3, .go [] 0]])

def nc330 : Cell :=
  ⟨[], 0, ns1074, [.go [] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) ns1075 np403 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1076 : List Bool :=
  bs 196 0xbfabbfebaeabfefeaeffbfbfefeffaeabfefefffeafebabab

def ns1077 : List Bool :=
  bs 176 0xbfabbfebaeabfefeaeffbfbfefeffaebfafeaebfbfab

def np404 : List Op :=
  (List.flatten [gs 5, [.go [1] 0, .ink 1 iy48], gs 25, [.go [1] 0], gs 24, [.lev 26 my113], gs 6, [.ink 1 iy6], gs 3, [.go [2, 3] 2, .go [] 0, .go [] 0, .ink 2 iy7, .go
    [] 0, .go [] 1], gs 4, [.ink 2 iy0], gs 4, [.ink 1 iy16], gs 3, [.go [1] 2, .lev 3 my3, .go [] 0]])

def nc331 : Cell :=
  ⟨[1], 0, ns1076, (gs 5), .turn (bs 40 0xaaffbfabab) ns1077 np404 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1078 : List Bool :=
  bs 122 0x2feaeffaebaaffbfabbfefeffbfbfeb

def np405 : List Op :=
  (List.flatten [gs 5, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy10], gs 4, [.go [1, 1] 0, .ink 1 iy20, .go [] 0, .go [0] 2], gs 22, [.lev 13 my13, .go [] 0, .go []
    0, .lev 2 my3], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy91], gs 3, [.ink 1 iy7, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy1], gs 3, [.go [] 1, .go [] 0, .go [1]
    2, .ink 1 iy15], gs 9])

def na94 : SlowC :=
  ⟨ns1046, np405, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def np406 : List Op :=
  (List.flatten [gs 5, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 iy10], gs 4, [.go [1, 1] 0, .ink 1 iy20, .go [] 0, .go [0] 2], gs 22])

def ns1079 : List Bool :=
  bs 106 0x3fafefffaaeaffaeabfaaefeaab

def ny123 : Key :=
  ⟨nm4, false, ns1079, 130⟩

def ns1080 : List Bool :=
  bs 132 0xbfbfaffaaffaeabfeabfebaebfafeffab

def ns1081 : List Bool :=
  bs 104 0xbfbfaffaaffaeabfebfabfaaab

def np407 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 my2], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [2] 2, .go [] 0, .go [] 0, .ink 2 iy19], gs 6, [.lev 4 my2], gs 9])

def nc332 : Cell :=
  ⟨[], 0, ns1080, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns1081 np407 [1] ns331 ns332 1 ns333 nk39⟩

def ns1082 : List Bool :=
  bs 132 0xbfbfaffaaffaeabfebfaabfefefebabab

def ns1083 : List Bool :=
  bs 112 0xbfbfaffaaffaffaaabfaabffebab

def np408 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 3, [.ink 1 iy10], gs 8, [.ink 2 iy19, .go [] 0, .go [1] 0], gs 8, [.lev 6 my3], gs 3, [.go [1, 2] 2, .go [] 0, .go [] 0, .go
    [1] 3, .ink 2 iy6], gs 7, [.ink 2 iy0], gs 6, [.go [1] 2, .ink 2 iy0], gs 3, [.go [1] 2, .go [] 0]])

def nc333 : Cell :=
  ⟨[1], 0, ns1082, (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0]]), .turn (bs 40 0xaaffbfabab) ns1083 np408 [1] ns399 ns400 4 ns401 nk45⟩

def ns1084 : List Bool :=
  bs 130 0x2fefebfeabfebaaffafeaaffabafeffab

def ns1085 : List Bool :=
  bs 82 0x2abfeabfefeffaaffbfab

def ns1086 : List Bool :=
  bs 72 0xbfbfaffafeaaffbfab

def nc334 : Cell :=
  ⟨[1], 0, ns1084, (List.flatten [[.go [] 0, .go [] 0, .go [1] 0], gs 4, [.go [1] 0]]), .turn ns1085 ns1086 (List.flatten [gs 3, [.go [1, 1, 2] 2, .ink 1 iy44], gs 3])
    [1] (bs 60 0xfffafeaeffbffeb) (bs 54 0x1f7c7f07df001f) 1 ns89 nk13⟩

def ns1087 : List Bool :=
  bs 134 0x2fefebfeabfebaaffaaffaebfeafebabab

def ns1088 : List Bool :=
  bs 110 0x2fefebfeabfebaaffafeaaffbfab

def np409 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .ink 1 iy44], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [2] 2, .go [] 0, .go [] 0, .ink 2 iy19], gs 6, [.lev 4 my2], gs 9])

def nc335 : Cell :=
  ⟨[1], 0, ns1087, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) ns1088 np409 [1] ns331 ns332 1 ns333 nk39⟩

def ns1089 : List Bool :=
  bs 94 0x2fefebfeabfebaaffaaffaeb

def np410 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy0], gs 6, [.lev 4 my3, .go [] 0, .go [1] 0], gs 3, [.ink 1 iy0], gs 6, [.ink 2 iy0], gs 3])

def na95 : SlowC :=
  ⟨ns1061, np410, [2, 3, 3], ns949, ns950, 7, ns951, nl174⟩

def ns1090 : List Bool :=
  bs 82 0x2feaeffaffaaeaefebfab

def ny124 : Key :=
  ⟨nm0, false, ns1090, 120⟩

def ns1091 : List Bool :=
  bs 70 0x2feffaeafebafeffab

def nc336 : Cell :=
  ⟨[], 0, ns1091, (List.flatten [gs 3, [.go [1, 2] 2]]), .turn (bs 48 0xaaffaaffbfab) (bs 48 0xfebfffaefeab) np165 [1] ns49 ns50 0 ns51 nk8⟩

def ns1092 : List Bool :=
  bs 74 0x2feffaebfaaafebabab

def ns1093 : List Bool :=
  bs 66 0x3faffbffeabfaaeff

def ns1094 : List Bool :=
  bs 68 0xbfaaeffaafeabbfeb

def no2293 : LOp :=
  .far 0 (bs 61 0xf8fe0fbffe3f83e) [1] (bs 68 0xbfaaeffaafeabbfeb)

def nl189 : List LOp :=
  [no2293]

def nk113 : Kind :=
  .fast [] nl189 (bs 68 0xbfaaeffaafeabbfeb) 0 0 1

def nc337 : Cell :=
  ⟨[], 0, ns1092, (List.flatten [gs 3, [.go [1, 2] 2]]), .turn (bs 40 0xaaffbfabab) (bs 60 0xfebfeaeaaffbfab) (gs 3) [1] ns1093 (bs 60 0x7c7f07dfff1fc1f) 1 ns1094 nk113⟩

def ns1095 : List Bool :=
  bs 72 0xbfbfebaafffafeffab

def np411 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 2] 2], gs 3, [.go [1] 3, .go [] 0, .go [] 0, .ink 2 iy6], gs 4, [.go [1] 2, .go [1] 2, .go [] 0, .go [] 0, .ink 1 iy16], gs 5])

def nc338 : Cell :=
  ⟨[], 0, ns1095, (List.flatten [[.go [1, 1] 0], gs 3]), .turn (bs 32 0xaaffbfab) (bs 48 0xbfbfffbffeab) np411 [1] ns394 ns395 2 ns396 nk44⟩

def ns1096 : List Bool :=
  bs 72 0xbfbfebabffefebabab

def ns1097 : List Bool :=
  bs 124 0xffffefeffbfbfeffbfeabfaffbfabab

def ns1098 : List Bool :=
  bs 119 0x7f7f07ff01f7ffc07ffc07ff01ffc0

def ns1099 : List Bool :=
  bs 128 0xfebbfefeffbfbfebfbfeabfaffbfabab

def ns1100 : List Bool :=
  bs 132 0xfebbfefeffbfbfffbfbfeabfaffbfabab

def ns1101 : List Bool :=
  bs 160 0xfebaaaabfebafeaebffebabbfbfeabfaffbfabab

def ns1102 : List Bool :=
  bs 68 0xbfbfeabfaffbfabab

def ns1103 : List Bool :=
  bs 92 0xfebaaaabfebafeaebffebab

def nl190 : List LOp :=
  [no508, no509, no510, no511, no512, no513, no514, no515, no516, no517, no518, no519, no520, no521, no522, no523, no524, no525, no526, no527, no528, no529, no530, no531,
    no532, no533, no534, no535, no536, no537, no538, no539, no540, no541, no542, no543, no544, no545, no546, no547, no548, no549, no550, no551, no552, no553, no554,
    no555, no556]

def nk114 : Kind :=
  .fast nl190 nl20 (bs 80 0xbfaabfebaaabbfbffeab) 2 3 1

def nc339 : Cell :=
  ⟨[1], 0, ns1096, (List.flatten [[.go [1, 2] 2], gs 4, [.go [1] 3, .go [] 0]]), .cross ns1097 [1] ns1098 (.go 2) ns1099 [.q 14 ns1100 14, .q 14 ns1101 11] 997 0 ns1102
    ns1103 nk114⟩

def np412 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy0], gs 13, [.go [0] 2, .lev 8 my21], gs 15, [.go [] 1, .lev 9 my1], gs 4, [.go []
    2], gs 5, [.ink 1 iy136], gs 5, [.go [] 1, .ink 1 iy16], gs 7, [.ink 1 iy16, .go [] 0, .go [1] 2], gs 8, [.lev 6 my3, .go [] 0]])

def na96 : SlowC :=
  ⟨ns1069, np412, [1], (bs 52 0xfffbfbfbfffbf), (bs 46 0x1f07ffff07ff), 0, (bs 46 0x2feaeaafeaeb), nl175⟩

def np413 : List Op :=
  (List.flatten [[.go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy0], gs 13, [.go [0] 2]])

def ns1104 : List Bool :=
  bs 122 0x3fafeabafeaaffaaffbffebaaabaaab

def ny125 : Key :=
  ⟨nm10, false, ns1104, 130⟩

def ns1105 : List Bool :=
  bs 78 0x2feffaeabfebfafeffab

def np414 : List Op :=
  (List.flatten [gs 9, [.go [1, 2] 2, .lev 6 my3], gs 9])

def ns1106 : List Bool :=
  bs 84 0xfebfefffaafeabfaebaeb

def ns1107 : List Bool :=
  bs 78 0x1f7df7df7ffdfff1fc1f

def ns1108 : List Bool :=
  bs 86 0x2feabbfeaabaaaebaebaeb

def nk115 : Kind :=
  .third ⟨bs 50 0x2feabbfeaabaa, bs 76 0xabbfaaeffaafeabfaeb, bs 75 0x3efbefffbffe3f83efe⟩ [] 4

def nc340 : Cell :=
  ⟨[], 0, ns1105, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 54 0x2feffaebffeaab) np414 [1] ns1106 ns1107 1 ns1108 nk115⟩

def ns1109 : List Bool :=
  bs 82 0x2feffaebfafefefebabab

def ns1110 : List Bool :=
  bs 80 0xfeaafeaabaebfabfeaab

def np415 : List Op :=
  (List.flatten [gs 18, [.lev 10 my31, .go [] 0, .go [] 1, .ink 1 iy1], gs 6, [.go [1] 2, .ink 1 iy6, .go [] 0, .go [1] 2, .go [] 0]])

def nc341 : Cell :=
  ⟨[], 0, ns1109, (List.flatten [[.go [1, 1, 2] 2, .go [] 0, .go [] 0, .go [1] 3], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns1110 np415 [1] (bs 54 0x3ffeaafffefeff) (bs
    48 0x7c07ff7f07c0) 4 ns46 nk7⟩

def ns1111 : List Bool :=
  bs 80 0xbfbfebafebfabafeffab

def ns1112 : List Bool :=
  bs 80 0xfeaaaaaaeaebaafeffab

def np416 : List Op :=
  (List.flatten [gs 6, [.ink 2 iy28], gs 4, [.lev 3 my3], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc342 : Cell :=
  ⟨[], 0, ns1111, [.go [] 0, .go [] 0, .go [1, 1, 2, 3] 3], .turn (bs 32 0xaaffbfab) ns1112 np416 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1113 : List Bool :=
  bs 80 0xbfbfebaafffeafebabab

def np417 : List Op :=
  (List.flatten [gs 3, [.go [1, 2] 2, .ink 1 iy7], gs 9])

def nc343 : Cell :=
  ⟨[1], 0, ns1113, (gs 5), .turn (bs 40 0xaaffbfabab) (bs 60 0xbfbfebafebfbfab) np417 [1] ns1106 ns1107 1 ns1108 nk115⟩

def nl191 : List LOp :=
  [no271, no272, no273, no274, no21]

def nl192 : List LOp :=
  [no271, no272, no273, no274, no21, no811, no812, no813, no814, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16, no17, no18, no19, no671]

def ns1114 : List Bool :=
  bs 224 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebaeaabfebafeffab

def ns1115 : List Bool :=
  bs 200 0xaafebfebbfbfebaeaababbfeabfebaafeabfebaabffffeabab

def nc344 : Cell :=
  ⟨[], 0, ns1114, [.go [] 0, .go [] 0, .go [1] 0], .calm (bs 32 0xaaffbfab) ns1115 (List.flatten [[.go [] 0, .go [1] 0], gs 5, [.go [1] 0, .ink 1 iy149, .ink 1 iy69, .ink
    2 iy0, .ink 1 iy2]])⟩

def ns1116 : List Bool :=
  bs 228 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebaeafebaaafebabab

def ns1117 : List Bool :=
  bs 204 0xaafebfebbfbfebaeaababbfeabfebaafeababbfffaaaaaebfab

def np418 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy0], gs 10, [.lev 6 my3], gs 5, [.ink 2 iy7], gs 9, [.go [1] 0], gs 3, [.go [1, 1] 0], gs 31, [.go [1, 1, 1] 0], gs 24, [.lev 36 my115],
    gs 3, [.go [1] 2, .ink 1 iy10], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 iy27], gs 3, [.ink 1 iy1], gs 3, [.go [] 1, .ink 2 iy18], gs 4, [.go [1] 2, .ink 2 iy7, .go
    [] 0]])

def nc345 : Cell :=
  ⟨[], 0, ns1116, (gs 4), .turn (bs 40 0xaaffbfabab) ns1117 np418 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1118 : List Bool :=
  bs 226 0x2abfaffaefeffaebaaaeaeffaaffaeabfaaeaeffaebaaaefffafeffab

def ns1119 : List Bool :=
  bs 206 0x2abfaffaefeffaebaaaeaeffaaffaeabfaaeaeffaffaafebfeab

def np419 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.ink 1 iy1, .go [] 0, .go [1] 0], gs 8, [.ink 1 iy84, .go [] 0, .go [1, 1] 0, .ink 1 iy18, .ink
    1 iy69, .ink 2 iy0, .ink 1 iy2]])

def nc346 : Cell :=
  ⟨[], 0, ns1118, (List.flatten [[.go [1] 0], gs 3]), .calm (bs 32 0xaaffbfab) ns1119 np419⟩

def ns1120 : List Bool :=
  bs 226 0x2abfaffaefeffaebaaaeaeffaaffaeabfaaeaeffaebaaafffefebabab

def ns1121 : List Bool :=
  bs 200 0xaafebfebbfbfebaeaababbfeabfebaafeababbfebaebffeaab

def np420 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3, .go [] 0, .go [1, 1] 0], gs 17, [.go [1, 1] 0], gs 12, [.lev 17 my44], gs 35, [.go [1, 1, 1] 0, .lev 19 my64], gs 24, [.lev
    13 my13, .go [] 0, .go [] 0, .ink 1 iy18], gs 9, [.go [0] 2, .lev 6 my3], gs 5, [.go [1] 2, .ink 2 iy0, .go [] 0, .ink 1 iy5, .go [] 0]])

def nc347 : Cell :=
  ⟨[1], 0, ns1120, (gs 6), .turn (bs 50 0x2abfaffbfabab) ns1121 np420 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1122 : List Bool :=
  bs 170 0x2abfaffaefeffaebaaaeaeffaaffaeabfaaeaeffaeb

def np421 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .lev 2 my3], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy91], gs 3, [.ink 1 iy7, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy1], gs 3,
    [.go [] 1, .go [] 0, .go [1] 2, .ink 1 iy15], gs 9])

def na97 : SlowC :=
  ⟨ns1079, np421, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def ns1123 : List Bool :=
  bs 88 0xfebfbffeababfebaafefeb

def ny126 : Key :=
  ⟨nm0, false, ns1123, 120⟩

def np422 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 3, [.ink 1 iy0], gs 6, [.ink 2 iy0], gs 3])

def na98 : SlowC :=
  ⟨ns1090, np422, [2, 3, 3], ns949, ns950, 7, ns951, nl174⟩

def no2294 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xfebaaaabababaabfaabfaaefeffaaaabaebaebaebaebaebaebaeb) 9

def nl193 : List LOp :=
  [no2001, no2002, no2003, no2004, no2005, no2006, no2007, no2008, no2009, no2010, no2011, no2012, no2013, no2014, no2015, no2016, no2017, no2018, no2019, no2020, no2021,
    no2022, no2023, no2024, no2025, no2026, no2027, no2028, no2029, no2030, no2031, no2032, no2033, no2034, no2035, no2036, no2037, no2038, no2294]

def ns1124 : List Bool :=
  bs 90 0x3faeaaaaeaeaeaafeaafeab

def ny127 : Key :=
  ⟨nm4, true, ns1124, 128⟩

def ns1125 : List Bool :=
  bs 214 0x2feffaaffaafeabbfeabfaffaaffaebbfbfebaefeffaebfafeffab

def ns1126 : List Bool :=
  bs 178 0x2feffaaffaafeabbfeabfaffafeaaffabaabfffaefeab

def np423 : List Op :=
  (List.flatten [gs 9, [.ink 2 iy15], gs 3, [.ink 1 iy1], gs 5, [.ink 1 iy0], gs 10, [.lev 6 my116], gs 9, [.go [1] 0, .lev 6 my3], gs 6, [.go [1, 2] 2, .go [] 0, .go []
    0, .ink 2 iy15], gs 6, [.ink 1 iy111, .go [] 0]])

def nc348 : Cell :=
  ⟨[], 0, ns1125, [.go [1] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns1126 np423 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50 0x3faeffaaabfeb)
    nk52⟩

def ns1127 : List Bool :=
  bs 206 0x2feffaaffaafeabbfeabfaffafeaaffabaabfffaeaefefebabab

def np424 : List Op :=
  (gs 14)

def ns1128 : List Bool :=
  bs 168 0xbfbfeabfeabfaaeffaafebfebfabfaafebfbffeaab

def np425 : List Op :=
  (List.flatten [gs 10, [.lev 6 my3], gs 8, [.ink 2 iy19, .go [] 0, .go [] 0, .ink 1 iy5], gs 10, [.lev 6 my3], gs 9, [.go [1] 0, .lev 6 my3], gs 6, [.go [1, 2] 2, .go []
    0, .go [] 0, .ink 2 iy15], gs 6, [.ink 1 iy111, .go [] 0]])

def nc349 : Cell :=
  ⟨[1, 1, 1], 0, ns1127, np424, .turn ns763 ns1128 np425 [1] (bs 40 0xffffefeaff) (bs 34 0x1f1ffffc0) 2 (bs 50 0x3faeffaaabfeb) nk52⟩

def ns1129 : List Bool :=
  bs 204 0xbfbfeabfeabfaaeffaafebfebfaabfeaeaafffebababafeffab

def ns1130 : List Bool :=
  bs 184 0xbfbfeabfeabfaaeffaafebfebfaabfeaeafeaaaaaaabab

def np426 : List Op :=
  (List.flatten [gs 3, [.ink 1 iy1], gs 6, [.lev 4 my3], gs 15, [.go [1, 1] 0, .lev 9 my85], gs 5, [.go [1] 0, .go [1, 2] 2], gs 3, [.ink 2 iy37], gs 6, [.ink 2 iy0, .go
    [] 0]])

def ns1131 : List Bool :=
  bs 80 0xfebfefeaafffbfabbfff

def ns1132 : List Bool :=
  bs 74 0x1f7f7c007ffc1f1fc1f

def ns1133 : List Bool :=
  bs 82 0x2fefebaafffaaeffaeaeb

def no2295 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2fefebaafffaaeffaffaeb) 12

def no2296 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faefffaffaaeabfaeaaffaeb) 11

def no2297 : LOp :=
  .run [.go [] 0, .ink 2 iy28] 12 (bs 48 0xfebbffebfeab) 12

def nl194 : List LOp :=
  [no2295, no2296, no2297, no1990, no1991, no1992, no1993, no1994, no1995, no1996, no888, no889, no890, no891, no892, no893, no894, no895, no896, no897, no898, no899,
    no900, no901, no902, no903, no904, no905, no906, no907, no908, no909, no910, no911, no912, no913, no914, no915, no916, no917, no918, no919, no920, no921, no922,
    no923, no924, no925, no926, no927, no928, no929, no930, no931, no932, no933, no934, no935, no936, no937, no938, no939, no940, no941, no942, no943, no944, no945,
    no946, no947, no948, no949, no950, no951, no952, no953, no954, no955, no956, no483, no484, no485, no486, no487, no488, no489]

def nk116 : Kind :=
  .fast nl194 nl10 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def nc350 : Cell :=
  ⟨[1, 1, 1], 0, ns1129, (gs 3), .turn (bs 32 0xaaffbfab) ns1130 np426 [1] ns1131 ns1132 1 ns1133 nk116⟩

def ns1134 : List Bool :=
  bs 216 0xbfbfeabfeabfaaeffaafebfeabfebaefeffaebbfbfebfeafebabab

def ns1135 : List Bool :=
  bs 184 0xbfbfeabfeabfaaeffaafebfebfaabfeaeaafffebabbfab

def np427 : List Op :=
  (List.flatten [gs 6, [.ink 1 iy0], gs 4, [.ink 1 iy1], gs 4, [.ink 1 iy2], gs 3, [.ink 1 iy1], gs 4, [.ink 2 iy18, .go [1] 0, .go [] 0, .go [] 0, .ink 2 iy7], gs 9,
    [.go [1] 0], gs 3, [.go [1, 2] 2], gs 12, [.lev 14 my19], gs 6, [.ink 2 iy0, .go [] 0]])

def nc351 : Cell :=
  ⟨[1], 0, ns1134, (List.flatten [gs 4, [.go [1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) ns1135 np427 [1] ns1131 ns1132 1 ns1133 nk116⟩

def ns1136 : List Bool :=
  bs 176 0xbfbfeabfeabfaaeffaafebfeabfebaefeffaebbfbfeb

def np428 : List Op :=
  (List.flatten [gs 15, [.go [] 1, .lev 9 my1], gs 4, [.go [] 2], gs 5, [.ink 1 iy136], gs 5, [.go [] 1, .ink 1 iy16], gs 7, [.ink 1 iy16, .go [] 0, .go [1] 2], gs 8,
    [.lev 6 my3, .go [] 0]])

def na99 : SlowC :=
  ⟨ns1104, np428, [1], (bs 52 0xfffbfbfbfffbf), (bs 46 0x1f07ffff07ff), 0, (bs 46 0x2feaeaafeaeb), nl175⟩

def np429 : List Op :=
  (List.flatten [gs 15, [.go [] 1]])

def ns1137 : List Bool :=
  bs 108 0xfffafeffaeaeafeffafefeaebab

def ny128 : Key :=
  ⟨nm2, false, ns1137, 120⟩

def ns1138 : List Bool :=
  bs 76 0xfffaafeabfefeffaaff

def ns1139 : List Bool :=
  bs 70 0x1f1fff01ffc7ffdfff

def ns1140 : List Bool :=
  bs 70 0x2aabaaffbfbfeabfeb

def no2298 : LOp :=
  .run [.go [] 0, .ink 1 iy41] 12 (bs 10 0x3eb) 13

def nl195 : List LOp :=
  [no2298, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, no267, no268]

def nk117 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl195 1

def nc352 : Cell :=
  ⟨[], 0, (bs 54 0x2aabfebafeffab), [.go [] 0, .go [] 0, .go [2] 2], .turn (bs 32 0xaaffbfab) (bs 48 0xfebffffeabab) (List.flatten [[.go [] 0, .go [1] 3], gs 3]) [1]
    ns1138 ns1139 0 ns1140 nk117⟩

def np430 : List Op :=
  (List.flatten [gs 5, [.ink 1 iy0], gs 9, [.go [] 1, .lev 6 my3], gs 4, [.go [1] 2, .ink 2 iy7, .go [] 0]])

def nc353 : Cell :=
  ⟨[], 0, (bs 58 0x2afebaaafebabab), [.go [] 0, .go [] 1, .go [] 0, .go [] 1], .turn (bs 40 0xaaffbfabab) (bs 46 0x3faaaaaebfab) np430 [1] (bs 26 0x3ffeabf) (bs 20
    0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def np431 : List Op :=
  (List.flatten [gs 3, [.go [1, 3] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.ink 1 iy1, .go [] 0, .go [] 1], gs 3, [.go [] 1, .ink 1 iy6], gs 4, [.go [1] 2, .ink 2 iy7,
    .go [] 0]])

def nc354 : Cell :=
  ⟨[], 0, (bs 56 0xaaaefffafeffab), (List.flatten [[.go [1] 1], gs 3]), .turn (bs 32 0xaaffbfab) (bs 42 0x3faafebfeab) np431 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs
    20 0xaaaeb) nk0⟩

def nc355 : Cell :=
  ⟨[1], 0, (bs 56 0xaaafffefebabab), (gs 6), .turn (bs 50 0x2abfaffbfabab) (bs 30 0x2bffeaab) (List.flatten [gs 9, [.go [1] 2, .lev 6 my3, .go [] 0]]) [1] (bs 26
    0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def np432 : List Op :=
  (List.flatten [gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy91], gs 3, [.ink 1 iy7, .go [] 0, .go [] 0, .go [] 1, .ink 1 iy1], gs 3, [.go [] 1, .go [] 0, .go [1] 2,
    .ink 1 iy15], gs 9])

def na100 : SlowC :=
  ⟨ns1123, np432, [1], ns498, (bs 56 0x7df7df7dffffc0), 2, ns499, nl92⟩

def ns1141 : List Bool :=
  bs 206 0x2feffbfbfebaaffaefeaeffaeabfefeffbfabbfebaebfafeffab

def ns1142 : List Bool :=
  bs 178 0x2feffbfbfebaaffaefeaeffaeabfefeffbffebabfaaab

def np433 : List Op :=
  (List.flatten [gs 13, [.go [1, 1, 1, 1, 1, 2] 2], gs 20, [.lev 18 my30, .go [] 0, .go [1] 3, .ink 1 iy18], gs 36, [.lev 19 my38, .go [] 0, .go [] 0, .lev 2 my3, .go []
    0, .go [] 1], gs 12, [.lev 8 my1], gs 3, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.go [] 1, .ink 1 iy10], gs 5, [.go [] 1, .ink 1 iy10], gs 3, [.go [1] 2,
    .ink 2 iy18]])

def nc356 : Cell :=
  ⟨[], 0, ns1141, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) ns1142 np433 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1143 : List Bool :=
  bs 206 0x2feffbfbfebaaffaefeaeffaeabfefeffbffebaabfefefebabab

def ns1144 : List Bool :=
  bs 190 0x2feffbfbfebaaffaefeaeffaebfaffffefebbfaaabffebab

def np434 : List Op :=
  (List.flatten [gs 4, [.ink 1 iy10], gs 4, [.go [1, 1, 1, 1, 1, 2, 3] 3], gs 6, [.ink 2 iy42], gs 10, [.lev 6 my21], gs 10, [.lev 6 my2], gs 28, [.lev 15 my13], gs 5,
    [.ink 2 iy7], gs 10, [.lev 6 my3], gs 3, [.go [1] 2, .ink 2 iy18]])

def nc357 : Cell :=
  ⟨[1], 0, ns1143, (gs 6), .turn (bs 40 0xaaffbfabab) ns1144 np434 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns1145 : List Bool :=
  bs 204 0xbfbfefeffaeabfebbfabbfebaaffbfbfefffaeaaffabafeffab

def ns1146 : List Bool :=
  bs 150 0x3faffabafffafffeababbfebbfeaafeaaaebab

def np435 : List Op :=
  (List.flatten [gs 4, [.go [1] 3, .go [] 0, .go [] 0, .ink 1 iy34], gs 34, [.lev 18 my38, .go [] 0, .go [] 0, .lev 2 my3, .go [] 0, .go [] 1], gs 12, [.lev 8 my1], gs 3,
    [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.go [] 1, .ink 1 iy10], gs 5, [.go [] 1, .ink 1 iy10], gs 3, [.go [1] 2, .ink 2 iy18]])

def nc358 : Cell :=
  ⟨[1], 0, ns1145, (List.flatten [gs 8, [.go [1, 1, 1, 1, 1, 2] 2]]), .turn ns137 ns1146 np435 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1147 : List Bool :=
  bs 208 0xbfbfefeffaeabfebbfabbfebaaffbfbfefeaeffaebfeafebabab

def ns1148 : List Bool :=
  bs 184 0xbfbfefeffaeabfebbfabbfebaaffbfbfefffaeaaffbfab

def np436 : List Op :=
  (List.flatten [gs 4, [.go [1, 1, 1, 1, 1, 2] 2], gs 5, [.ink 1 iy43, .go [] 0, .go [1] 3, .ink 1 iy18], gs 36, [.lev 19 my38, .go [] 0, .go [] 0, .lev 2 my3, .go [] 0,
    .go [] 1], gs 12, [.lev 8 my1], gs 3, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.go [] 1, .ink 1 iy10], gs 5, [.go [] 1, .ink 1 iy10], gs 3, [.go [1] 2,
    .ink 2 iy18]])

def nc359 : Cell :=
  ⟨[1], 0, ns1147, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) ns1148 np436 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def nl196 : List LOp :=
  [no2040, no2041, no2042, no2043, no2044, no2045, no2046, no2047, no2048, no2049, no2050, no2051, no2052, no2053, no2054, no2055, no2056, no2057, no2058, no2059, no2060,
    no2061, no2062, no2063, no2064, no2065, no2066, no2067, no2068, no2069, no2070, no2071, no2072, no2073, no2074, no2075, no2076, no2077, .run [.go [] 0] 12 (bs 32
    0xfffaafeb) 12, no1804, no1805, no1806, no1807, no1808, no1809, no1810, no1811, no1812, no3, no4, no5, no6, no7, no8, no9, no10, no11, no12, no13, no14, no15, no16,
    no17, no18, no19, no20, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, no21]

def no2299 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xfffaaabbfbfeabfefefeababbfeaaaaebaebaebaebaebaebaebaebaeb) 12

def nl197 : List LOp :=
  [no2040, no2041, no2042, no2043, no2044, no2045, no2046, no2047, no2048, no2049, no2050, no2051, no2052, no2053, no2054, no2055, no2056, no2057, no2058, no2059, no2060,
    no2061, no2062, no2063, no2064, no2065, no2066, no2067, no2068, no2069, no2070, no2071, no2072, no2073, no2074, no2075, no2076, no2299]

def nm33 : Mark :=
  ⟨bs 92 0xbfbfeabfefefeababbfeaaa, bs 96 0xbfbfeabfefefeababbfeaabf, bs 94 0x2feffaaffbfbfaaeaeffbfaa, bs 98 0x2feffaaffbfbfaaeaeffbfabf⟩

def ny129 : Key :=
  ⟨nm33, true, (bs 28 0xfffaaab), 120⟩

def ns1149 : List Bool :=
  bs 94 0x2feaeffaebbfbfebfafeffab

def ns1150 : List Bool :=
  bs 66 0x2fffaeaaffabfeaab

def np437 : List Op :=
  (gs 17)

def ns1151 : List Bool :=
  bs 128 0xbfffffeabfaaeffbfabfaebaebaebaeb

def ns1152 : List Bool :=
  bs 144 0x7df7df7df7df7dffffc7f07dfff01fc7ffc0

def ns1153 : List Bool :=
  bs 184 0xfebaaaababbfeabfeffaafeabbfeaaaaebaebaebaebaeb

def no2300 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebaaaababbfeabfeffaafeabbfeaabfaebaebaebaebaeb) 12

def no2301 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebaaaababbfeabfeffaafeabbfefeaabaebaebaebaebaeb) 12

def no2302 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebaaaababbfeabfeffaafeabbfefeafebaebaebaebaebaeb) 12

def no2303 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebaaaababbfebfafeffaafeabbfeaaaaebaebaebaebaebaeb) 12

def no2304 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xfebaaaababbfebfafeffaafeabbfeaabfaebaebaebaebaebaeb) 12

def no2305 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xfebaaaababbfebfafeffaafeabbfefeaabaebaebaebaebaebaeb) 12

def no2306 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xfebaaaababbfebfafeffaafeabbfefeafebaebaebaebaebaebaeb) 12

def no2307 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xfebaaaababbfebffefeffaafeabbfeaaaaebaebaebaebaebaebaeb) 12

def no2308 : LOp :=
  .run [.go [] 0] 12 (bs 220 0xfebaaaababbfebffefeffaafeabbfeaabfaebaebaebaebaebaebaeb) 12

def no2309 : LOp :=
  .run [.go [] 0] 12 (bs 224 0xfebaaaababbfebffefeffaafeabbfefeaabaebaebaebaebaebaebaeb) 12

def no2310 : LOp :=
  .run [.go [] 0] 12 (bs 228 0xfebaaaababbfebffefeffaafeabbfefeafebaebaebaebaebaebaebaeb) 12

def no2311 : LOp :=
  .run [.go [] 0] 12 (bs 232 0xfebafeaabfebabfbfefeffaafeabbfeaaaaebaebaebaebaebaebaebaeb) 12

def no2312 : LOp :=
  .run [.go [] 0] 12 (bs 236 0xfebafeaabfebabfbfefeffaafeabbfeaabfaebaebaebaebaebaebaebaeb) 12

def no2313 : LOp :=
  .run [.go [] 0] 12 (bs 240 0xfebafeaabfebabfbfefeffaafeabbfefeaabaebaebaebaebaebaebaebaeb) 12

def no2314 : LOp :=
  .run [.go [] 0] 12 (bs 244 0xfebafeaabfebabfbfefeffaafeabbfefeafebaebaebaebaebaebaebaebaeb) 12

def no2315 : LOp :=
  .run [.go [] 0] 12 (bs 248 0xfebafeaabfebbfbfbfefeffaafeabbfeaaaaebaebaebaebaebaebaebaebaeb) 12

def no2316 : LOp :=
  .run [.go [] 0] 12 (bs 252 0xfebafeaabfebbfbfbfefeffaafeabbfeaabfaebaebaebaebaebaebaebaebaeb) 12

def no2317 : LOp :=
  .run [.go [] 0] 12 (bs 256 0xfebafeaabfebbfbfbfefeffaafeabbfefeaabaebaebaebaebaebaebaebaebaeb) 12

def no2318 : LOp :=
  .run [.go [] 0] 12 (bs 260 0xfebafeaabfebbfbfbfefeffaafeabbfefeafebaebaebaebaebaebaebaebaebaeb) 12

def no2319 : LOp :=
  .run [.go [] 0, .lev 20 my83] 12 (bs 60 0xfebfefefeababab) 12

def nl198 : List LOp :=
  [no2300, no2301, no2302, no2303, no2304, no2305, no2306, no2307, no2308, no2309, no2310, no2311, no2312, no2313, no2314, no2315, no2316, no2317, no2318, no2319, no1318,
    no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333, no1334, no1335, no1336, no1337, no1338,
    no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465, no466, no467, no468, no469, no470,
    no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488, no489]

def nk118 : Kind :=
  .fast nl198 nl10 (bs 60 0xbfaabfebaaabfeb) 4 6 2

def nc360 : Cell :=
  ⟨[], 0, ns1149, [.go [1, 1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns1150 np437 [2, 3, 3] ns1151 ns1152 5 ns1153 nk118⟩

def ns1154 : List Bool :=
  bs 94 0x2fffaeaaffabafefefebabab

def ns1155 : List Bool :=
  bs 94 0x3ffffafeaaabffebfbfefeab

def np438 : List Op :=
  (List.flatten [gs 10, [.go [] 1, .go [] 0, .ink 2 iy150], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc361 : Cell :=
  ⟨[1], 0, ns1154, (List.flatten [[.go [2, 3] 2], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns1155 np438 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1156 : List Bool :=
  bs 92 0xbffebaabfeaebfabafeffab

def ns1157 : List Bool :=
  bs 94 0x3ffffafeaaaababfaebfebab

def np439 : List Op :=
  (List.flatten [gs 10, [.go [] 1, .ink 1 iy97], gs 8, [.lev 5 my3], gs 5, [.go [1] 2, .lev 4 my3, .go [] 0]])

def nc362 : Cell :=
  ⟨[1], 0, ns1156, [.go [] 0, .go [] 0, .go [2, 3] 2], .turn (bs 32 0xaaffbfab) ns1157 np439 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1158 : List Bool :=
  bs 96 0xbfabbfebaefefffeafebabab

def ns1159 : List Bool :=
  bs 72 0xbffebaabfeaebfbfab

def ns1160 : List Bool :=
  bs 86 0x2ffffffaafeabbfefeaeff

def ns1161 : List Bool :=
  bs 102 0x1f1fc1ffc7f07dfff01fc7ffc0

def ns1162 : List Bool :=
  bs 142 0x3faeaaaaeaeffaaffbfeabfaaeffbfabbfeb

def no2320 : LOp :=
  .run [.go [] 0] 12 (bs 146 0x3faeaaaaeaeffafebfbfeabfaaeffbfabbfeb) 12

def no2321 : LOp :=
  .run [.go [] 0] 12 (bs 150 0x3faeaaaaeaeffafffbfbfeabfaaeffbfabbfeb) 12

def no2322 : LOp :=
  .run [.go [] 0] 12 (bs 154 0x3faebfaaaffaeafeffbfbfeabfaaeffbfabbfeb) 12

def no2323 : LOp :=
  .run [.go [] 0] 12 (bs 158 0x3faebfaaaffaefefeffbfbfeabfaaeffbfabbfeb) 12

def no2324 : LOp :=
  .run [.go [] 0, .ink 1 iy151] 12 (bs 60 0xfebfefefeababab) 12

def nl199 : List LOp :=
  [no2320, no2321, no2322, no2323, no2324, no1318, no1319, no1320, no1321, no1322, no1323, no1324, no1325, no1326, no1327, no1328, no1329, no1330, no1331, no1332, no1333,
    no1334, no1335, no1336, no1337, no1338, no1339, no1340, no1341, no1342, no1343, no1344, no1345, no1346, no457, no458, no459, no460, no461, no462, no463, no464, no465,
    no466, no467, no468, no469, no470, no471, no472, no473, no474, no475, no476, no477, no478, no479, no480, no481, no482, no483, no484, no485, no486, no487, no488,
    no489]

def nk119 : Kind :=
  .fast nl199 nl10 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def nc363 : Cell :=
  ⟨[1], 0, ns1158, (List.flatten [[.go [1] 0], gs 4]), .turn (bs 40 0xaaffbfabab) ns1159 (gs 5) [2, 3, 3] ns1160 ns1161 5 ns1162 nk119⟩

def np440 : List Op :=
  (List.flatten [gs 4, [.go [] 2], gs 5, [.ink 1 iy136], gs 5, [.go [] 1, .ink 1 iy16], gs 7, [.ink 1 iy16, .go [] 0, .go [1] 2], gs 8, [.lev 6 my3, .go [] 0]])

def na101 : SlowC :=
  ⟨ns1137, np440, [1], (bs 52 0xfffbfbfbfffbf), (bs 46 0x1f07ffff07ff), 0, (bs 46 0x2feaeaafeaeb), nl175⟩

def np441 : List Op :=
  (List.flatten [gs 4, [.go [] 2], gs 5, [.ink 1 iy136], gs 5, [.go [] 1, .ink 1 iy16], gs 7, [.ink 1 iy16, .go [] 0, .go [1] 2], gs 8])

def ny130 : Key :=
  ⟨nm0, false, (bs 54 0x3ffefefefffeab), 120⟩

def ns1163 : List Bool :=
  bs 216 0xbfbfeabfebbfbfeabfebaaffaaffbfababbfaffaeabfebfafeffab

def ns1164 : List Bool :=
  bs 192 0xbfbfeabfebbfbfeabfebaaffaaffbfababbfaffaebffeaab

def np442 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 my3], gs 10, [.lev 6 my2], gs 9, [.go [1] 0], gs 20, [.lev 16 my27], gs 3, [.go [1, 1] 0, .ink 1 iy7], gs 3, [.go [1, 1, 1, 2]
    2], gs 5, [.ink 2 iy19], gs 17])

def ns1165 : List Bool :=
  bs 152 0xfebfefffbfbfaaeaeffaafeabfaebaebaebaeb

def ns1166 : List Bool :=
  bs 146 0x1f7df7df7df7df7ffdfff1fdfc1f07ff1fc1f

def ns1167 : List Bool :=
  bs 154 0x2feabbfefefeababbfeaabaaaebaebaebaebaeb

def nk120 : Kind :=
  .third ⟨bs 94 0x2feabbfefefeababbfeaabaa, bs 120 0xabbfaaeffbfbfaaeaeffaafeabfaeb, bs 119 0x3efbefffbffe3fbf83e0ffe3f83efe⟩ [] 8

def nc364 : Cell :=
  ⟨[], 0, ns1163, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns1164 np442 [1] ns1165 ns1166 1 ns1167 nk120⟩

def ns1168 : List Bool :=
  bs 220 0xbfbfeabfebbfbfeabfebaaffaaffbfababbfaffaebfafefefebabab

def ns1169 : List Bool :=
  bs 182 0x2feffaaffaefeffaaffaeabfeabfeaaaffaffbfabfeaab

def np443 : List Op :=
  (List.flatten [gs 26, [.lev 14 my23], gs 7, [.go [1, 1] 0, .lev 5 my3], gs 3, [.go [1] 0], gs 4, [.go [1, 1, 1, 1, 2] 2, .ink 2 iy6], gs 12, [.lev 7 my3], gs 7, [.ink 1
    iy16], gs 6, [.ink 2 iy0], gs 3])

def ns1170 : List Bool :=
  bs 88 0xfffbfaaaeabffebffebfeb

def ns1171 : List Bool :=
  bs 82 0x1f7c07c07fff07df7ffff

def ns1172 : List Bool :=
  bs 82 0x2aaaaffafeaaaeaaffaeb

def no2325 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2aaaaffafeaaaffaaffaeb) 12

def no2326 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2aaaaffafebfaaffaaffaeb) 12

def no2327 : LOp :=
  .run [.go [] 0, .ink 2 iy10] 12 (bs 50 0x2abfafeaafeab) 12

def no2328 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2abfafeaafefeb) 12

def no2329 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2abfafeafefeaeb) 12

def no2330 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2abfafeafefffaeb) 12

def no2331 : LOp :=
  .run [.go [] 0, .ink 2 iy7] 12 (bs 36 0xfebaafeab) 11

def no2332 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xfebaafefeb) 12

def no2333 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xfebafefeaeb) 12

def no2334 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfebafefffaeb) 12

def no2335 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfffafeaeffaeb) 12

def no2336 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xffffefeaeffaeb) 12

def no2337 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebaaafebbfefeaeffaeb) 9

def no2338 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebbfafeffbfefeaeffaeb) 12

def no2339 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaababbfaaebfbfefeaeffaeb) 9

def no2340 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaababbfaaffbfbfefeaeffaeb) 12

def no2341 : LOp :=
  .run [.go [] 0, .ink 2 iy91] 12 (bs 52 0xfebafeaababab) 12

def nl200 : List LOp :=
  [no2325, no2326, no2327, no2328, no2329, no2330, no2331, no2332, no2333, no2334, no2335, no2336, no2337, no2338, no2339, no2340, no2341, no483, no484, no485, no486,
    no487, no488, no489]

def nk121 : Kind :=
  .fast nl200 nl10 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def nc365 : Cell :=
  ⟨[], 0, ns1168, (List.flatten [[.go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) ns1169 np443 [1] ns1170 ns1171 0 ns1172 nk121⟩

def ns1173 : List Bool :=
  bs 218 0x2feffaaffaefeffaaffaeabfeabfefeaeaefebfebafebfabafeffab

def ns1174 : List Bool :=
  bs 182 0x2feffaaffaefeffaaffaeabfeabfffaaaeaeffaafeffab

def np444 : List Op :=
  (List.flatten [gs 8, [.ink 2 iy28], gs 8, [.lev 5 my3], gs 3, [.go [1, 1] 0, .lev 3 my3], gs 3, [.go [1] 0], gs 4, [.go [1, 1, 1, 1, 2] 2, .ink 2 iy6], gs 12, [.lev 7
    my3], gs 7, [.ink 1 iy16], gs 6, [.ink 2 iy0], gs 3])

def nc366 : Cell :=
  ⟨[], 0, ns1173, [.go [] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) ns1174 np444 [1] ns1170 ns1171 0 ns1172 nk121⟩

def ns1175 : List Bool :=
  bs 218 0x2feffaaffaefeffaaffaeabfeabfefeaeaefebfebaafffeafebabab

def ns1176 : List Bool :=
  bs 198 0x2feffaaffaefeffaaffaeabfeabfefeaeaefebfebafebfbfab

def np445 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iy7], gs 10, [.lev 6 my2], gs 9, [.go [1] 0], gs 20, [.lev 16 my27], gs 3, [.go [1, 1] 0, .ink 1 iy7], gs 3, [.go [1, 1, 1, 2]
    2], gs 5, [.ink 2 iy19], gs 17])

def nc367 : Cell :=
  ⟨[1], 0, ns1175, (gs 5), .turn (bs 40 0xaaffbfabab) ns1176 np445 [1] ns1165 ns1166 1 ns1167 nk120⟩

def ns1177 : List Bool :=
  bs 162 0x2feffaaffaefeffaaffaeabfeabfefeaeaefebfeb

def ns1178 : List Bool :=
  bs 116 0xbfbfeabfefefeababbfebfafeffab

def ns1179 : List Bool :=
  bs 92 0xbfbfeabfefefeabfebfeaab

def np446 : List Op :=
  (List.flatten [gs 9, [.go [1] 0], gs 3, [.go [1] 0], gs 19, [.go [1, 1, 2] 2, .lev 18 my117], gs 8, [.go [1] 3, .ink 2 iy6], gs 9, [.ink 2 iy15, .go [] 0, .go [1] 2,
    .ink 1 iy18]])

def nc368 : Cell :=
  ⟨[], 0, ns1178, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) ns1179 np446 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def ns1180 : List Bool :=
  bs 120 0xbfbfeabfefefeabfebafefefebabab

def ns1181 : List Bool :=
  bs 104 0xfebfeaffafefeaebbfafefeaab

def ns1182 : List Bool :=
  bs 104 0xfffbfabffeabfeabfafeabbfeb

def ns1183 : List Bool :=
  bs 98 0x1f7c7f07c1f7ffc7ffc07ffff

def ns1184 : List Bool :=
  bs 98 0x2aafeffaaffaafebfaaeffaeb

def no2342 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3efeffaaffaafebfaaeffaeb) 13

def no2343 : LOp :=
  .run [.go [] 0, .ink 2 iy152] 12 (bs 24 0xbfaaab) 10

def nl201 : List LOp :=
  [no2342, no2343, .run [.go [] 0] 12 (bs 28 0xbfaafeb) 12, no1252]

def nk122 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ nl201 0

def nc369 : Cell :=
  ⟨[], 0, ns1180, (List.flatten [[.go [1, 1, 2] 2], gs 8]), .turn (bs 58 0x2feffaaffbfabab) ns1181 (List.flatten [[.go [] 0, .go [] 0, .lev 2 my3], gs 6]) [1] ns1182
    ns1183 0 ns1184 nk122⟩

def ns1185 : List Bool :=
  bs 118 0x2feffaaffbfbfaaffaebfabafeffab

def ns1186 : List Bool :=
  bs 104 0xfebfeaeaafefebfeaabbfeffab

def np447 : List Op :=
  (List.flatten [gs 10, [.ink 2 iy83, .go [] 0, .go [] 0, .lev 2 my3], gs 8])

def nc370 : Cell :=
  ⟨[], 0, ns1185, [.go [] 0, .go [] 0, .go [1, 1, 2] 2], .turn (bs 32 0xaaffbfab) ns1186 np447 [1] ns331 ns332 1 ns333 nk39⟩

def ns1187 : List Bool :=
  bs 118 0x2feffaaffbfbfaaeaefffeafebabab

def ns1188 : List Bool :=
  bs 98 0x2feffaaffbfbfaaffaebfbfab

def np448 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .go [1] 0], gs 4, [.go [1, 1, 2] 2, .ink 1 iy153], gs 8, [.go [1] 3, .ink 2 iy6], gs 9, [.ink 2 iy15, .go [] 0, .go [1] 2, .ink 1
    iy18]])

def nc371 : Cell :=
  ⟨[1], 0, ns1187, (gs 5), .turn (bs 40 0xaaffbfabab) ns1188 np448 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) nk11⟩

def na102 : SlowC :=
  ⟨(bs 54 0x3ffefefefffeab), [.go [] 0], [1], (bs 52 0xfffbfbfbfffbf), (bs 46 0x1f07ffff07ff), 0, (bs 46 0x2feaeaafeaeb), nl175⟩

def nl202 : List LOp :=
  [no2078, no2079, no2080, no2081, no2082, no2083, no2084, no1680, no1681, no1682, no1683, no1684, no1685, no1686, no1687, no1688, no1689, no1690, no1691, no1692, no1693,
    no1694, no1695, no1832]

def ns1189 : List Bool :=
  bs 180 0xaaaeffaebbfbfebaefeffaeabfebbfbfebaebfafeffab

def ns1190 : List Bool :=
  bs 144 0xaaaeffaebbfbfebaefefffeababababfaaab

def np449 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 1] 0], gs 16, [.lev 14 my118], gs 4, [.ink 1 iy1], gs 4, [.ink 1 iy2, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy1], gs 3, [.go [1, 1]
    0, .ink 2 iy18, .ink 1 iy18]])

def nc372 : Cell :=
  ⟨[], 0, ns1189, [.go [1] 0, .go [] 0, .go [1, 1, 1] 0], .calm (bs 32 0xaaffbfab) ns1190 np449⟩

def ns1191 : List Bool :=
  bs 172 0xaaaeffaebbfbfebaefefffeabababaabfefefebabab

def ns1192 : List Bool :=
  bs 156 0xaaaeffaebbfbfebaefefffeabbfbfaaabffebab

def np450 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .ink 1 iy10], gs 10, [.ink 2 iy11], gs 4, [.ink 2 iy7], gs 6, [.lev 4 my3], gs 3, [.ink 1 iy1], gs 4, [.ink 2 iy18, .go [] 0, .go []
    1], gs 8, [.lev 6 my3], gs 3, [.go [1, 3] 2, .go [] 0, .go [] 0, .ink 2 iy0], gs 3, [.ink 1 iy1, .go [] 0, .go [] 1], gs 3, [.go [] 1, .ink 1 iy6], gs 4, [.go [1] 2,
    .ink 2 iy7, .go [] 0]])

def nc373 : Cell :=
  ⟨[1, 1, 1], 0, ns1191, (gs 6), .turn (bs 40 0xaaffbfabab) ns1192 np450 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1193 : List Bool :=
  bs 170 0x2aabbfebaefeffaebbfbfffaaeaeaeaaffabafeffab

def np451 : List Op :=
  (List.flatten [gs 8, [.go [1, 1] 0], gs 5])

def ns1194 : List Bool :=
  bs 128 0xaafebfefeffbfbfeabfefeffaaffbfab

def ns1195 : List Bool :=
  bs 90 0x2afebaabfeaeafeabfaaaab

def np452 : List Op :=
  (List.flatten [gs 4, [.lev 3 my3], gs 15, [.go [] 2, .lev 9 my85, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iy2, .go [] 0]])

def nc374 : Cell :=
  ⟨[1, 1, 1], 0, ns1193, np451, .turn ns1194 ns1195 np452 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) nk0⟩

def ns1196 : List Bool :=
  bs 182 0x2aabbfebaefeffaebbfbfebaaffaefeffaebfeafebabab

def ns1197 : List Bool :=
  bs 150 0x2aabbfebaefeffaebbfbfffaaeaeaeaaffbfab

def np453 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 1] 0], gs 4, [.ink 1 iy154], gs 4, [.ink 1 iy1], gs 4, [.ink 1 iy2, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iy1], gs 3, [.go [1, 1] 0,
    .ink 2 iy18, .ink 1 iy18]])

def nc375 : Cell :=
  ⟨[1], 0, ns1196, (List.flatten [gs 4, [.go [1, 1, 1] 0]]), .calm (bs 40 0xaaffbfabab) ns1197 np453⟩

def ns1198 : List Bool :=
  bs 142 0x2aabbfebaefeffaebbfbfebaaffaefeffaeb

/-! The levels -/

def node0 : Node :=
  ⟨ny0, na0, [], .dig np1, 13, ny1, nc0, nc1, nc2, nc3⟩

def node1 : Node :=
  ⟨ny2, na1, [], .dig np8, 9, ny3, nc4, nc5, nc6, nc7⟩

def node2 : Node :=
  ⟨ny4, na2, [], .dig np11, 11, ny5, nc8, nc9, nc10, nc11⟩

def node3 : Node :=
  ⟨ny6, na3, [], .dig np17, 2, ny7, nc12, nc13, nc14, nc15⟩

def node4 : Node :=
  ⟨ny8, na4, [], .dig np17, 2, ny9, nc12, nc13, nc14, nc15⟩

def node5 : Node :=
  ⟨ny10, na5, [], .dig [], 1, ny11, nc16, nc17, nc18, nc19⟩

def node6 : Node :=
  ⟨ny12, na6, [], .turn (gs 5) [1] ns72 ns73 4 ns74 nl18 990, 3, ny13, nc20, nc21, nc22, nc23⟩

def node7 : Node :=
  ⟨ny1, na7, [], .dig np29, 9, ny14, nc24, nc25, nc26, nc27⟩

def node8 : Node :=
  ⟨ny3, na8, [], .dig np34, 22, ny15, nc28, nc29, nc30, nc31⟩

def node9 : Node :=
  ⟨ny5, na9, [], .dig np40, 6, ny16, nc32, nc33, nc34, nc35⟩

def node10 : Node :=
  ⟨ny7, na10, [], .dig np45, 13, ny17, nc36, nc37, nc38, nc39⟩

def node11 : Node :=
  ⟨ny9, na11, [], .dig np51, 13, ny18, nc36, nc37, nc38, nc39⟩

def node12 : Node :=
  ⟨ny11, na12, [], .dig np53, 21, ny19, nc40, nc41, nc42, nc43⟩

def node13 : Node :=
  ⟨ny13, na13, nl28, .stock nl29 997, 8, ny20, nc44, nc45, nc46, nc47⟩

def node14 : Node :=
  ⟨ny14, na14, [], .dig np57, 5, ny21, nc48, nc49, nc50, nc51⟩

def node15 : Node :=
  ⟨ny15, na15, [], .dig (gs 10), 6, ny22, nc52, nc53, nc54, nc55⟩

def node16 : Node :=
  ⟨ny16, na16, [], .dig np68, 9, ny23, nc56, nc57, nc58, nc59⟩

def node17 : Node :=
  ⟨ny17, na17, [], .dig np74, 5, ny24, nc60, nc61, nc62, nc63⟩

def node18 : Node :=
  ⟨ny18, na18, [], .dig np80, 5, ny25, nc64, nc65, nc66, nc67⟩

def node19 : Node :=
  ⟨ny19, na19, [], .dig np29, 9, ny26, nc68, nc69, nc70, nc71⟩

def node20 : Node :=
  ⟨ny20, na13, nl39, .stock nl40 989, 17, ny27, nc72, nc73, nc74, nc75⟩

def node21 : Node :=
  ⟨ny21, na20, [], .turn np92 [1] (bs 36 0xffffefeff) (bs 30 0x1f01ffc0) 2 (bs 46 0x3faeffbfbfeb) nl43 992, 5, ny28, nc76, nc77, nc78, nc79⟩

def node22 : Node :=
  ⟨ny22, na21, [], .dig np98, 14, ny29, nc16, nc17, nc18, nc19⟩

def node23 : Node :=
  ⟨ny23, na22, [], .dig (gs 10), 6, ny30, nc80, nc81, nc82, nc83⟩

def node24 : Node :=
  ⟨ny24, na23, [], .dig (gs 6), 4, ny31, nc16, nc17, nc18, nc19⟩

def node25 : Node :=
  ⟨ny25, na24, [], .dig np102, 13, ny32, nc84, nc85, nc86, nc87⟩

def node26 : Node :=
  ⟨ny26, na25, [], .dig [.go [] 0, .ink 1 iy2, .go [] 0, .go [1, 1] 0], 3, ny33, nc88, nc89, nc90, nc91⟩

def node27 : Node :=
  ⟨ny27, na13, [], .stock nl47 997, 5, ny34, nc92, nc93, nc94, nc95⟩

def node28 : Node :=
  ⟨ny28, na13, nl48, .stock nl49 998, 3, ny35, nc16, nc17, nc18, nc19⟩

def node29 : Node :=
  ⟨ny29, na26, [], .turn (List.flatten [gs 6, [.ink 1 iy15, .go [] 0]]) [1] ns19 (bs 56 0x7c07f01fdf001f) 2 ns20 nl50 989, 1, ny36, nc96, nc97, nc98, nc99⟩

def node30 : Node :=
  ⟨ny30, na27, [], .dig [.go [] 0, .go [] 0], 2, ny37, nc16, nc17, nc18, nc19⟩

def node31 : Node :=
  ⟨ny31, na28, [], .dig np114, 11, ny38, nc100, nc101, nc102, nc103⟩

def node32 : Node :=
  ⟨ny32, na29, [], .dig [], 1, ny39, nc104, nc105, nc106, nc107⟩

def node33 : Node :=
  ⟨ny33, na30, [], .turn np122 [0] ns61 ns62 2 ns63 nl53 1000, 13, ny40, nc108, nc109, nc110, nc111⟩

def node34 : Node :=
  ⟨ny34, na13, nl55, .stock nl56 990, 3, ny13, nc112, nc113, nc114, nc115⟩

def node35 : Node :=
  ⟨ny35, na13, nl57, .stock nl58 991, 5, ny28, nc116, nc117, nc118, nc119⟩

def node36 : Node :=
  ⟨ny36, na13, nl59, .stock nl60 997, 8, ny41, nc16, nc17, nc18, nc19⟩

def node37 : Node :=
  ⟨ny37, na31, [], .turn [.go [1, 0] 2, .go [] 0, .go [1] 2, .ink 1 iy0, .go [] 0, .go [] 0] [1] (bs 38 0x3ffebfaaff) (bs 32 0x7c7ffc1f) 1 (bs 40 0xbfaaeabfeb) nl61 985,
    5, ny28, nc120, nc121, nc122, nc123⟩

def node38 : Node :=
  ⟨ny38, na32, [], .turn np138 [1] ns36 (bs 58 0x1f7c07f1ffffc1f) 1 ns37 nl63 991, 5, ny28, nc124, nc125, nc126, nc127⟩

def node39 : Node :=
  ⟨ny39, na33, [], .dig np144, 6, ny42, nc128, nc129, nc130, nc131⟩

def node40 : Node :=
  ⟨ny40, na13, nl68, .stock nl69 986, 5, ny34, nc132, nc133, nc134, nc135⟩

def node41 : Node :=
  ⟨ny41, na13, nl71, .stock nl72 985, 5, ny34, nc136, nc137, nc138, nc139⟩

def node42 : Node :=
  ⟨ny42, na34, [], .turn np154 [0, 3] ns56 ns57 0 ns58 nl73 1000, 21, ny43, nc16, nc17, nc18, nc19⟩

def node43 : Node :=
  ⟨ny43, na13, nl74, .stock nl75 994, 8, ny44, nc140, nc141, nc142, nc143⟩

def node44 : Node :=
  ⟨ny44, na13, nl79, .stock nl80 997, 5, ny28, nc144, nc145, nc146, nc147⟩

def node45 : Node :=
  ⟨ny45, na35, [], .dig (gs 8), 5, ny46, nc148, nc149, nc150, nc151⟩

def node46 : Node :=
  ⟨ny47, na36, [], .dig (gs 8), 5, ny48, nc148, nc149, nc150, nc151⟩

def node47 : Node :=
  ⟨ny49, na37, [], .dig np168, 8, ny50, nc16, nc17, nc18, nc19⟩

def node48 : Node :=
  ⟨ny51, na38, [], .turn [.go [] 0] [1] ns479 ns480 0 ns481 nl89 1000, 4, ny52, nc152, nc153, nc154, nc155⟩

def node49 : Node :=
  ⟨ny53, na39, [], .turn np173 [1] ns498 (bs 56 0x7df7df7dffffc0) 2 ns499 nl93 995, 12, ny54, nc156, nc157, nc158, nc159⟩

def node50 : Node :=
  ⟨ny55, na40, [], .dig np179, 11, ny56, nc160, nc161, nc162, nc163⟩

def node51 : Node :=
  ⟨ny57, na41, [], .dig np185, 4, ny58, nc164, nc165, nc166, nc167⟩

def node52 : Node :=
  ⟨ny46, na42, [], .dig np191, 10, ny59, nc16, nc17, nc18, nc19⟩

def node53 : Node :=
  ⟨ny48, na43, [], .dig np191, 10, ny60, nc16, nc17, nc18, nc19⟩

def node54 : Node :=
  ⟨ny50, na44, [], .dig np194, 11, ny61, nc168, nc169, nc170, nc171⟩

def node55 : Node :=
  ⟨ny52, na13, nl99, .stock nl100 991, 5, ny28, nc172, nc173, nc174, nc175⟩

def node56 : Node :=
  ⟨ny54, na13, nl79, .stock nl80 997, 5, ny28, nc176, nc177, nc178, nc179⟩

def node57 : Node :=
  ⟨ny56, na45, [], .turn np206 [1] ns510 ns511 0 ns512 nl102 994, 10, ny62, nc180, nc181, nc182, nc183⟩

def node58 : Node :=
  ⟨ny58, na46, [], .dig (gs 8), 5, ny63, nc16, nc17, nc18, nc19⟩

def node59 : Node :=
  ⟨ny59, na47, [], .dig [.go [] 0, .go [1] 0], 2, ny64, nc148, nc149, nc150, nc151⟩

def node60 : Node :=
  ⟨ny60, na48, [], .dig np214, 21, ny65, nc148, nc149, nc150, nc151⟩

def node61 : Node :=
  ⟨ny61, na49, [], .dig np216, 20, ny66, nc184, nc185, nc186, nc187⟩

def node62 : Node :=
  ⟨ny62, na13, nl105, .stock nl106 997, 4, ny67, nc188, nc189, nc190, nc191⟩

def node63 : Node :=
  ⟨ny63, na50, [], .dig np224, 4, ny68, nc192, nc193, nc194, nc195⟩

def node64 : Node :=
  ⟨ny64, na51, [], .turn np228 [1] ns459 ns460 0 ns461 nl114 990, 5, ny28, nc196, nc197, nc198, nc199⟩

def node65 : Node :=
  ⟨ny65, na52, [], .dig np234, 7, ny69, nc200, nc201, nc202, nc203⟩

def node66 : Node :=
  ⟨ny66, na53, [], .dig np240, 2, ny70, nc204, nc205, nc206, nc207⟩

def node67 : Node :=
  ⟨ny67, na13, nl120, .stock nl121 994, 18, ny27, nc16, nc17, nc18, nc19⟩

def node68 : Node :=
  ⟨ny68, na54, [], .dig np246, 11, ny71, nc4, nc5, nc6, nc7⟩

def node69 : Node :=
  ⟨ny69, na55, [], .turn [.go [] 0, .go [] 1, .go [] 0, .go [] 0] [1, 3] (bs 54 0x3fabfbffebbfeb) (bs 56 0x7df1fdfdf1fc1f) 1 ns473 nl122 988, 17, ny72, nc208, nc209,
    nc210, nc211⟩

def node70 : Node :=
  ⟨ny70, na56, [], .turn (gs 3) [1] ns476 (bs 56 0x7df01ffc07dfff) 0 (bs 56 0xaafebfefeffaeb) nl124 988, 5, ny28, nc212, nc213, nc214, nc215⟩

def node71 : Node :=
  ⟨ny71, na57, [], .turn np254 [1] ns527 ns528 2 ns529 nl125 995, 14, ny73, nc216, nc217, nc218, nc219⟩

def node72 : Node :=
  ⟨ny72, na13, [], .stock nl47 997, 5, ny34, nc220, nc221, nc222, nc223⟩

def node73 : Node :=
  ⟨ny73, na13, nl79, .stock nl80 997, 5, ny28, nc224, nc225, nc226, nc227⟩

def node74 : Node :=
  ⟨ny74, na13, nl129, .stock nl130 1016, 5, ny28, nc228, nc229, nc230, nc231⟩

def node75 : Node :=
  ⟨ny75, na13, nl132, .stock nl133 1024, 8, ny76, nc232, nc233, nc234, nc235⟩

def node76 : Node :=
  ⟨ny77, na58, [], .dig np275, 6, ny78, nc236, nc237, nc238, nc239⟩

def node77 : Node :=
  ⟨ny79, na59, [], .dig [], 1, ny80, nc16, nc17, nc18, nc19⟩

def node78 : Node :=
  ⟨ny81, na60, [], .dig np280, 13, ny82, nc240, nc241, nc242, nc243⟩

def node79 : Node :=
  ⟨ny83, na13, nl141, .stock nl142 1026, 15, ny84, nc244, nc245, nc246, nc247⟩

def node80 : Node :=
  ⟨ny85, na61, [], .dig np289, 11, ny86, nc248, nc249, nc250, nc251⟩

def node81 : Node :=
  ⟨ny76, na13, nl145, .stock nl146 994, 1, ny87, nc252, nc253, nc254, nc255⟩

def node82 : Node :=
  ⟨ny78, na62, [], .turn np298 [1] (bs 56 0xfffbfabfaebaeb) (bs 50 0x1f7df7df7ffff) 0 (bs 50 0x2aaaaebaebaeb) nl148 999, 8, ny88, nc256, nc257, nc258, nc259⟩

def node83 : Node :=
  ⟨ny80, na63, [], .dig np301, 27, ny89, nc40, nc41, nc42, nc43⟩

def node84 : Node :=
  ⟨ny82, na64, [], .dig (gs 6), 4, ny90, nc260, nc261, nc262, nc263⟩

def node85 : Node :=
  ⟨ny84, na13, nl153, .stock nl154 1000, 3, ny91, nc264, nc265, nc266, nc267⟩

def node86 : Node :=
  ⟨ny86, na65, [], .dig np311, 8, ny92, nc268, nc269, nc270, nc271⟩

def node87 : Node :=
  ⟨ny87, na13, nl158, .stock nl159 998, 3, ny35, nc16, nc17, nc18, nc19⟩

def node88 : Node :=
  ⟨ny88, na13, nl160, .stock nl161 989, 5, ny28, nc116, nc117, nc118, nc119⟩

def node89 : Node :=
  ⟨ny89, na66, [], .turn (List.flatten [gs 4, [.go [1, 1, 0] 2, .ink 2 iy7, .go [] 0]]) [1] ns770 ns771 0 ns772 nl162 991, 1, ny87, nc272, nc273, nc274, nc275⟩

def node90 : Node :=
  ⟨ny90, na67, [], .dig np321, 12, ny93, nc256, nc257, nc258, nc259⟩

def node91 : Node :=
  ⟨ny91, na13, nl163, .stock nl164 995, 6, ny44, nc16, nc17, nc18, nc19⟩

def node92 : Node :=
  ⟨ny92, na68, [], .dig np323, 14, ny94, nc276, nc277, nc278, nc279⟩

def node93 : Node :=
  ⟨ny93, na69, [], .turn np328 [1] (bs 36 0xffffefeff) (bs 30 0x1f01ffc0) 2 (bs 46 0x3faeffbfbfeb) nl43 992, 5, ny28, nc280, nc281, nc282, nc283⟩

def node94 : Node :=
  ⟨ny94, na70, [], .dig (List.flatten [[.go [] 0, .go [] 0, .ink 1 iy1], gs 7, [.go [0, 3] 2]]), 5, ny95, nc284, nc285, nc286, nc287⟩

def node95 : Node :=
  ⟨ny95, na71, [], .turn (gs 3) [1] (bs 56 0xfffbfbfbfeafeb) (bs 50 0x1f7dfffff07ff) 0 (bs 50 0x2feaeaaaabaeb) nl169 997, 11, ny96, nc84, nc85, nc86, nc87⟩

def node96 : Node :=
  ⟨ny96, na13, nl79, .stock nl80 997, 5, ny28, nc288, nc289, nc290, nc291⟩

def node97 : Node :=
  ⟨ny97, na72, [], .dig np338, 6, ny98, nc292, nc293, nc294, nc295⟩

def node98 : Node :=
  ⟨ny99, na73, [], .dig np8, 9, ny100, nc4, nc5, nc6, nc7⟩

def node99 : Node :=
  ⟨ny101, na74, [], .dig np345, 18, ny102, nc264, nc265, nc266, nc267⟩

def node100 : Node :=
  ⟨ny103, na75, [], .dig np280, 13, ny104, nc240, nc241, nc242, nc243⟩

def node101 : Node :=
  ⟨ny105, na76, [], .dig (gs 6), 4, ny106, nc104, nc105, nc106, nc107⟩

def node102 : Node :=
  ⟨ny107, na77, [], .dig np349, 33, ny108, nc296, nc297, nc298, nc299⟩

def node103 : Node :=
  ⟨ny98, na78, [], .dig np355, 27, ny89, nc300, nc301, nc302, nc303⟩

def node104 : Node :=
  ⟨ny100, na79, [], .dig np34, 22, ny109, nc28, nc29, nc30, nc31⟩

def node105 : Node :=
  ⟨ny102, na80, [], .dig np362, 11, ny110, nc304, nc305, nc306, nc307⟩

def node106 : Node :=
  ⟨ny104, na81, [], .dig (gs 6), 4, ny111, nc260, nc261, nc262, nc263⟩

def node107 : Node :=
  ⟨ny106, na82, [], .dig np275, 6, ny112, nc236, nc237, nc238, nc239⟩

def node108 : Node :=
  ⟨ny108, na83, [], .dig (gs 6), 4, ny113, nc308, nc309, nc310, nc311⟩

def node109 : Node :=
  ⟨ny109, na84, [], .dig (List.flatten [[.go [] 0, .go [1] 0], gs 8]), 6, ny114, nc52, nc53, nc54, nc55⟩

def node110 : Node :=
  ⟨ny110, na85, [], .dig np374, 4, ny115, nc312, nc313, nc314, nc315⟩

def node111 : Node :=
  ⟨ny111, na86, [], .dig np379, 10, ny116, nc256, nc257, nc258, nc259⟩

def node112 : Node :=
  ⟨ny112, na87, [], .dig np381, 6, ny117, nc256, nc257, nc258, nc259⟩

def node113 : Node :=
  ⟨ny113, na88, [], .turn np382 [1] ns498 (bs 56 0x7df7df7dffffc0) 2 ns499 nl93 995, 12, ny54, nc316, nc317, nc318, nc319⟩

def node114 : Node :=
  ⟨ny114, na89, [], .dig np388, 16, ny118, nc16, nc17, nc18, nc19⟩

def node115 : Node :=
  ⟨ny115, na90, [], .dig np390, 3, ny119, nc320, nc321, nc322, nc323⟩

def node116 : Node :=
  ⟨ny116, na91, [], .dig (List.flatten [gs 3, [.ink 1 iy1]]), 1, ny120, nc324, nc325, nc326, nc327⟩

def node117 : Node :=
  ⟨ny117, na92, [], .dig np399, 11, ny121, nc4, nc5, nc6, nc7⟩

def node118 : Node :=
  ⟨ny118, na93, [], .turn np400 [1] ns942 ns943 1 ns944 nl188 1000, 10, ny122, nc328, nc329, nc330, nc331⟩

def node119 : Node :=
  ⟨ny119, na94, [], .dig np406, 13, ny123, nc332, nc333, nc334, nc335⟩

def node120 : Node :=
  ⟨ny120, na95, [], .dig (List.flatten [gs 3, [.ink 1 iy0], gs 6]), 4, ny124, nc336, nc337, nc338, nc339⟩

def node121 : Node :=
  ⟨ny121, na96, [], .dig np413, 8, ny125, nc340, nc341, nc342, nc343⟩

def node122 : Node :=
  ⟨ny122, na13, nl191, .stock nl192 985, 5, ny28, nc344, nc345, nc346, nc347⟩

def node123 : Node :=
  ⟨ny123, na97, [], .dig [.go [] 0, .go [] 0], 2, ny126, nc104, nc105, nc106, nc107⟩

def node124 : Node :=
  ⟨ny124, na98, [], .turn np422 [2, 3, 3] ns949 ns950 7 ns951 nl193 996, 15, ny127, nc348, nc349, nc350, nc351⟩

def node125 : Node :=
  ⟨ny125, na99, [], .dig np429, 9, ny128, nc352, nc353, nc354, nc355⟩

def node126 : Node :=
  ⟨ny126, na100, [], .turn np432 [1] ns498 (bs 56 0x7df7df7dffffc0) 2 ns499 nl93 995, 12, ny54, nc356, nc357, nc358, nc359⟩

def node127 : Node :=
  ⟨ny127, na13, nl196, .stock nl197 997, 18, ny129, nc360, nc361, nc362, nc363⟩

def node128 : Node :=
  ⟨ny128, na101, [], .dig np441, 6, ny130, nc364, nc365, nc366, nc367⟩

def node129 : Node :=
  ⟨ny129, na13, nl163, .stock nl164 995, 6, ny44, nc368, nc369, nc370, nc371⟩

def node130 : Node :=
  ⟨ny130, na102, [], .turn [.go [] 0] [1] (bs 52 0xfffbfbfbfffbf) (bs 46 0x1f07ffff07ff) 0 (bs 46 0x2feaeaafeaeb) nl202 993, 1, ny87, nc372, nc373, nc374, nc375⟩

def nodeList : List Node := [node0, node1, node2, node3, node4, node5, node6, node7, node8, node9, node10, node11, node12, node13, node14, node15, node16, node17, node18,
    node19, node20, node21, node22, node23, node24, node25, node26, node27, node28, node29, node30, node31, node32, node33, node34, node35, node36, node37, node38,
    node39, node40, node41, node42, node43, node44, node45, node46, node47, node48, node49, node50, node51, node52, node53, node54, node55, node56, node57, node58,
    node59, node60, node61, node62, node63, node64, node65, node66, node67, node68, node69, node70, node71, node72, node73, node74, node75, node76, node77, node78,
    node79, node80, node81, node82, node83, node84, node85, node86, node87, node88, node89, node90, node91, node92, node93, node94, node95, node96, node97, node98,
    node99, node100, node101, node102, node103, node104, node105, node106, node107, node108, node109, node110, node111, node112, node113, node114, node115, node116,
    node117, node118, node119, node120, node121, node122, node123, node124, node125, node126, node127, node128, node129, node130]

end H60438
