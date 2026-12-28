import Erased

/-!
# The strings of the old row whose long run is erased by one packet: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  `py/after/whole_row.cpp` finds which strings stand between a gap and the first long run left of it,
and which cells stand behind this run.  The theorems of Erased.lean hold for all of them, for every length of the runs.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/

def mx0 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩
def mx1 : Mark := ⟨bs 34 0x2fefeabaa, bs 38 0x2fefeababf, bs 36 0xbfbfafeaa, bs 40 0xbfbfafeabf⟩
def mx2 : Mark := ⟨bs 64 0xbfbfeabfeabfeaaa, bs 68 0xbfbfeabfeabfeaabf, bs 66 0x2feffaaffaaffbfaa, bs 70 0x2feffaaffaaffbfabf⟩
def mx3 : Mark := ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩
def mx4 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
def mx5 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩
def mx6 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩
def mx7 : Mark := ⟨bs 58 0x2abfaffbfbfeaaa, bs 62 0x2abfaffbfbfeaabf, bs 60 0xaafebfefeffbfaa, bs 64 0xaafebfefeffbfabf⟩
def mx8 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩
def mx9 : Mark := ⟨bs 40 0xaafebfeaaa, bs 44 0xaafebfeaabf, bs 42 0x2abfaffbfaa, bs 46 0x2abfaffbfabf⟩
def mx10 : Mark := ⟨bs 58 0x2feffbfabbfeaaa, bs 62 0x2feffbfabbfeaabf, bs 60 0xbfbfefeaeffbfaa, bs 64 0xbfbfefeaeffbfabf⟩
def mx11 : Mark := ⟨bs 32 0xaafeabaa, bs 36 0xaafeababf, bs 34 0x2abfafeaa, bs 38 0x2abfafeabf⟩
def mx12 : Mark := ⟨bs 74 0x2abfefeffaafebfeaaa, bs 78 0x2abfefeffaafebfeaabf, bs 76 0xaaffbfbfeabfaffbfaa, bs 80 0xaaffbfbfeabfaffbfabf⟩
def mx13 : Mark := ⟨bs 42 0x2fefebfeaaa, bs 46 0x2fefebfeaabf, bs 44 0xbfbfaffbfaa, bs 48 0xbfbfaffbfabf⟩
def mx14 : Mark := ⟨bs 90 0x2abfefeaeffbfbfeabfeaaa, bs 94 0x2abfefeaeffbfbfeabfeaabf, bs 92 0xaaffbfabbfefeffaaffbfaa, bs 96 0xaaffbfabbfefeffaaffbfabf⟩
def mx15 : Mark := ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩
def mx16 : Mark := ⟨bs 38 0x2aabbfeaaa, bs 42 0x2aabbfeaabf, bs 40 0xaaaeffbfaa, bs 44 0xaaaeffbfabf⟩
def mx17 : Mark := ⟨bs 48 0xaaffaafeabaa, bs 52 0xaaffaafeababf, bs 50 0x2abfeabfafeaa, bs 54 0x2abfeabfafeabf⟩
def ix0 : List Bool := bs 58 0x2abfefeffaaaeff
def ix1 : List Bool := bs 26 0x2feaeff
def ix2 : List Bool := bs 44 0xbfbfeabfaff
def ix3 : List Bool := bs 24 0xaaaeff
def ix4 : List Bool := bs 76 0xbfbfeabfefeffaaaeff
def ix5 : List Bool := bs 28 0xbfbfaff
def ix6 : List Bool := bs 68 0xaaffbfababbfefeff
def ix7 : List Bool := bs 16 0xaaff
def ix8 : List Bool := bs 60 0xbfbfefeffaaaeff
def ix9 : List Bool := bs 18 0x2feff
def ix10 : List Bool := bs 54 0x2feaeffbfbfaff
def ix11 : List Bool := bs 34 0x2feffaaff
def ix12 : List Bool := bs 34 0x2abfefeff
def ix13 : List Bool := bs 26 0x2abfaff
def ix14 : List Bool := bs 60 0xaaffbfbfefeaeff
def ix15 : List Bool := bs 34 0x2feaeaeff
def ix16 : List Bool := bs 66 0x2abfefeaeffaaaeff
def ix17 : List Bool := bs 46 0x2fefebfefeff
def ix18 : List Bool := bs 44 0xbfbfefeaeff
def ix19 : List Bool := bs 58 0x2abfaffaaffaaff
def ix20 : List Bool := bs 70 0x2abfefeaeffbfbfaff
def ix21 : List Bool := bs 32 0xaaffaaff
def ix22 : List Bool := bs 78 0x2abfafeababbfefeaeff
def ix23 : List Bool := bs 58 0x2abfeabfaaeaeff
def ix24 : List Bool := bs 36 0xbfbfefeff
def ix25 : List Bool := bs 98 0x2abfafebfaaeffbfbfaffaaff
def ix26 : List Bool := bs 50 0x2feffaaffaaff
def ix27 : List Bool := bs 58 0x2aabbfeabfefeff
def ix28 : List Bool := bs 52 0xaaffbfbfefeff

/-- One run is erased, and the next run lasts.  Gaps: 74, 112, 294, 690, 967, 1229. -/
def erasedNext : List ErN := [
  ⟨⟨bs 219 0x2feaabfaaaafffaafffafeaaabfbfaabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ix4], gs 4, [.ink 1 ix5], gs 12, [.ink 2 ix6, .go [] 0, .go [] 0, .ink 1
      ix7], gs 3, [.ink 1 ix3], gs 8, [.lev 5 mx4], gs 5, [.ink 2 ix3, .go [] 0]]), bs 75 0x7fafeabfbffffafeabf, bs 85 0xfbffe0fbfbe3fbffe0000, false, bs 142
      0x15fd57f55fff55fdfd7ffd7f55fd5fd7f555, bs 153 0xafeabfaafffaafefebffebfafeaaafebfafeab, ⟨[1, 1, 1, 1, 1, 1], 0, bs 78 0x2ffaaaeffaefeabaaaeb⟩, ⟨[1, 1, 1, 1, 1, 1],
      0, bs 76 0xabaaaeffaefeabaaaeb⟩⟩,
  ⟨bs 153 0xafeabfaafffaafefebffebfafeaaafebfafeab, (gs 5), 8, bs 175 0x7fabfaafeabffeabfbfafffafebfafffbfbfeaabbfeb, bs 185
      0xfbe3fbffe03ff800f83efffe003ff83e03ffefffbfffff, 4, ⟨bs 193 0xaaaaaaaeafffaaffaaaeaeffaabfafffbfefeffaaaeffaeb, (List.flatten [gs 3, [.ink 2 ix8], gs 32, [.lev 17
      mx5], gs 8, [.lev 5 mx4], gs 6, [.lev 4 mx6], gs 3, [.ink 1 ix7], gs 4, [.ink 1 ix9], gs 3, [.ink 1 ix7], gs 5, [.ink 1 ix9], gs 26, [.lev 14 mx7]]), 18, bs 33
      0xbfaafeab, (List.flatten [gs 6, [.ink 2 ix1]]), 7⟩⟩⟩,
  ⟨⟨bs 57 0xbfafeaabaafeab, (gs 5), bs 79 0x7fafebfaafffbfabbfeb, bs 89 0xfbe3f83ff80fff83e0f800, false, bs 242
      0x15fd557ffdfd5d557f55fff55fff55fd5fd7f5fd57ffd57f7ffd55fd7f555, bs 253 0xafeaabffefeaeaabfaafffaafffaafeafebfafeabffeabfbffffaafebfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 86
      0x2febfaaebfbfefeaeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 84 0xaabfaaebfbfefeaeffaeb⟩⟩,
  ⟨bs 253 0xafeaabffefeaeaabfaafffaafffaafeafebfafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ix4], gs 6, [.ink 1 ix10], gs 6, [.ink 1 ix2, .go [] 0, .go [] 0,
      .ink 1 ix1], gs 13, [.lev 8 mx8], gs 24, [.lev 13 mx9], gs 17]), 8, bs 141 0x1fefefefebffefeaeffbfabfaebaebaebaeb, bs 151 0x3efbefbefbefbeffffe3f83ff800f83ff83fff, 4,
      ⟨bs 159 0x2aabfabbfbffeffbfabbfeaaaaebaebaebaebaeb, (List.flatten [gs 12, [.lev 16 mx10], gs 6, [.ink 2 ix9], gs 7, [.ink 1 ix11, .go [] 0, .go [] 0, .lev 2 mx4], gs
      18, [.lev 10 mx0], gs 5, [.ink 1 ix12], gs 3, [.ink 1 ix1]]), 32, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 mx4]]), 7⟩⟩⟩,
  ⟨⟨bs 271 0x2afffafebfaaaafefeaafebfaafffaafebfaaaafffafebfaafffafebfaafebfafeab, (List.flatten [gs 6, [.ink 2 ix0], gs 18, [.lev 10 mx6], gs 4, [.ink 1 ix7], gs 3, [.ink
      1 ix7], gs 6, [.lev 4 mx4], gs 6, [.ink 2 ix11], gs 3, [.ink 1 ix1], gs 6]), bs 159 0x7faafffafebfaaaafefffaafebffebfbfbfefeff, bs 169
      0xf80ffe03ffbfff80fff8fe0ffefff83e0f80fff800, false, bs 78 0x15fd55fd57f5557f5555, bs 89 0xafeaafeabfafeaabaafeab, ⟨[1, 1, 1, 1, 1], 0, bs 166
      0x3ffeabaabfaaeaabbfabbfebfbfeaaaefeffbfbfeb⟩, ⟨[1, 1, 1, 1, 2, 3], 2, bs 190 0x3ffeaaffaaabaabfaaeaabbfabbfebfbfeaaaefeffbfbfeb⟩⟩,
  ⟨bs 89 0xafeaafeabfafeaabaafeab, (List.flatten [gs 8, [.ink 2 ix14], gs 18, [.lev 10 mx0, .go [] 0]]), 8, bs 37 0x1fefefefff, bs 47 0x3e003ff83fff, 4, ⟨bs 55
      0x2abfbfababbfeb, [.go [] 0, .ink 1 ix15], 2, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 mx4]]), 7⟩⟩⟩,
  ⟨⟨bs 141 0xabffeabfafeabffeabfbffffaafebfafeab, (gs 7), bs 171 0x7faafffaafebfafebfaaaefffffaaffbfbfeaabbfeb, bs 181 0xfbe3fbffe03ff8fff8000fefff83e0f83efff80fff800,
      false, bs 250 0x15fd7f5fd555fd7f5fd555fd557f7ffd7f5fd557f55fff5fd57ffd5fd557f55, bs 261 0xafebfafeaaafebfafeaaafeaabfbffebfafeaabfaafffafeabffefefefeabaaab, ⟨[1, 1,
      1, 1, 1], 0, bs 178 0x2aebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb⟩, ⟨[1, 1, 1, 1], 0, bs 180 0xbfebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb⟩⟩,
  ⟨bs 261 0xafebfafeaaafebfafeaaafeaabfbffebfafeaabfaafffafeabffefefefeabaaab, (List.flatten [gs 56, [.lev 29 mx14], gs 42, [.lev 22 mx15], gs 4, [.ink 2 ix3], gs 30, [.lev
      16 mx10, .go [] 0, .go [] 0, .ink 1 ix7], gs 7, [.ink 2 ix23, .go [] 0]]), 8, bs 103 0x7fabfafebfafeabffffbffffbf, bs 113 0xf83fffff8003ffe0f83e0fbfffff, 4, ⟨bs 121
      0xaaaaaafebfafefffbfaeaeaaafeaeb, (List.flatten [gs 7, [.ink 2 ix24, .go [] 0, .go [] 0, .lev 2 mx16], gs 3, [.ink 2 ix3]]), 2, bs 39 0x2abfaafeab, (List.flatten [gs
      6, [.ink 2 ix1]]), 7⟩⟩⟩,
  ⟨⟨bs 279 0x2feaabfaaafeabfaafefebffeafeabfaaabfafebfaaafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ix4], gs 6, [.ink 1 ix20], gs 5, [.ink 1 ix21], gs 10,
      [.ink 2 ix24, .go [] 0, .go [] 0, .lev 2 mx4], gs 5, [.ink 1 ix9], gs 6, [.lev 4 mx4], gs 4, [.ink 1 ix12], gs 4, [.ink 1 ix7, .go [] 0, .go [] 0, .ink 1 ix7], gs
      13]), bs 135 0x7fafefeafffaafebaeffbfabfaebaebaeb, bs 145 0xfbefbefbefbffff8fe03efff80ffffe0f800, false, bs 128 0x5fd557f5fd57f55d5fd7555d55755555, bs 139
      0x2feaabfafeabfaaeafebaaaeaabbfaafeab, ⟨[1, 1, 1, 1, 1], 0, bs 142 0x2feabaabfbfeabfaffbfeaaaaebaebaebaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 140
      0xaaabaabfbfeabfaffbfeaaaaebaebaebaeb⟩⟩,
  ⟨bs 139 0x2feaabfafeabfaaeafebaaaeaabbfaafeab, (List.flatten [gs 6, [.ink 2 ix1], gs 7, [.ink 2 ix9], gs 4, [.ink 2 ix1], gs 5, [.ink 2 ix9], gs 3, [.ink 1 ix7], gs 5]),
      8, bs 103 0x7ffefeaeabfafefebfffbfbfeb, bs 113 0xfbe03ffbf8fe0fff83ef800fffff, 4, ⟨bs 121 0xaafeaabbfffaaebfabbfeaefeffaeb, (List.flatten [[.ink 2 ix9], gs 7, [.ink 2
      ix25]]), 7, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 mx4]]), 7⟩⟩⟩,
  ⟨⟨bs 153 0xbfaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 183 0x7fafeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 193
      0xfbe3fbffe03ff8fff8000fefff83e0fbfff80fff83e0f800, false, bs 198 0x15fd557f7f7f555d57f57f5fff5fd57ffd7f55fff5fd57f555, bs 209
      0xafeaabfbfbfaaaebfafebfbfeabffeabaafffaaeaaaeabfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 190 0x2febfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 188
      0xaabfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb⟩⟩,
  ⟨bs 209 0xafeaabfbfbfaaaebfafebfbfeabffeabaafffaaeaaaeabfafeab, (List.flatten [gs 4, [.ink 2 ix3], gs 6, [.ink 2 ix27], gs 6, [.ink 2 ix9], gs 6, [.ink 1 ix11], gs 23]),
      8, bs 215 0x7fabfaafefefeaaafebaefffaebfbfbfefeafebaebaebaebaebaeb, bs 225 0xfbefbefbefbefbefbeffffe03ff83ef8fe03efff83e0ffefffbfffff, 4, ⟨bs 233
      0xaaaaaaaeaabbfbfaaeabfaffbfffaaefeffaaaabaebaebaebaebaebaeb, (List.flatten [[.lev 13 mx6], gs 11, [.ink 2 ix28], gs 9, [.ink 2 ix12], gs 16, [.lev 9 mx4, .go [] 0,
      .ink 1 ix5], gs 14, [.lev 8 mx17], gs 5, [.ink 1 ix12], gs 3, [.ink 1 ix1]]), 22, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 mx4]]), 7⟩⟩⟩]

/-- One run is erased.  Gaps: 41, 205, 233, 261, 341, 359, 1324, 363, 364, 382, 405, 576, 597, 623, 689, 728, 785, 818, 917, 965, 1243. -/
def erasedOne : List ErC := [
  ⟨bs 251 0x2afffafffafeabffeafeaafeaafeabfabfaaaeaaabffeabfbfafeaaaeaafeab, (List.flatten [gs 4, [.ink 2 ix1], gs 5, [.lev 4 mx1], gs 44, [.lev 23 mx2], gs 26, [.lev 14
      mx3], gs 4, [.ink 1 ix2], gs 5, [.ink 2 ix3, .go [] 0]]), bs 101 0x1feabffebffebfafebfbffffbf, bs 111 0x3e0fffffe0f83e0f800f80fff800, false, bs 74
      0x17f57f5fd7f55fff555, bs 85 0x1faaabfafefffaaeaafeab, ⟨[1, 1, 1, 1, 1], 0, bs 108 0xfffafeaaaeaafebfaaeaaafeaeb⟩, ⟨[1, 1, 1, 1, 2, 3], 2, bs 132
      0xfffaabfeaafeaaaeaafebfaaeaaafeaeb⟩⟩,
  ⟨bs 139 0x2afffafffafeaaafebfafebfaafebfafeab, (gs 5), bs 161 0x1feabffebffebfafeabfafebfaaffbfbfeaabbfeb, bs 171 0x3ef8fefff80ffe3ffe0f83efff83e0f800f80fff800, false, bs
      38 0x155fd7f555, bs 49 0x1faafebfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 168 0xfffafeaaaeaafeabaafebfaaeabfefeffaaaeffaeb⟩, ⟨[1, 1, 1, 1, 2, 3], 2, bs 192
      0xfffaabfeaafeaaaeaafeabaafebfaaeabfefeffaaaeffaeb⟩⟩,
  ⟨bs 153 0xbfaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 183 0x7fafeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 193
      0xfbe3fbffe03ff8fff8000fefff83e0fbfff80fff83e0f800, false, bs 62 0x155fd7f5fd57f555, bs 73 0x1faafebfaaeabfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 190
      0x2febfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 188 0xaabfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb⟩⟩,
  ⟨bs 93 0xbfafeabfafefffaaeaafeab, (List.flatten [gs 4, [.ink 2 ix1]]), bs 73 0x1febfafeabfafefffbf, bs 83 0x3e0ffff83efff83e0f800, false, bs 18 0x15555, bs 29 0x1faafeab,
      ⟨[1, 1, 1, 1, 1], 0, bs 80 0xbfafeabaafeabaafeaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 78 0x2aafeabaafeabaafeaeb⟩⟩,
  ⟨bs 155 0x2feaaafeaafeabfaafebfabfaaaefefebfafeab, (List.flatten [gs 8, [.ink 2 ix16], gs 5, [.ink 1 ix17], gs 9]), bs 115 0x7fafebffefefffefeffaaffbfbfeb, bs 125
      0xfbe03ff8fff80ffe000ffe003e0f800, false, bs 24 0x5fdfd5, bs 35 0x7effffeab, ⟨[1, 1, 1, 1, 1, 2], 2, bs 136 0xfebfefffbfebffebabbfbfeabfefeffaeb⟩, ⟨[1, 1, 1, 1, 1],
      0, bs 120 0xfebfbfebffebabbfbfeabfefeffaeb⟩⟩,
  ⟨bs 107 0x2afffafffafeabffebfbfaafeab, (gs 3), bs 121 0x1feabffebffebfaafffafefebfbffeb, bs 131 0x3ef8fe0ffff83e03ffe0f800f80fff800, false, bs 38 0x155fd7f555, bs 49
      0x1faafebfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 128 0xfffafeaaaeabffeabaaabaafeaeffaeb⟩, ⟨[1, 1, 1, 1, 2, 3], 2, bs 152 0xfffaabfeaafeaaaeabffeabaaabaafeaeffaeb⟩⟩,
  ⟨bs 107 0x2afffafffafeabffebfbfaafeab, (gs 3), bs 121 0x1feabffebffebfaafffafefebfbffeb, bs 131 0x3ef8fe0ffff83e03ffe0f800f80fff800, false, bs 18 0x15555, bs 29
      0x1faafeab, ⟨[1, 1, 1, 1, 1], 0, bs 128 0xfffafeaaaeabffeabaaabaafeaeffaeb⟩, ⟨[1, 1, 1, 1, 2, 3], 2, bs 152 0xfffaabfeaafeaaaeabffeabaaabaafeaeffaeb⟩⟩,
  ⟨bs 169 0xbfaaabfafeafeaafeabfafeaaabfbfebfbfeaafeab, (List.flatten [gs 5, [.ink 2 ix18], gs 8, [.ink 1 ix19], gs 14, [.lev 8 mx8], gs 3]), bs 85
      0x1febfafffbfbfefeaeaeff, bs 95 0x3e3fbf83ff80ffe003e0f800, false, bs 68 0x557f5fd7f55fff555, bs 79 0x7eabfafefffaaeaafeab, ⟨[1, 1, 1, 1, 1], 0, bs 92
      0xbfafffbfefeffbfababbfeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 90 0x2aafffbfefeffbfababbfeb⟩⟩,
  ⟨bs 71 0x2fefeafffaaeaafeab, (List.flatten [gs 4, [.ink 2 ix1, .go [] 0, .go [] 0]]), bs 59 0x7fafefefeabffeb, bs 69 0xfbe03ffe0ffe0f800, false, bs 38 0x155fd7f555, bs 49
      0x1faafebfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 66 0x2feabbfabafeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 64 0xaaabbfabafeffaeb⟩⟩,
  ⟨bs 131 0x2bfaabfaabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ix4], gs 4, [.ink 1 ix5], gs 7]), bs 103 0x7fbffefebfafffaeaeffbfbfeb, bs 113
      0xfbe03ff8fefe0000f83e0ffff800, false, bs 24 0x5fdfd5, bs 35 0x7effffeab, ⟨[1, 1, 1, 1, 1], 0, bs 110 0x2affbfabaafeffababbfefeffaeb⟩, ⟨[1, 1, 1, 1], 0, bs 112
      0xbfffbfabaafeffababbfefeffaeb⟩⟩,
  ⟨bs 201 0xabffeaabfaafeabfbfafffabfaabfafeafefeabffeffaafeab, (List.flatten [gs 6, [.ink 2 ix1], gs 8, [.lev 5 mx0], gs 7, [.ink 1 ix11], gs 4, [.lev 3 mx4, .go [] 0, .go
      [] 0, .lev 2 mx4, .go [] 0, .go [] 0, .ink 1 ix1], gs 5]), bs 111 0x7faafffbfaafeffffeabfaffaaff, bs 121 0xf8fff80fbffefef800ffff80fff800, false, bs 130
      0x17ffd57f7ffd55fd7f55fdfd7ffd7f555, bs 141 0x1fafeaabbfebabaafebfaaeaeffaabfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 118 0x2affbfbfeaabbfebabaafebfeabfeb⟩, ⟨[1, 1, 1, 1], 0,
      bs 120 0xbfffbfbfeaabbfebabaafebfeabfeb⟩⟩,
  ⟨bs 63 0x2febfaafebfafeab, (gs 3), bs 77 0x1febfafeabfafffbffeb, bs 87 0x3ef8fefff80fff83e0f800, false, bs 24 0x5fdfd5, bs 35 0x7effffeab, ⟨[1, 1, 1, 1, 1], 0, bs 84
      0xbfafeabafeffaaaeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 82 0x2aafeabafeffaaaeffaeb⟩⟩,
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ix4], gs 7, [.ink 1 ix20], gs 4, [.ink 2 ix1, .go [] 0, .go [] 0,
      .ink 1 ix7], gs 4, [.ink 1 ix9], gs 5, [.ink 1 ix21], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, bs 48
      0x557f55fff555, bs 59 0x7eafffaaeaafeab, ⟨[1, 1, 1, 1, 1], 0, bs 122 0x2feabaafeabaafeabbfaaefeaeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 120
      0xaaabaafeabaafeabbfaaefeaeffaeb⟩⟩,
  ⟨bs 127 0x2afeffffeaafeabfafeababbfeaafeab, (List.flatten [gs 4, [.ink 2 ix22, .go [] 0]]), bs 59 0x7faafeffffffabf, bs 69 0xfbffffffffefff800, false, bs 62
      0x17f57f55fd57f555, bs 73 0x1faaaabaaaeabfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 66 0x2aeaabaaaaaaaaaeb⟩, ⟨[1, 1, 1, 1], 0, bs 68 0xbfeaabaaaaaaaaaeb⟩⟩,
  ⟨bs 141 0xabffeabfafeabffeabfbffffaafebfafeab, (gs 7), bs 171 0x7faafffaafebfafebfaaaefffffaaffbfbfeaabbfeb, bs 181 0xfbe3fbffe03ff8fff8000fefff83e0f83efff80fff800,
      false, bs 32 0x557f5555, bs 43 0x7eaabaafeab, ⟨[1, 1, 1, 1, 1], 0, bs 178 0x2aebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb⟩, ⟨[1, 1, 1, 1], 0, bs 180
      0xbfebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb⟩⟩,
  ⟨bs 169 0xabffebffebfaaabfafebfafeabfafefffaaeaafeab, (List.flatten [gs 4, [.ink 2 ix1], gs 6, [.ink 2 ix17, .go [] 0]]), bs 119 0x7faafffafffafebfaafebfafefffbf, bs 129
      0xf83fffe0f83efff83e0f800f80fff800, false, bs 38 0x155fd7f555, bs 49 0x1faafebfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 126 0x3ffebfaaabaabfaaeabfafeabaafeaeb⟩, ⟨[1, 1, 1, 1,
      2, 3], 2, bs 150 0x3ffeaaffaabfaaabaabfaaeabfafeabaafeaeb⟩⟩,
  ⟨bs 197 0xabffebffebfaaafeabffebfaafffafeaabfbfbffeffaafeab, (List.flatten [gs 6, [.ink 2 ix1], gs 28, [.lev 15 mx5], gs 5]), bs 179
      0x7faafffafffafefeafffbffefffaaabaeaebfffbfbfeb, bs 189 0xfbe03ffbf80fe000fff800ffff80ffffe0f800f80fff800, false, bs 18 0x15555, bs 29 0x1faafeab, ⟨[1, 1, 1, 1, 1],
      0, bs 186 0x3ffebfaaabaabfaaabbfbfeafebaafebfebbfeaefeffaeb⟩, ⟨[1, 1, 1, 1, 2, 3], 2, bs 210 0x3ffeaaffaabfaaabaabfaaabbfbfeafebaafebfebbfeaefeffaeb⟩⟩,
  ⟨bs 135 0x2feabfaafefebffeafffaaaaafebfafeab, (gs 11), bs 181 0x1febfaafeabfbffefeabfafffbfbfefeffbfbfeaabbfeb, bs 191 0x3ef8fefff80ffe03ff80ffe003efff83fffefffbffe0f800,
      false, bs 68 0x55fdfff55fd57f555, bs 79 0x7efeaeffaaaeabfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 188 0xbfaaeaabaaaeabfabaafffbfefeffbfbfefeffaaaeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0,
      bs 186 0x2aaaeaabaaaeabfabaafffbfefeffbfbfefeffaaaeffaeb⟩⟩,
  ⟨bs 49 0xbfabfabffeab, (List.flatten [gs 8, [.ink 2 ix12, .go [] 0]]), bs 41 0x1fffbffffbf, bs 51 0x3e0fffffe0000, false, bs 32 0x557f5555, bs 43 0x7eaabaafeab, ⟨[1, 1,
      1, 1, 1, 1], 0, bs 44 0xbfeaaafeaeb⟩, ⟨[1, 1, 1, 1, 1, 1], 0, bs 42 0x2aeaaafeaeb⟩⟩,
  ⟨bs 149 0xabffeaaafebfabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ix4, .go [] 0]]), bs 115 0x7faafffaaabffefeffffefffbfaff, bs 125
      0xf80f83fffe00fe0fff83e0f80fff800, false, bs 24 0x5fdfd5, bs 35 0x7effffeab, ⟨[1, 1, 1, 1, 1], 0, bs 122 0x3ffeabaabfbffffbfebabaafefebfeb⟩, ⟨[1, 1, 1, 1, 2, 3], 2,
      bs 146 0x3ffeaaffaaabaabfbffffbfebabaafefebfeb⟩⟩]

/-- Two runs are erased, with a digit between them.  Gaps: 23, 206, 312, 498, 745, 757, 1225. -/
def erasedTwo : List ErC := [
  ⟨bs 97 0xbfaaabfaafebfaafebfafeab, (List.flatten [gs 6, [.ink 2 ix0], gs 18, [.lev 10 mx0], gs 3]), bs 47 0x7ffebffefeff, bs 57 0xf80ffe003e0000, false, bs 24 0x5fdfd5,
      bs 35 0x7effffeab, ⟨[1, 1, 1, 1, 1, 1, 1], 0, bs 46 0x2afeffbfbfeb⟩, ⟨[1, 1, 1, 1, 1, 1], 0, bs 48 0xbffeffbfbfeb⟩⟩,
  ⟨bs 303 0x2feaaafebfabfafffafeaabfaafffafeaaafeabfaafebfaaabfaafeabffeaaafeabaabfafeab, (List.flatten [gs 4, [.ink 2 ix3], gs 6, [.lev 4 mx11], gs 44, [.lev 23 mx12], gs
      6, [.lev 4 mx0], gs 26, [.lev 14 mx6], gs 16, [.lev 9 mx13], gs 3, [.ink 1 ix7], gs 6, [.ink 1 ix12], gs 4, [.ink 1 ix13], gs 3]), bs 113
      0x1febfaaabffebfafefffefeabffeb, bs 123 0x3ef80fff83ffff83efffe0f83e0f800, false, bs 114 0x17f5555fd7f5fdfd7f5fff5fff555, bs 125 0x1faaabfaaeaabafeaeffaaaaaeaafeab,
      ⟨[1, 1, 1, 1, 1], 0, bs 120 0xbfafebfaaeaafeabaabfabafeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 118 0x2aafebfaaeaafeabaabfabafeffaeb⟩⟩,
  ⟨bs 149 0xbfaafebfaaafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ix4], gs 3]), bs 123 0x7fafeabffefeaeabffefefffbfbfaff, bs 133
      0xf80f83ff8fe0fff83ef8fefff83e0f800, false, bs 24 0x5fdfd5, bs 35 0x7effffeab, ⟨[1, 1, 1, 1, 1], 0, bs 130 0x2febfaaeaabbfffaaebfabbfefefebfeb⟩, ⟨[1, 1, 1, 1, 1], 0,
      bs 128 0xaabfaaeaabbfffaaebfabbfefefebfeb⟩⟩,
  ⟨bs 89 0xbfaaaafefffaafebfafeab, (gs 5), bs 111 0x7fafeabfbfabbfffbfbfeaabbfeb, bs 121 0xfbe3fbffe03ff803f83ffbffe0f800, false, bs 18 0x15555, bs 29 0x1faafeab, ⟨[1, 1,
      1, 1, 1], 0, bs 118 0x2fefebabfaeffaeaefeffaaaeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 116 0xaafebabfaeffaeaefeffaaaeffaeb⟩⟩,
  ⟨bs 87 0x2afffafffaafffbfaafeab, (gs 3), bs 101 0x1feabffebffeabffefebfbffeb, bs 111 0x3ef8fe0ffff80fff800f80fff800, false, bs 50 0x17ffd5fd7f555, bs 61
      0x1faaaaafebfafeab, ⟨[1, 1, 1, 1, 1], 0, bs 108 0xfffaaeafeffafeffaafeaeffaeb⟩, ⟨[1, 1, 1, 1, 2, 3], 2, bs 132 0xfffaabfeaaaeafeffafeffaafeaeffaeb⟩⟩,
  ⟨bs 247 0x2afffaaabfaabfaabfafebfaaabfafebfaaafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ix4], gs 6, [.ink 1 ix20], gs 5, [.ink 1 ix21], gs 10, [.ink 2
      ix24], gs 6, [.lev 4 mx4], gs 8, [.ink 2 ix12], gs 6, [.ink 2 ix9], gs 3, [.ink 1 ix7], gs 3, [.ink 1 ix1], gs 6, [.ink 2 ix1], gs 10, [.lev 6 mx4, .go [] 0]]), bs 47
      0x7fafeabfbfbf, bs 57 0xf83ffbffe0f800, false, bs 18 0x15555, bs 29 0x1faafeab, ⟨[1, 1, 1, 1, 1], 0, bs 54 0x2feabaaaefeaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 52
      0xaaabaaaefeaeb⟩⟩,
  ⟨bs 191 0x2afefebfafeaaafeabfaafffabfaafeabfabffeaabaafeab, (List.flatten [gs 8, [.ink 2 ix18], gs 9, [.ink 1 ix26], gs 10, [.lev 6 mx4], gs 6, [.ink 2 ix9, .go [] 0, .go
      [] 0, .ink 1 ix3], gs 7]), bs 139 0x7faafefebfafffafeabfaffbfbfeaabbfeb, bs 149 0xfbe3fbffe03ff80fbffefffe003e0ffe0f800, false, bs 48 0x557f55fff555, bs 59
      0x7eafffaaeaafeab, ⟨[1, 1, 1, 1, 1], 0, bs 146 0x2feabbfbffeffaaabaafebfefeffaaaeffaeb⟩, ⟨[1, 1, 1, 1, 1], 0, bs 144 0xaaabbfbffeffaaabaafebfefeffaaaeffaeb⟩⟩]

/-! `next_plain`, `one_plain`, `two_plain`: does the end take one word for each packet, for even and for odd n -/

theorem erasedNext_ok : erasedNext.all ErN.ok = true := by decide +kernel
theorem next_plain : (erasedNext.map fun C => (C.E.v0.plain, C.E.v1.plain)) = [(true, true), (true, true), (true, false), (true, true), (true, true), (true, true)] := by decide +kernel
theorem one_plain : (erasedOne.map fun C => (C.v0.plain, C.v1.plain)) = [(true, false), (true, false), (true, true), (true, true), (false, true), (true, false), (true, false), (true, true), (true, true), (true, true), (true, true), (true, true), (true, true), (true, true), (true, true), (true, false), (true, false), (true, true), (true, true), (true, false)] := by decide +kernel
theorem two_plain : (erasedTwo.map fun C => (C.v0.plain, C.v1.plain)) = [(true, true), (true, true), (true, true), (true, true), (true, false), (true, true), (true, true)] := by decide +kernel
theorem erasedOne_ok : erasedOne.all ErC.ok = true := by decide +kernel
theorem erasedTwo_ok : erasedTwo.all ErC.ok = true := by decide +kernel

/-- `erase_next` for each string of the first list: the packet comes back over F, and a part of the next run is left. -/
theorem erased_next {C : ErN} (hC : C ∈ erasedNext) {n m : Nat} (hp : (C.E.meet n).plain = true) (hn : 5 ≤ n) (hm : 1000 ≤ m) (hnm : n ≤ 4 * m + 600) (Y : Tape) :
    ∃ f Z g v u j, Row (levs C.E.p) f ∧
      Trips (cost C.E.p + 4 ^ levs C.E.p) (app C.E.F (rep (6 * n + 7) [true] (app (C.E.c :: C.E.G) (rep (6 * m + 7) [true] (app [false, true, false] Y)))))
        (f (app (C.E.meet n).F Z)) ∧
      1 ≤ j ∧ Row v g ∧ 7 * m ≤ fill n + 8 + u ∧ Trips u Z (g (app C.N.T.A (rep j tn (app (Os 6) Y)))) :=
  erase_next (List.all_eq_true.mp erasedNext_ok C hC) hp hn hm hnm Y

/-- `erase_life` for the second list. -/
theorem erased_one {C : ErC} (hC : C ∈ erasedOne) {n : Nat} (hn : 5 ≤ n) {Y Z1 Z : Tape} (hy : Trips (fill n) (app C.X Y) Z1) (hr : Resp (C.meet n).as (C.meet n).b Z1 Z) :
    ∃ f, Row (levs C.p) f ∧ Trips (cost C.p + 4 ^ levs C.p) (app C.F (rep (6 * n + 7) [true] (app (C.c :: C.G) Y))) (f (app (C.meet n).F Z)) :=
  erase_life (List.all_eq_true.mp erasedOne_ok C hC) hn hy hr

/-- `erase_two` for the third list. -/
theorem erased_two {C : ErC} (hC : C ∈ erasedTwo) {n m : Nat} (hp : (C.meet n).plain = true) (hn : 7 ≤ n) (hm : 4 ≤ m) {Y Z : Tape} (hy : Trips (fill2 n m + (C.meet n).as.length) (app C.X Y) Z) :
    ∃ f, Row (levs C.p) f ∧ Trips (cost C.p + 4 ^ levs C.p) (app C.F (rep (6 * n + 7) [true] (app sepT (rep (6 * m + 7) [true] (app (C.c :: C.G) Y)))))
      (f (app (C.meet n).F (app (digitOf m).2.2.1 Z))) := by
  simp only [Meet.plain, Bool.and_eq_true, beq_iff_eq] at hp
  exact erase_two (List.all_eq_true.mp erasedTwo_ok C hC) hn hm hp.1.1 hp.1.2 hy

-- erasedNext: 6 strings, 6 gaps, erasedOne: 20 strings, 21 gaps, erasedTwo: 7 strings, 7 gaps

end H60438

#print axioms H60438.erased_next
#print axioms H60438.erased_one
#print axioms H60438.erased_two
