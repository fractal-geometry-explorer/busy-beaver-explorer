import LongString

/-!
# The strings of the old row in front of a long run: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/long_strings.py`; Lean checks every program.  `py/after/whole_row.cpp` finds which strings stand between a gap and the first long run left of it.
Each string in `longOnes` and `longTens` is such a string, and LongString.lean proves that the run behind it is not used up before the gap is full, for all blocks of 1,000 words or more.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/

def ml0 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩
def ml1 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
def ml2 : Mark := ⟨bs 24 0xbfabaa, bs 28 0xbfababf, bs 26 0x2fefeaa, bs 30 0x2fefeabf⟩
def ml3 : Mark := ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩
def ml4 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩
def ml5 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩
def ml6 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩
def ml7 : Mark := ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩
def ml8 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩
def ml9 : Mark := ⟨bs 46 0x2abfeaababaa, bs 50 0x2abfeaabababf, bs 48 0xaaffaaaefeaa, bs 52 0xaaffaaaefeabf⟩
def ml10 : Mark := ⟨bs 32 0xaafeabaa, bs 36 0xaafeababf, bs 34 0x2abfafeaa, bs 38 0x2abfafeabf⟩
def ml11 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩
def ml12 : Mark := ⟨bs 72 0xaaaeaeffaafebfeaaa, bs 76 0xaaaeaeffaafebfeaabf, bs 74 0x2aababbfeabfaffbfaa, bs 78 0x2aababbfeabfaffbfabf⟩
def ml13 : Mark := ⟨bs 58 0x2feaeffbfbfeaaa, bs 62 0x2feaeffbfbfeaabf, bs 60 0xbfabbfefeffbfaa, bs 64 0xbfabbfefeffbfabf⟩
def ml14 : Mark := ⟨bs 32 0xbfababaa, bs 36 0xbfabababf, bs 34 0x2feaefeaa, bs 38 0x2feaefeabf⟩
def ml15 : Mark := ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩
def ml16 : Mark := ⟨bs 34 0x2fefeabaa, bs 38 0x2fefeababf, bs 36 0xbfbfafeaa, bs 40 0xbfbfafeabf⟩
def ml17 : Mark := ⟨bs 64 0xbfababbfeabfeaaa, bs 68 0xbfababbfeabfeaabf, bs 66 0x2feaeaeffaaffbfaa, bs 70 0x2feaeaeffaaffbfabf⟩
def ml18 : Mark := ⟨bs 50 0x2abfaffbfabaa, bs 54 0x2abfaffbfababf, bs 52 0xaafebfefefeaa, bs 56 0xaafebfefefeabf⟩
def ml19 : Mark := ⟨bs 40 0xaaaefeabaa, bs 44 0xaaaefeababf, bs 42 0x2aabbfafeaa, bs 46 0x2aabbfafeabf⟩
def ml20 : Mark := ⟨bs 124 0xbfbfeabfeabfeabfefeffaaffbfabaa, bs 128 0xbfbfeabfeabfeabfefeffaaffbfababf, bs 126 0x2feffaaffaaffaaffbfbfeabfefefeaa, bs 130
    0x2feffaaffaaffaaffbfbfeabfefefeabf⟩
def il0 : List Bool := bs 26 0x2feaeff
def il1 : List Bool := bs 18 0x2feff
def il2 : List Bool := bs 70 0x2feffbfbfeaabbfaff
def il3 : List Bool := bs 42 0x2abfaffaaff
def il4 : List Bool := bs 16 0xaaff
def il5 : List Bool := bs 32 0xaaffaaff
def il6 : List Bool := bs 46 0x2feffbfbfaff
def il7 : List Bool := bs 28 0xbfbfaff
def il8 : List Bool := bs 62 0x2feffbfbfefeaeff
def il9 : List Bool := bs 24 0xaaaeff
def il10 : List Bool := bs 76 0xbfbfeabfefeffaaaeff
def il11 : List Bool := bs 70 0x2abfefeaeffbfbfaff
def il12 : List Bool := bs 68 0xaafebfeabfefeaeff
def il13 : List Bool := bs 26 0x2abfaff
def il14 : List Bool := bs 68 0xaaffbfbfeabfefeff
def il15 : List Bool := bs 34 0x2abfefeff
def il16 : List Bool := bs 66 0x2abfeabfeabfefeff
def il17 : List Bool := bs 46 0x2fefebfefeff
def il18 : List Bool := bs 148 0xbfbfefeaeffaafebfefeaeaeffaafebfefeff
def il19 : List Bool := bs 34 0x2feffaaff
def il20 : List Bool := bs 58 0x2abfefeffaaaeff
def il21 : List Bool := bs 34 0x2feaeaeff
def il22 : List Bool := bs 84 0xaaffbfabbfefeffaaaeff
def il23 : List Bool := bs 62 0x2fefebfeabfefeff
def il24 : List Bool := bs 32 0xaaaeaeff
def il25 : List Bool := bs 84 0xbfbfefeaeaeaeffaaaeff
def il26 : List Bool := bs 90 0x2fefebfefeffaafebfefeff
def il27 : List Bool := bs 36 0xbfbfefeff
def il28 : List Bool := bs 104 0xaafebfefeaeaeffaafebfefeff
def il29 : List Bool := bs 42 0x2feffaaaeff
def il30 : List Bool := bs 78 0x2abfefeffbfbfaffaaff
def il31 : List Bool := bs 58 0x2aababbfefeaeff
def il32 : List Bool := bs 60 0xaaffbfbfefeaeff
def il33 : List Bool := bs 50 0x2feaeffaaaeff
def il34 : List Bool := bs 52 0xbfbfefeffaaff
def il35 : List Bool := bs 52 0xbfbfeabfefeff
def il36 : List Bool := bs 68 0xaaffbfbfefeffaaff
def il37 : List Bool := bs 84 0xbfbfeabfefeaeffaaaeff
def il38 : List Bool := bs 34 0x2abfaaeff
def il39 : List Bool := bs 44 0xaafebfefeff

/-! The certificates, the most frequent string first -/

def lo0 : List OneC := [
  ⟨bs 219 0x2bfafeabffebffebfaaafeabffebfaafffafeaabfbfbffeffaafeab, (List.flatten [gs 6, [.ink 2 il0], gs 28, [.lev 15 ml0], gs 5]), 8, bs 201
      0x1feafebfaafffafffafefeafffbffefffaaabaeaebfffbfbfeb, bs 211 0x3ef80ffefe03f8003ffe003fffe03ffff83e003e03ffe0fbfffff, 4, ⟨bs 219
      0x2aaaaabfbffebfaaabaabfaaabbfbfeafebaafebfebbfeaefeffaeb, (List.flatten [[.ink 2 il1], gs 11, [.ink 2 il2], gs 5, [.ink 2 il3, .go [] 0, .go [] 0, .ink 1 il4], gs 6,
      [.ink 2 il4], gs 5, [.ink 1 il5], gs 6, [.ink 2 il0], gs 8, [.lev 5 ml1], gs 18, [.lev 10 ml2]]), 12, bs 67 0x2feabfaaabfefebab, (List.flatten [gs 6, [.ink 1 il6], gs
      4, [.ink 1 il7], gs 9, [.ink 2 il0]]), 24⟩⟩,
  ⟨bs 107 0x2bfaafeabffeafffaaaabaafeab, (List.flatten [gs 10, [.ink 2 il8], gs 3, [.ink 1 il4], gs 3, [.ink 1 il4, .go [] 0, .go [] 0]]), 8, bs 63 0x7fabfafebfaaaeff, bs
      73 0xf8fefff83e0fbfffff, 4, ⟨bs 81 0xaaaaaafebfaaeaabbfeb, (List.flatten [[.ink 1 il9], gs 4, [.ink 2 il9]]), 2, bs 35 0x2aaafeaab, (List.flatten [gs 6, [.lev 4
      ml1]]), 7⟩⟩,
  ⟨bs 215 0x2bfafebfaaabfafebfaaabfafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 il10], gs 5]), 8, bs 197
      0x1feafebfafebfaafebfafebfafffafffeabfefeaeffbfbfaff, bs 207 0x3e03e0ffe3f83ff8fff8003e003e0f83e0fbffe0f83e0fbfffff, 4, ⟨bs 215
      0x2aaaaabfafffbfabaeabfafffbfeaaaababaaffbfabbfefefebfeb, (List.flatten [[.ink 1 il11], gs 3, [.ink 1 il4], gs 10, [.lev 6 ml1], gs 8, [.lev 5 ml1], gs 5, [.ink 1
      il5], gs 16, [.lev 9 ml3], gs 10, [.ink 1 il12], gs 4, [.ink 1 il13], gs 10, [.lev 6 ml1]]), 17, bs 33 0xbfaafeab, (List.flatten [gs 6, [.ink 2 il0]]), 7⟩⟩,
  ⟨bs 201 0xbfabfaafeabaafebfabfaaaeabfabffeaaaaeafffaaeaafeab, (List.flatten [gs 4, [.ink 2 il0], gs 10, [.ink 2 il14], gs 8, [.ink 2 il15], gs 4, [.ink 2 il0], gs 9,
      [.ink 2 il12, .go [] 0, .go [] 0]]), 8, bs 69 0x1ffffeafffafeabfeb, bs 79 0x3ef8fff83e03ffffffff, 4, ⟨bs 87 0x2aaaaafeaabaaabaaffaeb, (List.flatten [[.ink 2 il4], gs
      20, [.lev 11 ml4], gs 5, [.ink 1 il15], gs 3, [.ink 1 il0]]), 10, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 93 0xafebffeaaaaeabffeffaaab, (List.flatten [gs 16, [.lev 9 ml4], gs 3, [.ink 1 il4], gs 7]), 8, bs 93 0x1fefeaaafffaffaaffbfbfeb, bs 103
      0x3ef80ffe3ffe3fff83e0f83fff, 4, ⟨bs 111 0x2aabfbfafeabaabfeabfefeffaeb, [.go [] 0, .go [] 0, .ink 2 il16], 2, bs 45 0xaaafefefeab, (List.flatten [gs 9, [.ink 2 il0],
      gs 6, [.ink 1 il6], gs 4, [.ink 1 il7]]), 24⟩⟩,
  ⟨bs 153 0xafeaafeaafebfabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 il10, .go [] 0]]), 8, bs 119 0x7fabfaabfaabffefeffffefffbfaff, bs 129
      0xf80f83fffe00fe0fffbfff83e03fffff, 4, ⟨bs 137 0xaabfaaaeaaaeabffffbfebabaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 il7], gs 6, [.ink 2 il1], gs 5, [.ink
      1 il4], gs 3, [.ink 1 il7, .go [] 0, .go [] 0, .lev 2 ml5], gs 5, [.ink 2 il9]]), 2, bs 43 0x2aafefefeab, (List.flatten [gs 9, [.ink 2 il0], gs 6, [.ink 1 il6], gs 4,
      [.ink 1 il7]]), 24⟩⟩,
  ⟨bs 205 0xafeaabfbffeaabffebffeafebfabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 il10], gs 4, [.ink 1 il7], gs 6, [.ink 2 il1], gs 5, [.ink 1 il4], gs 3,
      [.ink 1 il7], gs 26, [.lev 14 ml6, .lev 1 ml1], gs 12]), 8, bs 125 0x1feafefefebffefeffbfabfaebaebaeb, bs 135 0x3efbefbefbeffffe03ff800f83ffbfffff, 4, ⟨bs 143
      0x2aaaaaabbfbffeffbfbfeaaaaebaebaebaeb, (List.flatten [gs 12, [.lev 14 ml7], gs 6, [.ink 2 il1]]), 2, bs 55 0x2abfabffefebab, (List.flatten [gs 4, [.ink 1 il7], gs 9,
      [.ink 2 il0], gs 6, [.ink 1 il6]]), 24⟩⟩]

def lo1 : List OneC := [
  ⟨bs 183 0x2feafeabfaaeaabfaafffafeaabfaaabfafebfbfaafeab, (List.flatten [gs 6, [.ink 2 il0], gs 7, [.ink 2 il17], gs 18, [.ink 2 il18], gs 3]), 8, bs 65
      0x1ffffeafefeffaaff, bs 75 0x3e3ffe03ffbffffffff, 4, ⟨bs 83 0x2aaaaaaaaabbfbfeabfeb, (List.flatten [[.ink 1 il19], gs 8, [.lev 5 ml1]]), 2, bs 35 0x2aaafeaab,
      (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 259 0x2feaaabffeabfabfaffffebfaaabfafeabfbfafffabfaabfaafebfaafebfafeab, (List.flatten [gs 6, [.ink 2 il20], gs 18, [.lev 10 ml4], gs 3, [.ink 1 il21], gs 34, [.lev
      18 ml6], gs 4, [.ink 2 il0], gs 10, [.lev 6 ml1], gs 4]), 8, bs 139 0x7ffeaaafefebbffebfefeffbfabfeabbfeb, bs 149 0xfbe3f83e3ffff80ffe03e3f8fe0ffefffffff, 4, ⟨bs 157
      0xaaaaaaafebbfabbfeaaffbfbfeaafeaaaeffaeb, (List.flatten [gs 10, [.ink 2 il22], gs 7, [.ink 1 il23], gs 18, [.lev 10 ml4], gs 5, [.ink 1 il24], gs 24, [.lev 13 ml8],
      gs 8, [.lev 5 ml9], gs 7, [.ink 1 il15], gs 4, [.lev 3 ml10]]), 51, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 105 0xbfaaabfaafefeaefefebfafeab, (List.flatten [gs 12, [.ink 2 il25], gs 3]), 8, bs 71 0x7ffeafeabfabfbffeb, bs 81 0xfbe3f83ffbffefffffff, 4, ⟨bs 89
      0xaaaaaaaabaaaefeaeffaeb, (List.flatten [[.ink 2 il0], gs 8, [.lev 5 ml5]]), 2, bs 35 0x2aaafeaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 261 0xafeabfaafffaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 il10], gs 3]), 8, bs 235
      0x7fabfaafeabffeabffebffebfaafebfbfabffeabfeabffefefffbfbfaff, bs 245 0xf80f83ff800ffe03ffe3ffe03ffff83efff83e003e03ffe03ffefffbfffff, 4, ⟨bs 253
      0xaaaaaaaeabfafeaeaafeaaaeaaaeabfaaeafefeffafeaaaebfabbfefefebfeb, (List.flatten [gs 3, [.ink 1 il11], gs 4, [.ink 2 il0, .go [] 0, .go [] 0, .ink 1 il4], gs 4, [.ink
      1 il1], gs 5, [.ink 1 il5], gs 4, [.ink 2 il0], gs 9, [.ink 2 il15], gs 12, [.ink 2 il26], gs 7, [.ink 2 il1], gs 7, [.ink 2 il20], gs 3, [.ink 1 il0]]), 23, bs 23
      0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 103 0x2bfafebfabfaaaefeaeffffeab, (List.flatten [gs 9, [.ink 2 il27, .go [] 0, .go [] 0, .lev 2 ml1], gs 4]), 8, bs 91 0x7fabfafffafeabfaafebaeb, bs 101
      0xfbefbefffbffe0f800fbfffff, 4, ⟨bs 109 0xaaabfafeffaaabaaaeaabaebaeb, (List.flatten [[.lev 5 ml5], gs 20, [.lev 11 ml4], gs 4, [.ink 2 il9]]), 6, bs 33 0xbfaafeab,
      (List.flatten [gs 6, [.ink 2 il0]]), 7⟩⟩,
  ⟨bs 81 0xbfbfabaafebfbfaafeab, (List.flatten [gs 6, [.ink 2 il0, .go [] 0]]), 8, bs 73 0x1febfbffebaafefffbf, bs 83 0x3e0ffffbffef8fe0fffff, 4, ⟨bs 91
      0x2aaaafeaeffaeaabaafeaeb, (List.flatten [gs 14, [.ink 2 il28], gs 10, [.lev 6 ml11], gs 3, [.ink 1 il0]]), 23, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]),
      7⟩⟩,
  ⟨bs 89 0xabfbfafeafeabfbfaafeab, (List.flatten [gs 6, [.ink 2 il0], gs 10]), 8, bs 117 0x1fffbffebafeabfefeffaaffbfbfeb, bs 127 0x3ef80ffe3ffe03ff8fff83ef800fffff, 4, ⟨bs
      135 0x2abfaaaefffeabaaffbfbfeabfefeffaeb, (List.flatten [[.ink 2 il14], gs 6, [.ink 2 il1], gs 7, [.ink 2 il5], gs 9, [.ink 2 il27], gs 24, [.lev 13 ml12]]), 28, bs
      23 0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩]

def lo2 : List OneC := [
  ⟨bs 111 0x2bfafebfaaaafefffaafebfafeab, (gs 5), 8, bs 133 0x1feafebfafeabfbfabbfffbfbfeaabbfeb, bs 143 0x3ef8fefff80ffe00fe0ffefff83e0fbfffff, 4, ⟨bs 151
      0x2aaaaabfafefebabfaeffaeaefeffaaaeffaeb, (List.flatten [[.ink 2 il29], gs 4, [.ink 1 il4], gs 6, [.ink 1 il19], gs 3, [.ink 1 il4], gs 6, [.ink 2 il1], gs 12, [.ink
      2 il30], gs 10, [.lev 6 ml1], gs 6, [.ink 2 il0], gs 10, [.lev 6 ml1]]), 25, bs 33 0xbfaafeab, (List.flatten [gs 6, [.ink 2 il0]]), 7⟩⟩,
  ⟨bs 101 0xbfaaafeaaafeabfbfabaafeab, (List.flatten [gs 6, [.ink 2 il31], gs 12]), 8, bs 105 0x1febfbffefeffbfabfaebaebaeb, bs 115 0x3efbefbefbeffffe03ff8fe0fffff, 4, ⟨bs
      123 0x2aaaafeaeffbfbfeaaaaebaebaebaeb, (List.flatten [gs 8, [.lev 12 ml13]]), 2, bs 29 0xaafeaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 103 0x2bfafebfaaafefffaeabfafeab, (List.flatten [gs 4, [.ink 2 il9], gs 6, [.ink 2 il1, .go [] 0, .go [] 0]]), 8, bs 87 0x7fabfafffaaffffebfaaff, bs 97
      0xf8fff83e000fff800fbfffff, 4, ⟨bs 105 0xaabfaaaeaabaafebbfaaeabfeb, (List.flatten [[.ink 1 il4], gs 10, [.ink 2 il27], gs 6, [.lev 4 ml1], gs 7, [.ink 2 il15, .go []
      0, .go [] 0, .ink 1 il4], gs 18, [.lev 10 ml4], gs 5, [.ink 1 il15], gs 3, [.ink 1 il0]]), 26, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 249 0xafeabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 il10], gs 7, [.ink 1 il11], gs 4, [.ink 2 il0, .go [] 0, .go [] 0,
      .ink 1 il4], gs 4, [.ink 1 il1], gs 5, [.ink 1 il5], gs 3]), 8, bs 113 0x1feafebfafeabfaaefebfabfbffeb, bs 123 0x3ef8fe0ffe0fbf83efff83e0fbfffff, 4, ⟨bs 131
      0x2aaaaabfafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 il0], gs 10, [.ink 2 il23], gs 6, [.ink 1 il3], gs 4, [.ink 1 il13], gs 10, [.lev 6 ml1]]), 12, bs 33
      0xbfaafeab, (List.flatten [gs 6, [.ink 2 il0]]), 7⟩⟩,
  ⟨bs 73 0xafeabfafeaabaafeab, (gs 5), 8, bs 95 0x7fabfaafebfaafffbfabbfeb, bs 105 0xfbe3f83ff80fff83efffbfffff, 4, ⟨bs 113 0xaaaaaaaeabfaaebfbfefeaeffaeb, (List.flatten
      [[.go [] 0, .go [] 0, .ink 2 il32], gs 14, [.lev 8 ml4], gs 4, [.lev 3 ml5]]), 10, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 115 0x2bfafebfaaaafebffefefebfafeab, (List.flatten [gs 6, [.ink 2 il33, .go [] 0]]), 8, bs 83 0x7fabfafffaaabfafffaff, bs 93 0xf8fffe03ffe0f800fbfffff, 4, ⟨bs 101
      0xaaabfafeffaaabafeffaabfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 il4], gs 4, [.ink 1 il4], gs 4, [.ink 1 il4], gs 6, [.ink 2 il5], gs 4, [.ink 2 il9], gs 16,
      [.lev 10 ml2]]), 26, bs 67 0x2feabfaaabfefebab, (List.flatten [gs 6, [.ink 1 il6], gs 4, [.ink 1 il7], gs 9, [.ink 2 il0]]), 24⟩⟩,
  ⟨bs 129 0xbfaaabfaabfaabfaafebfaafebfafeab, (List.flatten [gs 6, [.ink 2 il20], gs 18, [.lev 10 ml4], gs 3, [.ink 1 il24], gs 6, [.ink 2 il0, .go [] 0]]), 8, bs 31
      0x7ffffabf, bs 41 0xfbffffffff, 4, ⟨bs 49 0xaaaaaaaaaaeb, (List.flatten [gs 8, [.lev 6 ml1]]), 2, bs 35 0x2aaafeaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩]

def lo3 : List OneC := [
  ⟨bs 145 0xafeabfaafffabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 il10, .go [] 0]]), 8, bs 111 0x7fabfaafebfaafeffffefffbfaff, bs 121
      0xf80f83fffefef8fefff80fffbfffff, 4, ⟨bs 129 0xaaaaaaaebfbfeaabbfebabaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 il7], gs 6, [.ink 2 il1], gs 11, [.ink 1
      il34], gs 9, [.ink 2 il19], gs 5, [.ink 2 il0, .lev 1 ml14]]), 3, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 173 0xafebfabfaabfafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 il10], gs 6, [.ink 1 il11], gs 3, [.ink 1 il4], gs 6, [.ink 2 il0, .go [] 0]]), 8, bs
      63 0x7fabffffbffffabf, bs 73 0xfbfffffff8003fffff, 4, ⟨bs 81 0xaabfabfaeaeaaaaaaaeb, (List.flatten [gs 8, [.lev 6 ml1], gs 30, [.lev 16 ml15], gs 9, [.ink 2 il27], gs
      10, [.lev 6 ml1]]), 10, bs 37 0xbfabffeab, (List.flatten [gs 8, [.ink 2 il15]]), 7⟩⟩,
  ⟨bs 179 0x2bfaafeabfabfaabfafeafeaafffaaaeafffaaeaafeab, (List.flatten [gs 4, [.ink 2 il0], gs 9, [.ink 2 il35], gs 11, [.ink 1 il36], gs 4, [.lev 3 ml16, .go [] 0]]), 8,
      bs 69 0x1feafeabfaafefefff, bs 79 0x3e003ffbffefffbfffff, 4, ⟨bs 87 0x2aaaaaababfaeaababbfeb, (List.flatten [[.ink 1 il24], gs 7, [.lev 5 ml5]]), 2, bs 29 0xaafeaab,
      (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 97 0xafeaabfbfbffefefebfafeab, (gs 7), 8, bs 127 0x7fbfbfabbfafffaaffbfabbfeaabbfeb, bs 137 0xfbe3fbffe3f83ff8fff800fbf83ff83fff, 4, ⟨bs 145
      0xaaafeaefeaefffbfeabfefeaeffaaaeffaeb, (List.flatten [gs 3, [.ink 2 il37], gs 6, [.ink 2 il1], gs 3, [.ink 1 il4], gs 9, [.ink 2 il27], gs 3, [.ink 1 il0, .go [] 0,
      .go [] 0, .ink 1 il38]]), 21, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 ml1]]), 7⟩⟩,
  ⟨bs 271 0x2bfaafeaabfaaafeaaabffeabffebfaafffabfaabfafeafebffebfaafebfbfaafeab, (List.flatten [gs 6, [.ink 2 il0], gs 8, [.ink 2 il39, .go [] 0, .ink 1 il13], gs 5, [.ink
      1 il1], gs 10, [.lev 6 ml1], gs 16, [.lev 9 ml17], gs 3, [.ink 2 il0], gs 29, [.lev 16 ml18, .go [] 0, .go [] 0, .lev 2 ml19], gs 3]), 8, bs 51 0x7fbfafefeaeff, bs 61
      0xf8fe0ffe0f83fff, 4, ⟨bs 69 0xaaafefeabbfabbfeb, (List.flatten [[.ink 1 il0], gs 9, [.ink 2 il15], gs 4, [.lev 3 ml10]]), 15, bs 23 0x2feaab, (List.flatten [gs 6,
      [.lev 4 ml1]]), 7⟩⟩]

def longTens : List TenC := [
  ⟨bs 89 0x1aaaebfbfebfbfeabfafeab, (List.flatten [gs 4, [.ink 2 il9], gs 58, [.lev 30 ml20], gs 4, [.ink 1 il0]]), 26, bs 33 0xbfaafeab, (List.flatten [gs 6, [.ink 2
      il0]]), 7⟩]

theorem lo0_ok : lo0.all OneC.long = true := by decide +kernel
theorem lo1_ok : lo1.all OneC.long = true := by decide +kernel
theorem lo2_ok : lo2.all OneC.long = true := by decide +kernel
theorem lo3_ok : lo3.all OneC.long = true := by decide +kernel
theorem longTens_ok : longTens.all TenC.long = true := by decide +kernel

def longOnes : List OneC := lo0 ++ lo1 ++ lo2 ++ lo3

theorem longOnes_ok : longOnes.all OneC.long = true := by
  simp only [longOnes, List.all_append, lo0_ok, lo1_ok, lo2_ok, lo3_ok, Bool.and_self]

/-- **26 strings in front of the run of a block of n words**: after 7 n packets, more than fit into the gap, a part of the run is still there. -/
theorem long_ones {C : OneC} (hC : C ∈ longOnes) {n : Nat} (hn : 1000 ≤ n) (Y : Tape) :
    ∃ t v f j, 7 * n ≤ t ∧ 1 ≤ j ∧ Row v f ∧
      Trips t (app C.F (rep (6 * n + 7) [true] (app [false, true, false] Y))) (f (app C.T.A (rep j tn (app (Os 6) Y)))) :=
  one_long (List.all_eq_true.mp longOnes_ok C hC) hn Y

theorem long_tens {C : TenC} (hC : C ∈ longTens) {n m : Nat} (hn : 1000 ≤ n) (hm : 3 * n ≤ m) (Y : Tape) :
    ∃ t v f j, 7 * n ≤ t ∧ 1 ≤ j ∧ Row v f ∧ Trips t (app C.F (rep m tn Y)) (f (app C.A (rep j tn Y))) :=
  ten_long (List.all_eq_true.mp longTens_ok C hC) hn hm Y

theorem long_count : longOnes.length = 26 ∧ longTens.length = 1 := by decide

end H60438

#print axioms H60438.long_ones
#print axioms H60438.long_tens
