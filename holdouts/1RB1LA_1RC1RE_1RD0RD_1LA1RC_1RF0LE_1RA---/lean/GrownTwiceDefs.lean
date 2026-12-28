import GrownTwice

/-!
# The last strings of the old row with an erased run, the data: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/

def nh0 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def nh1 : Mark := ⟨bs 64 0xbfbfeabfeaababaa, bs 68 0xbfbfeabfeaabababf, bs 66 0x2feffaaffaaaefeaa, bs 70 0x2feffaaffaaaefeabf⟩

def nh2 : Mark := ⟨bs 46 0x2abfeabfeaaa, bs 50 0x2abfeabfeaabf, bs 48 0xaaffaaffbfaa, bs 52 0xaaffaaffbfabf⟩

def nh3 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩

def nh4 : Mark := ⟨bs 24 0xbfabaa, bs 28 0xbfababf, bs 26 0x2fefeaa, bs 30 0x2fefeabf⟩

def nh5 : Mark := ⟨bs 58 0x2feffaaffbfabaa, bs 62 0x2feffaaffbfababf, bs 60 0xbfbfeabfefefeaa, bs 64 0xbfbfeabfefefeabf⟩

def nh6 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩

def nh7 : Mark := ⟨bs 74 0x2abfefeffaafebfeaaa, bs 78 0x2abfefeffaafebfeaabf, bs 76 0xaaffbfbfeabfaffbfaa, bs 80 0xaaffbfbfeabfaffbfabf⟩

def nh8 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def nh9 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def nh10 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩

def nh11 : Mark := ⟨bs 56 0xaafebfeaababaa, bs 60 0xaafebfeaabababf, bs 58 0x2abfaffaaaefeaa, bs 62 0x2abfaffaaaefeabf⟩

def nh12 : Mark := ⟨bs 46 0x2aababbfeaaa, bs 50 0x2aababbfeaabf, bs 48 0xaaaeaeffbfaa, bs 52 0xaaaeaeffbfabf⟩

def nh13 : Mark := ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩

def nh14 : Mark := ⟨bs 40 0xbfbfeaabaa, bs 44 0xbfbfeaababf, bs 42 0x2feffaafeaa, bs 46 0x2feffaafeabf⟩

def nh15 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩

def nh16 : Mark := ⟨bs 100 0xbfbfeabfaffaaffaafeababaa, bs 104 0xbfbfeabfaffaaffaafeabababf, bs 102 0x2feffaafebfeabfeabfaaefeaa, bs 106 0x2feffaafebfeabfeabfaaefeabf⟩

def nh17 : Mark := ⟨bs 40 0xbfabbfeaaa, bs 44 0xbfabbfeaabf, bs 42 0x2feaeffbfaa, bs 46 0x2feaeffbfabf⟩

def nh18 : Mark := ⟨bs 66 0x2feffaaffbfbfeaaa, bs 70 0x2feffaaffbfbfeaabf, bs 68 0xbfbfeabfefeffbfaa, bs 72 0xbfbfeabfefeffbfabf⟩

def nh19 : Mark := ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩

def nh20 : Mark := ⟨bs 74 0x2fefebfeabfeabfeaaa, bs 78 0x2fefebfeabfeabfeaabf, bs 76 0xbfbfaffaaffaaffbfaa, bs 80 0xbfbfaffaaffaaffbfabf⟩

def nh21 : Mark := ⟨bs 58 0x2feffbfbfeaabaa, bs 62 0x2feffbfbfeaababf, bs 60 0xbfbfefeffaafeaa, bs 64 0xbfbfefeffaafeabf⟩

def nh22 : Mark := ⟨bs 64 0xaaffaaffbfbfeaaa, bs 68 0xaaffaaffbfbfeaabf, bs 66 0x2abfeabfefeffbfaa, bs 70 0x2abfeabfefeffbfabf⟩

def jh0 : List Bool := bs 96 0xbfbfeabfefeffaaffbfbfaff

def jh1 : List Bool := bs 34 0x2feffaaff

def jh2 : List Bool := bs 24 0xaaaeff

def jh3 : List Bool := bs 18 0x2feff

def jh4 : List Bool := bs 26 0x2abfaff

def jh5 : List Bool := bs 16 0xaaff

def jh6 : List Bool := bs 76 0xbfbfeabfefeffaaaeff

def jh7 : List Bool := bs 70 0x2abfefeaeffbfbfaff

def jh8 : List Bool := bs 44 0xbfbfaffaaff

def jh9 : List Bool := bs 86 0x2feffbfababbfeabfefeff

def jh10 : List Bool := bs 26 0x2feaeff

def jh11 : List Bool := bs 28 0xbfbfaff

def jh12 : List Bool := bs 36 0xbfbfefeff

def jh13 : List Bool := bs 46 0x2fefebfefeff

def jh14 : List Bool := bs 112 0xbfbfeabfefeaeaeffaafebfefeff

def jh15 : List Bool := bs 68 0xbfbfeabfeabfefeff

def jh16 : List Bool := bs 48 0xaaaeaeffaaff

def jh17 : List Bool := bs 46 0x2feffbfbfaff

def jh18 : List Bool := bs 66 0x2abfeabfaaeaeaeff

def jh19 : List Bool := bs 32 0xaaffaaff

def jh20 : List Bool := bs 78 0x2abfaffbfbfaffaaaeff

def jh21 : List Bool := bs 34 0x2abfefeff

def jh22 : List Bool := bs 62 0x2fefebfeabfefeff

def jh23 : List Bool := bs 108 0xbfbfeabfeaababbfefeffaaaeff

def jh24 : List Bool := bs 54 0x2feaeffbfbfaff

def jh25 : List Bool := bs 52 0xaaaefebfefeff

def jh26 : List Bool := bs 66 0x2abfeabfeabfefeff

def jh27 : List Bool := bs 44 0xbfbfefeaeff

def jh28 : List Bool := bs 122 0x2feffaaffaaffbfbfefeffbfbfefeff

def jh29 : List Bool := bs 42 0x2feffaaaeff

def jh30 : List Bool := bs 76 0xaafebfeabfeabfefeff

def jh31 : List Bool := bs 70 0x2feffbfbfeaabbfaff

def jh32 : List Bool := bs 42 0x2abfaffaaff

def jh33 : List Bool := bs 136 0xbfabbfeabfaaeffaaaefeababbfaaeaeff

def jh34 : List Bool := bs 36 0xbfbfaaeff

def jh35 : List Bool := bs 88 0xaafebfeabfefefebfefeff

def jh36 : List Bool := bs 84 0xbfbfeabfeabfefeffaaff

def jh37 : List Bool := bs 94 0x2abfefeaeaeaeaefebfefeff

def jh38 : List Bool := bs 94 0x2abfeaabbfafeabbfaaeaeff

def jh39 : List Bool := bs 98 0x2fefebfefeffaaffbfabbfaff

def jh40 : List Bool := bs 98 0x2abfafebfaaeffbfbfaffaaff

def jh41 : List Bool := bs 40 0xaaffaaaeff

def jh42 : List Bool := bs 50 0x2feffaaaeaeff

def jh43 : List Bool := bs 52 0xbfabbfefeaeff

/-! The tapes behind the erased runs -/

def ct0 : B :=
  .lev false (bs 190 0x1d757555d57f5fd57ffd57f7ffd55fd7f55fdfd7ffd7f555) (bs 201 0xebabaaaeabfafebfafeaabbfebabaafebfaaeaeffaabfafeab) 20 (List.flatten [gs 4, [.ink 2 jh2],
    gs 28]) 15 ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩ (bs 155 0x3aeaeafebaafebfafeababfaeaaffaeaabfeaab)

def ct1 : B :=
  .run false (bs 132 0x55fdfd7ffd7f555fd555fd7f5fd57f555) (bs 143 0x2afefebffebfaaafebfaafebfaaeabfafeab) 20 (List.flatten [gs 4, [.ink 2 jh2], gs 7, [.ink 2 jh13], gs 7])
    (bs 123 0x7faafefebffffbfbffeabfaffbfbfeb) (bs 133 0xfbe03ff80fbffe003ff83f800ffe0f800) true ct0
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 160 0xaaaefffebfeaabfebafeaeaeffaafebfefeffaeb, (List.flatten [[.ink 2 jh2, .ink 2 jh13], gs 4, [.go [1, 2] 2, .go [] 0, .go [] 0, .ink 2
    jh14], gs 11]), (.over [1] (bs 112 0xffffebfafefeffaaffaaffbfbfeb) (bs 106 0x1f7c07ff1fff1fff01ffc1f07c0) 4 (bs 138 0x2feaaffaeaafeabbfbfeabfeabfefeffaeb) [.run [.go
    [] 0, .ink 2 jh15] 12 (bs 62 0x2feaaffaeaafefeb) 12, .run [.go [] 0] 12 (bs 66 0x2feaaffaeafefeaeb) 12, .run [.go [] 0] 12 (bs 70 0x2feaaffaeafefffaeb) 12, .run [.go
    [] 0, .ink 2 jh10] 12 (bs 36 0xbffeabfeb) 12, .far 0 (bs 29 0xf8fff80) [2] (bs 44 0xfebbfeabfeb)] (bs 44 0xfebbfeabfeb) 30 (List.flatten [[.ink 2 jh2, .ink 2 jh13,
    .ink 2 jh14, .ink 2 jh15, .ink 2 jh10], gs 3, [.ink 1 jh16], gs 6, [.ink 2 jh3], gs 4, [.ink 1 jh4], gs 8]) 5 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20
    0xbfabf⟩ (bs 208 0xababababababababababababababababababababababfebaaaab))⟩

def ct2 : B :=
  .lev false (bs 355 0x557fd57fd77f577fdfdfd7fd77f7fd57fdfdff555dff5d7555dff5d757555d57f5fd57ffd57f7ffd55fd7f555) (bs 366
    0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebabaaaeabfafeabffeabfbffffaafebfafeab) 20 (List.flatten [gs 12, [.ink 2 jh6], gs 3, [.go [1] 0, .go [] 0, .go
    [] 0, .ink 1 jh24], gs 5, [.ink 1 jh19], gs 6]) 4 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 254
    0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaafffebaaaab)

def ct3 : B :=
  .sep false (bs 42 0x157ffd7f555) 20 0 (bs 63 0xfe0f83e0f80fff8) false ct2
  ⟨[1, 1, 1], 0, bs 244 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebafffeabaabfafeab, (List.flatten [gs 4, [.ink 2 jh2, .go [] 0, .go [1, 1] 0], gs 24]), (.lev 14 ⟨bs 50
    0x2abfefefeabaa, bs 54 0x2abfefefeababf, bs 52 0xaaffbfbfafeaa, bs 56 0xaaffbfbfafeabf⟩ (bs 186 0x2abfeabfebbfabbfefefebfebbfbfebffeaafeaafefebab))⟩

def ct4 : B :=
  .sep false (bs 36 0x5fd57f555) 20 0 (bs 57 0x3f83e0fbffe0f8) false ct3
  ⟨[1, 1, 1], 0, bs 88 0xaaaeffaebbfaaeabfafeab, (List.flatten [gs 4, [.ink 2 jh2, .go [] 0, .go [1] 0], gs 3, [.go [] 1, .go [] 0]]), (.over [1] (bs 92
    0xfeaaffffeaabbfaffbfbfeb) (bs 86 0x1f7c07ff01f7f7ffc1fc1f) 1 (bs 94 0x2fefebabaaaefebfefeffaeb) [.run [.go [] 0, .ink 2 jh25, .ink 1 jh11] 12 ([]) 12, .run [.go []
    0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12, .far 0 (bs 29 0xf8fff80) [2] (bs 44 0xfebbfeabfeb)] (bs
    44 0xfebbfeabfeb) 30 (List.flatten [[.ink 2 jh2, .ink 2 jh25, .ink 1 jh11], gs 3, [.ink 1 jh16], gs 6, [.ink 2 jh3], gs 4, [.ink 1 jh4], gs 8]) 5 ⟨bs 14 0x2aaa, bs 18
    0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 208 0xababababababababababababababababababababababfebaaaab))⟩

def ct5 : B :=
  .run false (bs 60 0x5fd557f55fff555) (bs 71 0x2fefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jh10, .go [] 0, .go [] 0]]) (bs 59 0x7fafefefeabffeb) (bs 69
    0xfbe03ffe0ffe0f800) false ct4
  ⟨[1, 1, 1, 1, 1], 0, bs 316 0xaafebfebbfbfebaeaababbfeabfebbfbfaffaeaabbfaffbfbfebaeaabbfebaefeabbfabafeffaeb, (List.flatten [[.ink 2 jh10], gs 3, [.go [1] 0, .ink 2
    jh21], gs 3, [.go [1] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 jh3], gs 8, [.ink 2 jh12], gs 4]), (.lev 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
    (bs 240 0xaafebfebbfbfebaeaababbfeabfebbfbfaffaeaabbfaffbfbfebfeabfaeb))⟩

def ct6 : B :=
  .run false (bs 60 0x5fd557f55fff555) (bs 71 0x2fefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jh10, .go [] 0, .go [] 0]]) (bs 59 0x7fafefefeabffeb) (bs 69
    0xfbe03ffe0ffe0f800) true ct4
  ⟨[1, 1, 1, 1, 1], 0, bs 314 0x2abfaffaefeffaebaaaeaeffaaffaefefebfebaaaefebfefeffaebaaaeffaebaaabbfabafeffaeb, (List.flatten [[.ink 2 jh10], gs 3, [.go [1] 0, .ink 2
    jh21], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 jh3], gs 4, [.go [1] 0, .go [1] 0], gs 3, [.ink 2 jh29, .go [] 0, .go [] 0, .ink 1 jh4, .go [] 0, .go
    [1] 0], gs 3, [.go [1, 1, 1, 1] 0], gs 12]), (.lev 10 ⟨bs 44 0xbfbfafeabaa, bs 48 0xbfbfafeababf, bs 46 0x2fefebfafeaa, bs 50 0x2fefebfafeabf⟩ (bs 168
    0xaafebfebbfbfebaeaabfebfeabfaabfebabfefebab))⟩

def ct7 : B :=
  .sep false (bs 36 0x5fd57f555) 20 0 (bs 57 0x3f83e0fbffe0f8) true ct3
  ⟨[1, 1, 1], 0, bs 86 0x2aabbfebaeaaaeabfafeab, (List.flatten [gs 4, [.ink 2 jh2], gs 3, [.go [1] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 1, .go [] 0]]), (.over [1] (bs
    94 0x3ffeabfaffaaffaaffbfbfeb) (bs 88 0x7df01ffc7ffc7ffc07dfff) 0 (bs 88 0xaafebfeabfeabfefeffaeb) [.run [.go [] 0, .ink 2 jh30] 12 (bs 12 0xfeb) 11, .run [.go [] 0]
    12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12, .far 0 (bs 29 0xf8fff80) [2] (bs 44 0xfebbfeabfeb)] (bs 44 0xfebbfeabfeb) 30 (List.flatten [[.ink
    2 jh2, .ink 2 jh30], gs 3, [.ink 1 jh16], gs 6, [.ink 2 jh3], gs 4, [.ink 1 jh4], gs 8]) 5 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 208
    0xababababababababababababababababababababababfebaaaab))⟩

def ct8 : B :=
  .run false (bs 60 0x5fd557f55fff555) (bs 71 0x2fefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jh10, .go [] 0, .go [] 0]]) (bs 59 0x7fafefefeabffeb) (bs 69
    0xfbe03ffe0ffe0f800) false ct7
  ⟨[1, 1, 1, 1, 1], 0, bs 306 0x2abfaffaefeffaebaaaeaeffaaffaeabfaffaaffaaffbfbfebaeaabbfebaefeabbfabafeffaeb, (List.flatten [[.ink 2 jh10], gs 3, [.go [1] 0, .ink 2 jh21],
    gs 3, [.go [1] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 jh3], gs 8, [.ink 2 jh12], gs 4]), (.lev 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 230
    0x2abfaffaefeffaebaaaeaeffaaffaeabfaffaaffaaffbfbfebfeabfaeb))⟩

def ct9 : B :=
  .run false (bs 60 0x5fd557f55fff555) (bs 71 0x2fefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jh10, .go [] 0, .go [] 0]]) (bs 59 0x7fafefefeabffeb) (bs 69
    0xfbe03ffe0ffe0f800) true ct7
  ⟨[1, 1, 1, 1, 1], 0, bs 304 0xaafebfebbfbfebaeaababbfeabfebaafebfeabfeabfefeffaebaaaeffaebaaabbfabafeffaeb, (List.flatten [[.ink 2 jh10], gs 3, [.go [1] 0, .ink 2 jh21],
    gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 jh3], gs 4, [.go [1] 0, .go [1] 0], gs 3, [.ink 2 jh29, .go [] 0, .go [] 0, .ink 1 jh4, .go [] 0, .go [1] 0],
    gs 11, [.go [1, 1] 0]]), (.lev 8 ⟨bs 48 0xaaffaafeabaa, bs 52 0xaaffaafeababf, bs 50 0x2abfeabfafeaa, bs 54 0x2abfeabfafeabf⟩ (bs 158
    0x2abfaffaefeffaebaaaeaeffaaffaebfbfeaeaab))⟩

def ct10 : B :=
  .sep false (bs 42 0x157ffd7f555) 20 0 (bs 63 0xfe0f83e0f80fff8) true ct2
  ⟨[1, 1, 1], 0, bs 242 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffabfaffaaffaaabaabfafeab, (List.flatten [gs 4, [.ink 2 jh2], gs 6]), (.lev 4 ⟨bs 22 0x2aabaa, bs 26
    0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩ (bs 200 0xaaffaaffaefeaeffbfbfaffaefeffafebfababfaafffaaabab))⟩

def ct11 : B :=
  .sep false (bs 36 0x5fd57f555) 20 0 (bs 57 0x3f83e0fbffe0f8) false ct10
  ⟨[1, 1, 1], 0, bs 88 0xaaaeffaebbfaaeabfafeab, (List.flatten [gs 4, [.ink 2 jh2, .go [] 0, .go [1] 0], gs 3, [.go [] 1, .go [] 0]]), (.over [1] (bs 92
    0xfeaaffffeaabbfaffbfbfeb) (bs 86 0x1f7c07ff01f7f7ffc1fc1f) 1 (bs 94 0x2fefebabaaaefebfefeffaeb) [.run [.go [] 0, .ink 2 jh25, .ink 1 jh11] 12 ([]) 12, .run [.go []
    0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12, .far 0 (bs 29 0xf8fff80) [2] (bs 44 0xfebbfeabfeb)] (bs
    44 0xfebbfeabfeb) 30 (List.flatten [[.ink 2 jh2, .ink 2 jh25, .ink 1 jh11], gs 3, [.ink 1 jh16], gs 6, [.ink 2 jh3], gs 4, [.ink 1 jh4], gs 8]) 5 ⟨bs 14 0x2aaa, bs 18
    0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 208 0xababababababababababababababababababababababfebaaaab))⟩

def ct12 : B :=
  .run false (bs 60 0x5fd557f55fff555) (bs 71 0x2fefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jh10, .go [] 0, .go [] 0]]) (bs 59 0x7fafefefeabffeb) (bs 69
    0xfbe03ffe0ffe0f800) false ct11
  ⟨[1, 1, 1, 1, 1], 0, bs 316 0xaafebfebbfbfebaeaababbfeabfebbfbfaffaeaabbfaffbfbfebaeaabbfebaefeabbfabafeffaeb, (List.flatten [[.ink 2 jh10], gs 3, [.go [1] 0, .ink 2
    jh21], gs 3, [.go [1] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 jh3], gs 8, [.ink 2 jh12], gs 4]), (.lev 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
    (bs 240 0xaafebfebbfbfebaeaababbfeabfebbfbfaffaeaabbfaffbfbfebfeabfaeb))⟩

def ct13 : B :=
  .run false (bs 60 0x5fd557f55fff555) (bs 71 0x2fefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jh10, .go [] 0, .go [] 0]]) (bs 59 0x7fafefefeabffeb) (bs 69
    0xfbe03ffe0ffe0f800) true ct11
  ⟨[1, 1, 1, 1, 1], 0, bs 314 0x2abfaffaefeffaebaaaeaeffaaffaefefebfebaaaefebfefeffaebaaaeffaebaaabbfabafeffaeb, (List.flatten [[.ink 2 jh10], gs 3, [.go [1] 0, .ink 2
    jh21], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 jh3], gs 4, [.go [1] 0, .go [1] 0], gs 3, [.ink 2 jh29, .go [] 0, .go [] 0, .ink 1 jh4, .go [] 0, .go
    [1] 0], gs 3, [.go [1, 1, 1, 1] 0], gs 12]), (.lev 10 ⟨bs 44 0xbfbfafeabaa, bs 48 0xbfbfafeababf, bs 46 0x2fefebfafeaa, bs 50 0x2fefebfafeabf⟩ (bs 168
    0xaafebfebbfbfebaeaabfebfeabfaabfebabfefebab))⟩

def ct14 : B :=
  .sep false (bs 36 0x5fd57f555) 20 0 (bs 57 0x3f83e0fbffe0f8) true ct10
  ⟨[1, 1, 1], 0, bs 86 0x2aabbfebaeaaaeabfafeab, (List.flatten [gs 4, [.ink 2 jh2], gs 3, [.go [1] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 1, .go [] 0]]), (.over [1] (bs
    94 0x3ffeabfaffaaffaaffbfbfeb) (bs 88 0x7df01ffc7ffc7ffc07dfff) 0 (bs 88 0xaafebfeabfeabfefeffaeb) [.run [.go [] 0, .ink 2 jh30] 12 (bs 12 0xfeb) 11, .run [.go [] 0]
    12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12, .far 0 (bs 29 0xf8fff80) [2] (bs 44 0xfebbfeabfeb)] (bs 44 0xfebbfeabfeb) 30 (List.flatten [[.ink
    2 jh2, .ink 2 jh30], gs 3, [.ink 1 jh16], gs 6, [.ink 2 jh3], gs 4, [.ink 1 jh4], gs 8]) 5 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 208
    0xababababababababababababababababababababababfebaaaab))⟩

def ct15 : B :=
  .run false (bs 60 0x5fd557f55fff555) (bs 71 0x2fefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jh10, .go [] 0, .go [] 0]]) (bs 59 0x7fafefefeabffeb) (bs 69
    0xfbe03ffe0ffe0f800) false ct14
  ⟨[1, 1, 1, 1, 1], 0, bs 306 0x2abfaffaefeffaebaaaeaeffaaffaeabfaffaaffaaffbfbfebaeaabbfebaefeabbfabafeffaeb, (List.flatten [[.ink 2 jh10], gs 3, [.go [1] 0, .ink 2 jh21],
    gs 3, [.go [1] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 jh3], gs 8, [.ink 2 jh12], gs 4]), (.lev 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 230
    0x2abfaffaefeffaebaaaeaeffaaffaeabfaffaaffaaffbfbfebfeabfaeb))⟩

def ct16 : B :=
  .run false (bs 60 0x5fd557f55fff555) (bs 71 0x2fefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jh10, .go [] 0, .go [] 0]]) (bs 59 0x7fafefefeabffeb) (bs 69
    0xfbe03ffe0ffe0f800) true ct14
  ⟨[1, 1, 1, 1, 1], 0, bs 304 0xaafebfebbfbfebaeaababbfeabfebaafebfeabfeabfefeffaebaaaeffaebaaabbfabafeffaeb, (List.flatten [[.ink 2 jh10], gs 3, [.go [1] 0, .ink 2 jh21],
    gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 jh3], gs 4, [.go [1] 0, .go [1] 0], gs 3, [.ink 2 jh29, .go [] 0, .go [] 0, .ink 1 jh4, .go [] 0, .go [1] 0],
    gs 11, [.go [1, 1] 0]]), (.lev 8 ⟨bs 48 0xaaffaafeabaa, bs 52 0xaaffaafeababf, bs 50 0x2abfeabfafeaa, bs 54 0x2abfeabfafeabf⟩ (bs 158
    0x2abfaffaefeffaebaaaeaeffaaffaebfbfeaeaab))⟩

def ct17 : B :=
  .lev false (bs 114 0x17f57f5fff5fd57ffd57ffd57f555) (bs 125 0x1fafebfbfeaaaebfbfebfbfeabfafeab) 20 (List.flatten [gs 4, [.ink 2 jh2], gs 42]) 22 ⟨bs 90
    0x2abfeabfefeffaaffbfabaa, bs 94 0x2abfeabfefeffaaffbfababf, bs 92 0xaaffaaffbfbfeabfefefeaa, bs 96 0xaaffaaffbfbfeabfefefeabf⟩ (bs 51 0x7ffafffaafeab)

def ct18 : B :=
  .run false (bs 70 0x17f5557f5fd7f55555) (bs 81 0xbfaaabfafebfbfaafeab) 20 (List.flatten [gs 6, [.ink 2 jh10, .go [] 0]]) (bs 73 0x1febfafeabfafefffbf) (bs 83
    0x3e0ffff83efff83e0f800) false ct17
  ⟨[1, 1, 1, 1, 1], 0, bs 116 0xaaaeffaebbfafeabaafeabaafeaeb, (List.flatten [[.ink 2 jh10], gs 5, [.ink 2 jh13, .go [] 0, .go [1] 0], gs 4, [.go [] 1, .go [] 0]]), (.over
    [1] (bs 106 0x3ffeabfaffaaffbfbfaffbfbfeb) (bs 100 0x7df01ffc07c1ffc7ffc07dfff) 0 (bs 100 0xaafebfeabfefefebfefeffaeb) [.run [.go [] 0, .ink 2 jh35] 12 (bs 12 0xfeb)
    11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12, .far 0 (bs 29 0xf8fff80) [2] (bs 44 0xfebbfeabfeb)] (bs 44 0xfebbfeabfeb) 30
    (List.flatten [[.ink 2 jh10, .ink 2 jh13, .ink 2 jh35], gs 3, [.ink 1 jh16], gs 6, [.ink 2 jh3], gs 4, [.ink 1 jh4], gs 8]) 5 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16
    0xbfaa, bs 20 0xbfabf⟩ (bs 208 0xababababababababababababababababababababababfebaaaab))⟩

def ct19 : B :=
  .lev false (bs 152 0x7f5fff57f5fd5fd7f57f5fd7f5557f557f5555) (bs 163 0x3fafffabfafeafebfabfafebfaaabffeaabaafeab) 20 (List.flatten [gs 8, [.ink 2 jh27], gs 5, [.ink 1
    jh19], gs 8, [.ink 2 jh21], gs 18]) 10 ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩ (bs 81 0xfffabfabfaeaeaabbfab)

def ct20 : B :=
  .hit false (bs 128 0x5fd557f5fd57f55d5fd7555d55755555) (bs 139 0x2feaabfafeabfaaeafebaaaeaabbfaafeab) 20 (List.flatten [gs 6, [.ink 2 jh10], gs 7, [.ink 2 jh3], gs 4,
    [.ink 2 jh10], gs 5, [.ink 2 jh3], gs 3, [.ink 1 jh5], gs 5]) (bs 103 0x7ffefeaeabfafefebfffbfbfeb) (bs 113 0xfbe03ffbf8fe0fff83ef800fffff) 8 16 (bs 145
    0xaaaaaaaafeaabbfffaaebfabbfeaefeffaeb) (List.flatten [[.ink 2 jh10, .ink 2 jh3, .ink 2 jh10, .ink 2 jh3, .ink 1 jh5, .ink 2 jh3], gs 7, [.ink 2 jh40], gs 6]) 4 ⟨bs
    14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 19 0x7eaab)

/-! How the new stocks are used -/

def ld0 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 98 0x2feaaffaeabffeabafefebfeb) 12, .run [.go [] 0] 12 (bs 102 0x2feaaffaeabffeabfefefebfeb) 12, .run [.go [] 0] 12 (bs 106
    0x2fffaaffaebfbfeabfefefebfeb) 12, .run [.go [] 0] 12 (bs 110 0x2fffaaffaffbfbfeabfefefebfeb) 12, .far 0 (bs 103 0x3e03e0ffe3ffe03ff80f8fff80) [2] (bs 118
    0x3faeffafeaaffbfbfeabfefefebfeb), .run [.go [] 0] 12 (bs 122 0x3faeffafffaaffbfbfeabfefefebfeb) 12, .run [.go [] 0] 12 (bs 150
    0x3faeaaaaffaeafeffaaffbfbfeabfefefebfeb) 9, .run [.go [] 0] 12 (bs 154 0x3faeaaaaffaefefeffaaffbfbfeabfefefebfeb) 12, .run [.go [] 0, .ink 1 jh0] 12 (bs 72
    0xbfaabfebaafeababab) 10, .run [.go [] 0] 12 (bs 76 0xbfaabfebaafeababfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaafebfaabfeb) 12, .run [.go [] 0] 12 (bs 84
    0xbfaabfebaafebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfebaafffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeabfebafeabfbfeabfeb) 12, .run [.go [] 0] 12 (bs
    96 0xbffeabfebafebfbfbfeabfeb) 12, .far 0 (bs 89 0xf8fff80ffe0f83ef8fff80) [2] (bs 104 0xfebbfeabfffafeabbfbfeabfeb), .run [.go [] 0, .ink 1 jh1] 12 (bs 68
    0xfebbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 72 0xfebbfeabffffefeaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebbfeabffffefffaeb) 12, .run [.go [] 0] 12 (bs 80
    0xfebbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 jh2] 12 (bs 48 0xfebbfffaaaab) 12, .run [.go [] 0] 12 (bs 52 0xfebbfffaaafeb) 12, .run [.go [] 0] 12 (bs 56
    0xfebbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 60 0xfebbfffbfabfaeb) 12, .run [.go [] 0, .lev 3 nh0] 12 (bs 56 0xfebaafeabfebab) 9, .run [.go [] 0] 12 (bs 60
    0xfebaafeabfebfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaaaebfaabfeb) 10, .run [.go [] 0] 12 (bs 84 0xbfaabfebaaaebffeabfeb) 12, .run [.go [] 0] 12 (bs 88
    0xbfaabfebabffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebbfaaabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbfaabfebbfaabfbfbfeabfeb) 12, .run [.go [] 0, .ink
    1 jh1] 12 (bs 60 0xbfaabfebbffeaab) 12, .run [.go [] 0] 12 (bs 64 0xbfaabfebbffeafeb) 12, .run [.go [] 0] 12 (bs 68 0xbffeabfebaaaaaaeb) 12, .run [.go [] 0] 12 (bs 72
    0xbffeabfebaaaabfaeb) 12, .run [.go [] 0] 12 (bs 76 0xbffeabfebaafeaabaeb) 12, .run [.go [] 0] 12 (bs 80 0xbffeabfebaafeafebaeb) 12, .run [.go [] 0] 12 (bs 84
    0xbffeabfebafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfebafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeabfebafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs
    96 0xbffeabfebafefeafebaebaeb) 12, .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb), .run [.go [] 0] 12 (bs 108
    0xfebbfeabfffaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xfebbfeabfffaaefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebbfeabfffaaefeafebaebaebaeb) 12, .run
    [.go [] 0, .lev 8 nh0] 12 (bs 58 0x3faeffaafffefeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 66 0x3faeffafeaafffaeb) 12, .run [.go
    [] 0] 12 (bs 70 0x3faeffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 74 0x3faeffaffffefeffaeb) 12, .run [.go [] 0, .ink 2 jh3] 12 (bs 72 0xfebaaaabfffaafebab) 9, .run
    [.go [] 0] 12 (bs 76 0xfebaaaabfffaafebfeb) 12, .run [.go [] 0, .ink 1 jh4] 12 (bs 64 0xbfaabfebaafeabab) 10, .run [.go [] 0] 12 (bs 68 0xbfaabfebaafeabfeb) 12, .run
    [.go [] 0, .ink 1 jh5] 12 (bs 50 0x2fffaaffaeaab) 12, .run [.go [] 0] 12 (bs 54 0x2fffaaffaeafeb) 12, .run [.go [] 0] 12 (bs 58 0x2fffaafffeaaaeb) 12, .run [.go [] 0]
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
    [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 17 nh1] 12 (bs 56 0xbffeabfffafeab) 12]

def ld1 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeffababfaebaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeffbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 102
    0x3faeaaaaeaeffbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaebfabaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaebfababfaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 114 0x3faeaaaaffaebfbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaebfbfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 122
    0x3faeaaaaffaffbfabaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffbfababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x3faeaaaaffaffbfbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x3faeaaaaffaffbfbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x3faeabfafeaaffbfabaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffbfababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x3faeabfafeaaffbfbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x3faeabfafeaaffbfbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x3faeabfafffaaffbfabaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffbfababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x3faeabfafffaaffbfbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 166 0x3faeabfafffaaffbfbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 186
    0x2feaaffaeabffeffaaffbfabaaaebaebaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffbfababfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194
    0x2feaaffaeabffeffaaffbfbfaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198 0x2feaaffaeabffeffaaffbfbfaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    202 0x2feaaffaebfaafeffaaffbfabaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffbfababfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 210 0x2feaaffaebfaafeffaaffbfbfaaabaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 214 0x2feaaffaebfaafeffaaffbfbfaafebaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffbfabaaaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 222
    0x2feaaffaebfafefeffaaffbfababfaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226 0x2feaaffaebfafefeffaaffbfbfaaabaebaebaebaebaebaebaebaebaeb) 12, .run [.go
    [] 0] 12 (bs 230 0x2feaaffaebfafefeffaaffbfbfaafebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 20 nh5] 12 (bs 56 0xbffeabfffafeab) 12]

def ld2 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 118 0x2feabbfefffaeaaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x2feabbfefffaeaaaefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 126
    0x2feabbfefffaeaaaefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 nh0] 12 (bs 68 0xbfaaeffbffebaafeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfabfeabbfebaaaeb) 11, .run [.go
    [] 0] 12 (bs 84 0xfebbfabfeabbfebabfaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebbfabfeabbfffaaabaeb) 12, .run [.go [] 0] 12 (bs 92 0xfebbfabfeabbfffaafebaeb) 12, .run
    [.go [] 0] 12 (bs 112 0xbfaabfebfeaabaaaebabaaaebaeb) 10, .run [.go [] 0] 12 (bs 116 0xbfaabfebfeaabaaaebababfaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xbfaabfebfeaabaaaebbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xbfaabfebfeaabaaaebbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xbfaabfebfeaabbfaaffabaaaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xbfaabfebfeaabbfaaffababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xbfaabfebfeaabbfaaffbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xbfaabfebfeaabbfaaffbfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xbfaabfebfeaabbfafebfabaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xbfaabfebfeaabbfafebfababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xbfaabfebfeaabbfafebfbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xbfaabfebfeaabbfafebfbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xbfaabfebfeaabbfafffbfabaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164
    0xbfaabfebfeaabbfafffbfababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168 0xbfaabfebfeaabbfafffbfbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172
    0xbfaabfebfeaabbfafffbfbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176 0xbffebfaabfeaabbffeffbfabaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xbffebfaabfeaabbffeffbfababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184 0xbffebfaabfeaabbffeffbfbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xbffebfaabfeaabbffeffbfbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xbffebfaabfeafebaafeffbfabaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196
    0xbffebfaabfeafebaafeffbfababfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 200 0xbffebfaabfeafebaafeffbfbfaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    204 0xbffebfaabfeafebaafeffbfbfaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 208 0xbffebfaabfeafebafefeffbfabaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 212 0xbffebfaabfeafebafefeffbfababfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 216 0xbffebfaabfeafebafefeffbfbfaaabaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 220 0xbffebfaabfeafebafefeffbfbfaafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 18 nh10] 12 (bs 74 0x2fffafeafeaaaabfeab) 12, .run [.go []
    0] 12 (bs 78 0x2fffafeafeaaaabfefeb) 12, .run [.go [] 0] 12 (bs 82 0x2fffafeafeaaabfafeaeb) 12, .run [.go [] 0] 12 (bs 86 0x2fffafeafeaaabfafffaeb) 12, .run [.go []
    0] 12 (bs 90 0x2fffafeafeafeabffeffaeb) 12, .run [.go [] 0] 12 (bs 94 0x2fffafeafeafebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98 0x2fffafeafeafebfafefeffaeb) 12, .run
    [.go [] 0, .ink 2 jh3] 12 (bs 72 0xbffebfbfaaabfafeab) 12, .run [.go [] 0] 12 (bs 76 0xbffebfbfaaabfafefeb) 12, .run [.go [] 0] 12 (bs 80 0xbffebfbfaaabffefeaeb) 12,
    .run [.go [] 0] 12 (bs 84 0xbffebfbfaaabffefffaeb) 12, .run [.go [] 0, .ink 2 jh2] 12 (bs 52 0xbffebfbffeaab) 12, .run [.go [] 0] 12 (bs 56 0xbffebfbffeafeb) 12, .far
    0 (bs 49 0xfbfffffe0f80) [4] (bs 80 0xbfaabfebaaabaaaaaaeb), .run [.go [] 0] 12 (bs 84 0xbfaabfebaaabaaaabfaeb) 12, .run [.go [] 0] 12 (bs 88
    0xbfaabfebaaabaafeaabaeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebaaabaafeafebaeb) 12, .run [.go [] 0] 12 (bs 96 0xbfaabfebaaabafeaaaaebaeb) 12, .run [.go [] 0] 12
    (bs 100 0xbfaabfebaaabafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbfaabfebaaabafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xbfaabfebaaabafefeafebaebaeb) 12,
    .run [.go [] 0, .lev 6 nh0] 12 (bs 62 0x2feaaffaeabffeab) 12, .run [.go [] 0] 12 (bs 66 0x2feaaffaeabffefeb) 12, .run [.go [] 0] 12 (bs 70 0x2feaaffaebfaafeaeb) 12,
    .run [.go [] 0] 12 (bs 74 0x2feaaffaebfaafffaeb) 12, .run [.go [] 0] 12 (bs 78 0x2fffaafffeabafeffaeb) 12, .run [.go [] 0] 12 (bs 82 0x2fffaafffeabfefeffaeb) 12, .far
    0 (bs 75 0x3ef80ffe3ffe00fff80) [5] (bs 114 0x3faeaaaaffaeaaaeaeabfefeffaeb), .run [.go [] 0, .ink 2 jh21] 12 (bs 72 0xfebaaaabfebaaabfeb) 12, .run [.go [] 0] 12 (bs
    76 0xfebaaaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 jh5] 12 (bs 58 0x3faeabfaafffeab) 12, .run [.go [] 0] 12 (bs 62 0x3faeabfaafffefeb) 12, .run [.go [] 0] 12 (bs 66
    0x3faeabfafeaafeaeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeabfafeaafffaeb) 12, .run [.go [] 0] 12 (bs 74 0x3faeabfafffafeffaeb) 12, .run [.go [] 0] 12 (bs 78
    0x3faeabfaffffefeffaeb) 12, .run [.go [] 0, .ink 2 jh3] 12 (bs 68 0xbffeabfebfefeffab) 10, .run [.go [] 0] 12 (bs 72 0xbffeabfebfefefffeb) 12, .far 0 (bs 65
    0xf8003ff80f8fff80) [2] (bs 80 0xfebbfebfabfafffaeaeb), .run [.go [] 0] 12 (bs 84 0xfebbfebfabfafffaffaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebbfffafebfbfeaaffaeb) 12,
    .run [.go [] 0] 12 (bs 92 0xfebbfffafebfbfffaaffaeb) 12, .run [.go [] 0, .ink 2 jh5] 12 (bs 68 0xfebbffffeabffebab) 12, .run [.go [] 0] 12 (bs 72
    0xfebbffffeabffebfeb) 12, .run [.go [] 0] 12 (bs 116 0xbfaabfffaaabfeabfebaaabaabfeb) 7, .run [.go [] 0] 12 (bs 120 0xbfaabfffaaabfeabfebaaabfeabfeb) 12, .run [.go []
    0] 12 (bs 124 0xbfaabfffaaabfeabfebafeabfeabfeb) 12, .run [.go [] 0, .ink 1 jh19] 12 (bs 90 0x2feaafffebfaaffaafffeab) 12, .run [.go [] 0] 12 (bs 94
    0x2feaafffebfaaffaafffefeb) 12, .run [.go [] 0] 12 (bs 98 0x2feaafffebfaaffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 102 0x2feaafffebfaaffafeaafffaeb) 12, .run [.go []
    0] 12 (bs 106 0x2feaafffebfaaffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 110 0x2feaafffebfaaffaffffefeffaeb) 12, .far 0 (bs 103 0x3ef80ffe0000f8fff83efe0f80) [4] (bs
    134 0x2feaaffaeaaaefeabfeaabfaeaefeffaeb), .run [.go [] 0, .ink 2 jh3] 12 (bs 108 0xbfaabfebaaabbfaaffaaafebfeb) 12, .run [.go [] 0] 12 (bs 112
    0xbfaabfebaaabbfaaffbfaafebfeb) 12, .run [.go [] 0, .ink 1 jh4] 12 (bs 84 0xbfaabfebaaabbfafebfab) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfebaaabbfafebffeb) 12, .run
    [.go [] 0] 12 (bs 92 0xbfaabfebfeaabbfafffbfeb) 12, .run [.go [] 0] 12 (bs 96 0xbfaabfebfeaabbffeabfbfeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaabfebfeaabbffebfbfbfeb)
    12, .run [.go [] 0, .ink 1 jh3] 12 (bs 80 0xbffebfabfaaaaaebaaab) 12, .run [.go [] 0] 12 (bs 84 0xbffebfabfaaaaaebaafeb) 12, .run [.go [] 0] 12 (bs 88
    0xbffebfabfaaabfaebaaaeb) 12, .run [.go [] 0] 12 (bs 92 0xbffebfabfaaabfaebabfaeb) 12, .run [.go [] 0] 12 (bs 96 0xbffebfabfaaabfaffaaabaeb) 12, .run [.go [] 0] 12
    (bs 100 0xbffebfabfaaabfaffaafebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbffebfabfafeabfaffaaaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xbffebfabfafeabfaffabfaebaeb) 12,
    .run [.go [] 0] 12 (bs 112 0xbffebfabfafeabffeaaaabaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xbffebfabfafeabffeaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xbffebfabfafeabffebfaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xbffebfabfafeabffebfabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xbffebfabfafeabffffaaaabaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xbffebfabfafeabffffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xbffebfabfafeabffffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xbffebfabfafeabffffbfabfaebaebaebaeb) 12, .run [.go [] 0, .lev 9 nh0] 12 (bs 76 0xbffffaaabfbffefebab) 12, .run [.go [] 0] 12 (bs 80 0xbffffaaabfbffefebfeb) 12,
    .run [.go [] 0] 12 (bs 84 0xbffffafeaabaafefebfeb) 12, .run [.go [] 0] 12 (bs 88 0xbffffafeaabafefefebfeb) 12, .run [.go [] 0, .ink 1 jh11] 12 (bs 58
    0x2ffffebfabffeab) 12, .run [.go [] 0] 12 (bs 62 0x2ffffebfabffefeb) 12, .run [.go [] 0] 12 (bs 66 0x2ffffebfbfaafeaeb) 12, .run [.go [] 0] 12 (bs 70
    0x2ffffebfbfaafffaeb) 12, .run [.go [] 0] 12 (bs 74 0x2ffffffbfabafeffaeb) 12, .run [.go [] 0] 12 (bs 78 0x2ffffffbfabfefeffaeb) 12, .far 0 (bs 71
    0x3ef80ffe3ffff80000) [4, 2] (bs 106 0x3faeffaaffaeffaaabfefeffaeb), .run [.go [] 0] 12 (bs 110 0x3faeffaaffaeffafeabfefeffaeb) 12, .run [.go [] 0, .ink 2 jh21] 12
    (bs 92 0xfebafeaabfebaaabfebaaab) 9, .run [.go [] 0] 12 (bs 96 0xfebafeaabfebaaabfebaafeb) 12, .run [.go [] 0] 12 (bs 100 0xfebafeaabfebafeabfebaaaeb) 12, .run [.go
    [] 0] 12 (bs 104 0xfebafeaabfebafeabfebabfaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebafeaabfebafeabfffaaabaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebafeaabfebafeabfffaafebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebafefeabfffbffeababaaaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebafefeabfffbffeabababfaebaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebafefeabfffbffeabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafefeabfffbffeabbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafefebffeafebaaababaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafefebffeafebaaabababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafefebffeafebaaabbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xfebafefebffeafebaaabbfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfebafefebffeafebfeaababaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebafefebffeafebfeaabababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xfebafefebffeafebfeaabbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebafefebffeafebfeaabbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164
    0xfebafefffaaaaafebfeaababaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168 0xfebafefffaaaaafebfeaabababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172
    0xfebafefffaaaaafebfeaabbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176 0xfebafefffaaaaafebfeaabbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xfebafefffaabfaafebfeaababaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184 0xfebafefffaabfaafebfeaabababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xfebafefffaabfaafebfeaabbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xfebafefffaabfaafebfeaabbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14
    nh11] 12 (bs 56 0xfebafeffffeaab) 12, .run [.go [] 0] 12 (bs 60 0xfebafeffffeafeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfffaaeaaaaaaaeb) 10, .run [.go [] 0] 12 (bs 84
    0xbfaabfffaaeaaaaabfaeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfffaaeaaafeaabaeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfffaaeaaafeafebaeb) 12, .run [.go [] 0] 12 (bs
    96 0xbfaabfffaaeaafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaabfffaaeaafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbfaabfffaaeaafefeaabaebaeb) 12, .run [.go
    [] 0] 12 (bs 108 0xbfaabfffaaeaafefeafebaebaeb) 12, .run [.go [] 0, .lev 6 nh0] 12 (bs 62 0x2feaafffeabfeaab) 12, .run [.go [] 0] 12 (bs 66 0x2feaafffeabfeafeb) 12,
    .run [.go [] 0] 12 (bs 70 0x2feaafffebfaaaaaeb) 12, .run [.go [] 0] 12 (bs 74 0x2feaafffebfaaabfaeb) 12, .run [.go [] 0] 12 (bs 78 0x2feaafffebfafeaabaeb) 12, .run
    [.go [] 0] 12 (bs 82 0x2feaafffebfafeafebaeb) 12, .run [.go [] 0] 12 (bs 86 0x2feaafffebffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 90 0x2feaafffebffeaabfaebaeb) 12,
    .run [.go [] 0] 12 (bs 94 0x2feaafffebffefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 98 0x2feaafffebffefeafebaebaeb) 12, .far 0 (bs 91 0x3efbefbeffffe003efe0f80) [4] (bs
    122 0x2feaaffaeaaaefffbfeaaaaebaebaeb), .run [.go [] 0] 12 (bs 126 0x2feaaffaeaaaefffbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x2feaaffaeaaaefffbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x2feaaffaeaaaefffbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x2feaaffaeabfaeabfbfeaaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x2feaaffaeabfaeabfbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x2feaaffaeabfaeabfbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x2feaaffaeabfaeabfbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x2feaaffaeabfaebfbfbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x2feaaffaeabfaebfbfbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x2feaaffaeabfaebfbfbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 166 0x2feaaffaeabfaebfbfbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 nh8] 12 (bs 66
    0x2fffaaffaeaabfeab) 12, .run [.go [] 0] 12 (bs 70 0x2fffaaffaeaabfefeb) 12, .run [.go [] 0] 12 (bs 74 0x2fffaaffaeabfafeaeb) 12, .run [.go [] 0] 12 (bs 78
    0x2fffaaffaeabfafffaeb) 12, .far 0 (bs 71 0x3ef800fbffef8fff80) [2] (bs 86 0x3faeffaaffaeabffeffaeb), .run [.go [] 0] 12 (bs 90 0x3faeffaaffaebfaafeffaeb) 12, .run
    [.go [] 0] 12 (bs 94 0x3faeffaaffaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 jh3] 12 (bs 92 0xfebaaaababbfeabfffafeab) 9, .run [.go [] 0] 12 (bs 96
    0xfebaaaababbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 100 0xfebaaaababbfeabffffefeaeb) 12, .run [.go [] 0] 12 (bs 104 0xfebaaaababbfeabffffefffaeb) 12, .run [.go []
    0] 12 (bs 108 0xfebaaaababbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 jh2] 12 (bs 76 0xfebaaaababbfffaaaab) 12, .run [.go [] 0] 12 (bs 80 0xfebaaaababbfffaaafeb)
    12, .run [.go [] 0] 12 (bs 84 0xfebaaaababbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaababbfffbfabfaeb) 12, .run [.go [] 0, .lev 3 nh0] 12 (bs 60
    0xfebafefeabfebab) 12, .run [.go [] 0] 12 (bs 64 0xfebafefeabfebfeb) 12, .run [.go [] 0] 12 (bs 68 0xfebfefeaebfaabfeb) 12, .run [.go [] 0] 12 (bs 72
    0xfebfefeaebffeabfeb) 12, .run [.go [] 0] 12 (bs 76 0xfebfeffffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbfabfaabfeaaaabfbfeabfeb) 10, .run [.go [] 0] 12 (bs 100
    0xbfabfaabfeaaabfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 jh1] 12 (bs 64 0xbfabfaabfeafeaab) 12, .run [.go [] 0] 12 (bs 68 0xbfabfaabfeafeafeb) 12, .run [.go [] 0] 12
    (bs 72 0xbfabfaabfefeaaaaeb) 12, .run [.go [] 0] 12 (bs 76 0xbfabfaabfefeaabfaeb) 12, .run [.go [] 0] 12 (bs 80 0xbfabfaabfefefeaabaeb) 12, .run [.go [] 0] 12 (bs 84
    0xbfabfaabfefefeafebaeb) 12, .run [.go [] 0, .lev 4 nh0] 12 (bs 50 0x2feafeafebfab) 12, .run [.go [] 0] 12 (bs 54 0x2feafeafebffeb) 12, .run [.go [] 0] 12 (bs 58
    0x2fefeaaafffbfeb) 12, .run [.go [] 0] 12 (bs 62 0x2fefeaafeabfbfeb) 12, .run [.go [] 0] 12 (bs 66 0x2fefeaafebfbfbfeb) 12, .run [.go [] 0, .ink 1 jh3] 12 (bs 46
    0x2fefffaafeab) 12, .run [.go [] 0] 12 (bs 50 0x2fefffaafefeb) 12, .run [.go [] 0] 12 (bs 54 0x2fefffafefeaeb) 12, .run [.go [] 0] 12 (bs 58 0x2fefffafefffaeb) 12,
    .far 0 (bs 51 0x3ef8fe0fffffe) [0] (bs 50 0x2aaafeaeffaeb), .run [.go [] 0] 12 (bs 54 0x2aafefeaeffaeb) 12, .run [.go [] 0, .ink 2 jh10] 12 (bs 20 0xfeaab) 12, .run
    [.go [] 0] 12 (bs 24 0xfeafeb) 12, .run [.go [] 0] 12 (bs 36 0xbfaaaaaeb) 11, .run [.go [] 0] 12 (bs 40 0xbfaaabfaeb) 12, .run [.go [] 0] 12 (bs 44 0xbfafeaabaeb) 12,
    .run [.go [] 0] 12 (bs 48 0xbfafeafebaeb) 12, .run [.go [] 0] 12 (bs 52 0xbffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 56 0xbffeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 60
    0xbffefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbffefeafebaebaeb) 12, .far 0 (bs 57 0xfbefbefbffff80) [2] (bs 72 0xfebbfeaaaaebaebaeb), .run [.go [] 0] 12 (bs 76
    0xfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebaaaababbfeaaaaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafeaababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafeaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 nh12] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12
    (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 jh3] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 jh4] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 nh0, .lev 1 nh0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def ld3 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 104 0xfebbfeabfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebbfeabfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebbfeabfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140 0xfebaaaababbfeabfeaaaaebaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 144
    0xfebaaaababbfeabfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148 0xfebaaaababbfeabfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152
    0xfebaaaababbfeabfefeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156 0xfebafeaababbfeabfeaaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160
    0xfebafeaababbfeabfeaabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164 0xfebafeaababbfeabfefeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168
    0xfebafeaababbfeabfefeafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 nh13] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go
    [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 jh3] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 jh4] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 nh0, .lev 1 nh0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def ld4 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 152 0xbfaafffaffaffaaffbfbfefeffbfbfefeffaeb) 12, .far 0 (bs 145 0xfbe03ff80ffe03ff80ffe3ffe03e03e03ffe) [1] (bs 152
    0xfffaaeafeaaffaaffbfbfefeffbfbfefeffaeb), .run [.go [] 0] 12 (bs 156 0xfffaaeafffaaffaaffbfbfefeffbfbfefeffaeb) 12, .run [.go [] 0] 12 (bs 160
    0xfffafeafeffaaffaaffbfbfefeffbfbfefeffaeb) 12, .run [.go [] 0] 12 (bs 164 0xfffafefefeffaaffaaffbfbfefeffbfbfefeffaeb) 12, .run [.go [] 0, .ink 2 jh28] 12 (bs 34
    0x3ffffbfab) 12, .run [.go [] 0] 12 (bs 38 0x3ffffbffeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaabbfeb) 11, .run [.go [] 0, .ink 1 jh2, .lev 1 nh0] 12 (bs 12 0xfeb)
    11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def ld5 : Kind :=
  .fast [.run [.go [] 0] 12 (bs 268 0xbfaabfebaaababbfbfeabfaffaaffaafeabababfaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 272
    0xbfaabfebaaababbfbfeabfaffaaffaafeabbfaaabaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 276
    0xbfaabfebaaababbfbfeabfaffaaffaafeabbfaafebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 20 nh16] 12 (bs 60 0xbfaabfebaaabfeb) 12] [.run [.go [] 0] 12 (bs 64
    0xbfaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 jh5] 12 (bs 46 0x2fffaafffeab) 12, .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12, .run [.go [] 0] 12 (bs 54
    0x2fffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 66
    0x2fffaffffefeffaeb) 12, .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90 0x2feaafffeabfaeaefeffaeb), .run [.go [] 0, .ink 2 jh3] 12 (bs 64 0xbfaabfffaafebfeb) 12, .far 0
    (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb), .run [.go [] 0, .ink 1 jh4] 12 (bs 60 0xbfaabfebaaabfeb) 12] (bs 60 0xbfaabfebaaabfeb) 1 6 2

def ld6 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 88 0xbfaaeaffaaffbfbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbfafeaaffaaffbfbfeabfeb) 12, .run [.go [] 0] 12 (bs 96
    0xbfafffaaffaaffbfbfeabfeb) 12, .far 0 (bs 89 0xf8fff80ffe3ffe3ffe003e) [1] (bs 96 0xbffeffaaffaaffbfbfeabfeb), .run [.go [] 0] 12 (bs 108
    0xfebaafeffaaffaaffbfbfeabfeb) 11, .run [.go [] 0] 12 (bs 112 0xfebafefeffaaffaaffbfbfeabfeb) 12, .run [.go [] 0, .ink 1 jh36] 12 (bs 42 0x2feaafffeab) 10, .run [.go
    [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58
    0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 jh3] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48
    0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 jh4] 12 (bs 36 0xbfaaaaaab)
    11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52
    0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb)
    12, .run [.go [] 0, .lev 5 nh0, .lev 1 nh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def ld7 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 58 0x3faffaaffbfbfeb) 12, .run [.go [] 0] 12 (bs 78 0x2feafeaaffaaffbfbfeb) 10, .run [.go [] 0] 12 (bs 82 0x2feafffaaffaaffbfbfeb) 12, .run
    [.go [] 0] 12 (bs 94 0x3faeaafeffaaffaaffbfbfeb) 11, .run [.go [] 0] 12 (bs 98 0x3faeafefeffaaffaaffbfbfeb) 12, .run [.go [] 0, .ink 1 jh15] 12 (bs 28 0xfffaaab) 12,
    .run [.go [] 0] 12 (bs 32 0xfffaafeb) 12, .run [.go [] 0] 12 (bs 60 0xfebaaaababaaaeb) 9, .run [.go [] 0] 12 (bs 64 0xfebaaaabababfaeb) 12, .run [.go [] 0] 12 (bs 68
    0xfebaaaabbfaaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xfebaaaabbfaafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebafeaababaaaebaeb) 12, .run [.go [] 0] 12 (bs 80
    0xfebafeaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebafeaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebafeaabbfaafebaebaeb) 12, .run [.go [] 0, .lev 6
    nh19] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54
    0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 jh3] 12 (bs 44
    0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run
    [.go [] 0, .ink 1 jh4] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48
    0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
    .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 nh0, .lev 1 nh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go []
    0] 12 (bs 36 0xbffeabfeb) 12]

def ld8 : Kind :=
  .fast [.run [.go [] 0, .ink 2 jh37] 12 (bs 44 0xaaffaefefeb) 12, .run [.go [] 0] 12 (bs 56 0xfebaaffaefeaeb) 11, .run [.go [] 0] 12 (bs 60 0xfebaaffaefffaeb) 12, .run
    [.go [] 0] 12 (bs 80 0xbffeabfffaaffaeffaeb) 10, .far 0 (bs 73 0xfbe3f803ffe00fff80) [5] (bs 112 0xfebaaaabfebaaabfffaaeaeffaeb), .run [.go [] 0] 12 (bs 116
    0xfebaafeabfffafeabbfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 136 0xbfaabfebabffeabbfafeabbfaaeaeffaeb) 10, .run [.go [] 0] 12 (bs 140
    0xbfabfaaaaaabaaabbfafeabbfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 144 0xbfabfaaaaaabfeaabbfafeabbfaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 148
    0xbfabfaaaafeabfeaabbfafeabbfaaeaeffaeb) 12, .run [.go [] 0, .ink 2 jh38] 12 (bs 46 0x2feafeafeaab) 12, .run [.go [] 0] 12 (bs 50 0x2feafeafeafeb) 12, .run [.go [] 0]
    12 (bs 54 0x2feafefeaaaaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafefeaabfaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feafefefeaabaeb) 12, .run [.go [] 0] 12 (bs 66
    0x2feafefefeafebaeb) 12, .run [.go [] 0, .lev 4 nh0] 12 (bs 32 0xbfbfbfab) 12, .run [.go [] 0] 12 (bs 36 0xbfbfbffeb) 12, .far 0 (bs 29 0xf800ffe) [0, 0] (bs 16
    0xbfeb)] [.far 0 (bs 9 0xf8) [1] (bs 16 0xbfeb)] (bs 16 0xbfeb) 1 0 1

def ld9 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [] 0

/-! The strings.  even, odd: the numbers of words of the blocks, the first run first.  F, p, S, R: the string in front of the first run, and the packet that erases it. -/

/-- Gap 233: even, odd. -/
def last0 : MoreC :=
  ⟨bs 153 0xbfaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 183 0x7fafeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 193
    0xfbe3fbffe03ff8fff8000fefff83e0fbfff80fff83e0f800, false, ct1,
  ⟨[1, 1, 1, 1, 1], 0, bs 642
    0x2abfaffaefeffaebaaaeaeffaaffaefeaeffaebbfbfeabfeabfefeffaebbfbfeabfefeaeaeffaafebfefeffaebbfbfaffbfbfebaeaabbfebaefebfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb,
    (List.flatten [gs 4, [.ink 2 jh6], gs 5, [.go [1] 0, .ink 1 jh7], gs 3, [.ink 1 jh5], gs 10, [.lev 6 nh0], gs 7, [.go [1] 0], gs 16, [.lev 13 nh2], gs 4, [.ink 1
    jh8], gs 5, [.go [1, 1] 0], gs 5, [.ink 1 jh9], gs 4, [.lev 3 nh0, .go [] 0, .go [1, 1] 0, .ink 1 jh10, .go [] 0, .ink 1 jh4, .go [1] 0, .go [] 0, .go [1] 0, .ink 1
    jh5, .go [] 0, .go [1, 1] 0], gs 16, [.lev 10 nh3], gs 4, [.lev 3 nh0, .go [] 0, .go [1] 0, .go [] 0, .go [1, 1] 0, .ink 1 jh5], gs 22, [.lev 12 nh4], gs 4, [.ink 1
    jh11], gs 5, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 jh12], gs 4, [.ink 1 jh5], gs 6, [.ink 2 jh3, .go [] 0, .go [] 0, .ink 1 jh4], gs 3, [.ink 1 jh5], gs 5, [.ink
    1 jh3, .go [] 0, .go [1, 1, 1] 0], gs 8, [.lev 6 nh0], gs 8, [.ink 2 jh12], gs 8, [.lev 5 nh0], gs 3, [.go [0, 3] 2, .lev 3 nh0, .go [] 0, .go [] 0, .go [1] 2]]),
    [1], bs 68 0xffffebfaafebbfaff, bs 62 0x1f01f7f01fff07c0, 4, bs 94 0x2feaaffaeaaaebfbfefebfeb⟩⟩

/-- Gap 233: odd, odd. -/
def last1 : TwiceC :=
  ⟨bs 153 0xbfaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 183 0x7fafeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 193
    0xfbe3fbffe03ff8fff8000fefff83e0fbfff80fff83e0f800, true, ct1,
  ⟨[1, 1, 1, 1, 1], 0, bs 640
    0xaafebfebbfbfebaeaababbfeabfebbfabbfebaefeffaaffaaffbfbfebaefeffaaffbfababbfeabfaffbfbfebaefefebfefeffaebaaaeffaebaabfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb,
    ⟨(List.flatten [gs 4, [.ink 2 jh6], gs 5, [.go [1, 1] 0, .ink 1 jh7], gs 3, [.ink 1 jh5], gs 10, [.lev 6 nh0], gs 5, [.go [1] 0, .lev 4 nh6], gs 10, [.ink 1 jh17], gs
    5, [.go [1, 1] 0], gs 38, [.lev 23 nh7, .go [] 0, .go [] 0, .go [1, 1, 1] 0], gs 4, [.ink 1 jh18], gs 8, [.lev 5 nh6], gs 6, [.ink 2 jh19], gs 4, [.lev 3 nh4], gs 7,
    [.go [1, 1] 0], gs 8, [.lev 9 nh8], gs 3, [.go [1] 0, .ink 1 jh5], gs 15, [.go [1, 1] 0, .lev 9 nh9, .go [] 0, .go [] 0, .ink 1 jh5], gs 9, [.go [1, 1] 0], gs 8,
    [.lev 10 nh9], gs 7, [.ink 2 jh3], gs 4, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 jh3], gs 8, [.ink 2 jh12], gs 9, [.ink 1 jh20], gs 10, [.lev 6 nh0, .go [] 0,
    .go [] 0, .lev 2 nh0], gs 6, [.go [1] 2, .lev 6 nh6], gs 5]), [1], bs 60 0xfffaffffeabfaeb, bs 54 0x1f7df7ffc0001f, 1, bs 51 0x3efbefff83f80, [5], bs 90
    0x3faeaaaaeaeffabaaaebaeb⟩⟩⟩

/-- Gap 623: even, even, even, even. -/
def last2 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, ct5,
  ⟨[1, 1, 1, 1, 1], 0, bs 284 0xbfbfefeffaebbfbfebaeabfefeffaebbfabbfebaefeabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 9, [.go [1] 0, .ink 2 jh22], gs 3,
    [.ink 1 jh4], gs 3, [.go [1] 0], gs 26, [.lev 16 nh2], gs 4, [.lev 3 nh6], gs 4, [.go [1, 1, 1, 2] 2], gs 9, [.ink 1 jh23], gs 9]), [1], bs 112
    0xfebfefffbfabbfebfbfabfaebaeb, bs 106 0x1f7df7df7ffff07c7f07ff1fc1f, 1, bs 114 0x2feabbfefffaeaaaeaaaaebaebaeb⟩⟩

/-- Gap 623: odd, even, even, even. -/
def last3 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, true, ct5,
  ⟨[1, 1, 1, 1, 1], 0, bs 282 0x2feffbfbfebaefeffaebaaffbfbfebaefeaeffaebaaabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 10, [.ink 2 jh22, .go [] 0, .go []
    0, .go [1] 0, .ink 1 jh4], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 11 nh14], gs 3, [.go [1] 0], gs 3, [.ink 1 jh12], gs 8, [.lev 5 nh0], gs 5, [.go [1] 0], gs 11,
    [.go [1, 2] 2, .lev 10 nh10], gs 8, [.lev 5 nh0], gs 18, [.lev 10 nh10, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1 jh26, .go [] 0, .go [] 0, .go [] 2], gs 6, [.go
    [] 1, .ink 1 jh27], gs 4, [.ink 2 jh2, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7]), [1], bs 90 0x3ffffaaffbfabfaebaebaeb, bs 84 0x7df7df7df7dffffc7ffc0, 2, bs 100
    0xfebbfeabfeaaaaebaebaebaeb⟩⟩

/-- Gap 623: even, odd, even, even. -/
def last4 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, ct6,
  ⟨[1, 1, 1, 1, 1], 0, bs 322 0x2abfaffaefeffaaaeffaebbfbfebaeabfefeffaebbfabbfebaefeabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 9, [.go [1] 0, .ink 2
    jh22], gs 3, [.ink 1 jh4], gs 3, [.go [1] 0], gs 26, [.lev 16 nh2], gs 4, [.lev 3 nh6], gs 4, [.go [1, 1, 1] 0], gs 3, [.go [1, 1] 0], gs 5, [.ink 1 jh23], gs 10,
    [.lev 6 nh0], gs 5, [.go [0] 2], gs 5, [.go [] 1, .go [] 0, .go [] 0]]), [1], bs 146 0x3ffeaabbfebbffebfefeffbfbfefeffbfbfeb, bs 140
    0x7df01ffc07ff01ffc07ff01f01fc01fdfff, 1, bs 148 0xbfaafffaffaeaaffbfbfefeffbfbfefeffaeb⟩⟩

/-- Gap 623: odd, odd, even, even. -/
def last5 : TwiceC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, true, ct6,
  ⟨[1, 1, 1, 1, 1], 0, bs 320 0xaafebfebbfbfeaabbfebaefeffaebaaffbfbfebaefeaeffaebaaabaafeabaafeabbfaaefeaeffaeb, ⟨(List.flatten [[.ink 2 jh10], gs 10, [.ink 2 jh22, .go []
    0, .go [] 0, .go [1] 0, .ink 1 jh4], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 11 nh14], gs 3, [.go [1] 0], gs 3, [.ink 1 jh12], gs 8, [.lev 5 nh0], gs 5, [.go [1]
    0], gs 11, [.go [1] 0, .lev 10 nh10], gs 8, [.lev 5 nh0], gs 18, [.lev 10 nh10, .go [] 0, .go [1, 1] 0], gs 4, [.ink 1 jh21], gs 9, [.go [1] 2, .lev 6 nh6], gs 5]),
    [1], bs 60 0xfffaffffeabfaeb, bs 54 0x1f7df7ffc0001f, 1, bs 51 0x3efbefff83f80, [5], bs 90 0x3faeaaaaeaeffabaaaebaeb⟩⟩⟩

/-- Gap 623: even, even, odd, even. -/
def last6 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, ct8,
  ⟨[1, 1, 1, 1, 1], 0, bs 284 0xbfbfefeffaebbfbfebaeabfefeffaebbfabbfebaefeabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 9, [.go [1] 0, .ink 2 jh22], gs 3,
    [.ink 1 jh4], gs 3, [.go [1] 0], gs 26, [.lev 16 nh2], gs 4, [.lev 3 nh6], gs 4, [.go [1, 1, 1, 2] 2], gs 9, [.ink 1 jh23], gs 9]), [1], bs 112
    0xfebfefffbfabbfebfbfabfaebaeb, bs 106 0x1f7df7df7ffff07c7f07ff1fc1f, 1, bs 114 0x2feabbfefffaeaaaeaaaaebaebaeb⟩⟩

/-- Gap 623: odd, even, odd, even. -/
def last7 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, true, ct8,
  ⟨[1, 1, 1, 1, 1], 0, bs 282 0x2feffbfbfebaefeffaebaaffbfbfebaefeaeffaebaaabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 10, [.ink 2 jh22, .go [] 0, .go []
    0, .go [1] 0, .ink 1 jh4], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 11 nh14], gs 3, [.go [1] 0], gs 3, [.ink 1 jh12], gs 8, [.lev 5 nh0], gs 5, [.go [1] 0], gs 11,
    [.go [1, 2] 2, .lev 10 nh10], gs 8, [.lev 5 nh0], gs 18, [.lev 10 nh10, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1 jh26, .go [] 0, .go [] 0, .go [] 2], gs 6, [.go
    [] 1, .ink 1 jh27], gs 4, [.ink 2 jh2, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7]), [1], bs 90 0x3ffffaaffbfabfaebaebaeb, bs 84 0x7df7df7df7dffffc7ffc0, 2, bs 100
    0xfebbfeabfeaaaaebaebaebaeb⟩⟩

/-- Gap 623: even, odd, odd, even. -/
def last8 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, ct9,
  ⟨[1, 1, 1, 1, 1], 0, bs 322 0x2abfaffaefeffaaaeffaebbfbfebaeabfefeffaebbfabbfebaefeabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 9, [.go [1] 0, .ink 2
    jh22], gs 3, [.ink 1 jh4], gs 3, [.go [1] 0], gs 26, [.lev 16 nh2], gs 4, [.lev 3 nh6], gs 4, [.go [1, 1, 1] 0], gs 3, [.go [1, 1] 0], gs 5, [.ink 1 jh23], gs 10,
    [.lev 6 nh0], gs 5, [.go [0] 2], gs 5, [.go [] 1, .go [] 0, .go [] 0]]), [1], bs 146 0x3ffeaabbfebbffebfefeffbfbfefeffbfbfeb, bs 140
    0x7df01ffc07ff01ffc07ff01f01fc01fdfff, 1, bs 148 0xbfaafffaffaeaaffbfbfefeffbfbfefeffaeb⟩⟩

/-- Gap 623: odd, odd, odd, even. -/
def last9 : TwiceC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, true, ct9,
  ⟨[1, 1, 1, 1, 1], 0, bs 320 0xaafebfebbfbfeaabbfebaefeffaebaaffbfbfebaefeaeffaebaaabaafeabaafeabbfaaefeaeffaeb, ⟨(List.flatten [[.ink 2 jh10], gs 10, [.ink 2 jh22, .go []
    0, .go [] 0, .go [1] 0, .ink 1 jh4], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 11 nh14], gs 3, [.go [1] 0], gs 3, [.ink 1 jh12], gs 8, [.lev 5 nh0], gs 5, [.go [1]
    0], gs 11, [.go [1] 0, .lev 10 nh10], gs 8, [.lev 5 nh0], gs 18, [.lev 10 nh10, .go [] 0, .go [1, 1] 0], gs 4, [.ink 1 jh21], gs 9, [.go [1] 2, .lev 6 nh6], gs 5]),
    [1], bs 60 0xfffaffffeabfaeb, bs 54 0x1f7df7ffc0001f, 1, bs 51 0x3efbefff83f80, [5], bs 90 0x3faeaaaaeaeffabaaaebaeb⟩⟩⟩

/-- Gap 623: even, even, even, odd. -/
def last10 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, ct12,
  ⟨[1, 1, 1, 1, 1], 0, bs 284 0xbfbfefeffaebbfbfebaeabfefeffaebbfabbfebaefeabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 9, [.go [1] 0, .ink 2 jh22], gs 3,
    [.ink 1 jh4], gs 3, [.go [1] 0], gs 26, [.lev 16 nh2], gs 4, [.lev 3 nh6], gs 4, [.go [1, 1, 1, 2] 2], gs 9, [.ink 1 jh23], gs 9]), [1], bs 112
    0xfebfefffbfabbfebfbfabfaebaeb, bs 106 0x1f7df7df7ffff07c7f07ff1fc1f, 1, bs 114 0x2feabbfefffaeaaaeaaaaebaebaeb⟩⟩

/-- Gap 623: odd, even, even, odd. -/
def last11 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, true, ct12,
  ⟨[1, 1, 1, 1, 1], 0, bs 282 0x2feffbfbfebaefeffaebaaffbfbfebaefeaeffaebaaabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 10, [.ink 2 jh22, .go [] 0, .go []
    0, .go [1] 0, .ink 1 jh4], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 11 nh14], gs 3, [.go [1] 0], gs 3, [.ink 1 jh12], gs 8, [.lev 5 nh0], gs 5, [.go [1] 0], gs 11,
    [.go [1, 2] 2, .lev 10 nh10], gs 8, [.lev 5 nh0], gs 18, [.lev 10 nh10, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1 jh26, .go [] 0, .go [] 0, .go [] 2], gs 6, [.go
    [] 1, .ink 1 jh27], gs 4, [.ink 2 jh2, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7]), [1], bs 90 0x3ffffaaffbfabfaebaebaeb, bs 84 0x7df7df7df7dffffc7ffc0, 2, bs 100
    0xfebbfeabfeaaaaebaebaebaeb⟩⟩

/-- Gap 623: even, odd, even, odd. -/
def last12 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, ct13,
  ⟨[1, 1, 1, 1, 1], 0, bs 322 0x2abfaffaefeffaaaeffaebbfbfebaeabfefeffaebbfabbfebaefeabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 9, [.go [1] 0, .ink 2
    jh22], gs 3, [.ink 1 jh4], gs 3, [.go [1] 0], gs 26, [.lev 16 nh2], gs 4, [.lev 3 nh6], gs 4, [.go [1, 1, 1] 0], gs 3, [.go [1, 1] 0], gs 5, [.ink 1 jh23], gs 10,
    [.lev 6 nh0], gs 5, [.go [0] 2], gs 5, [.go [] 1, .go [] 0, .go [] 0]]), [1], bs 146 0x3ffeaabbfebbffebfefeffbfbfefeffbfbfeb, bs 140
    0x7df01ffc07ff01ffc07ff01f01fc01fdfff, 1, bs 148 0xbfaafffaffaeaaffbfbfefeffbfbfefeffaeb⟩⟩

/-- Gap 623: odd, odd, even, odd. -/
def last13 : TwiceC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, true, ct13,
  ⟨[1, 1, 1, 1, 1], 0, bs 320 0xaafebfebbfbfeaabbfebaefeffaebaaffbfbfebaefeaeffaebaaabaafeabaafeabbfaaefeaeffaeb, ⟨(List.flatten [[.ink 2 jh10], gs 10, [.ink 2 jh22, .go []
    0, .go [] 0, .go [1] 0, .ink 1 jh4], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 11 nh14], gs 3, [.go [1] 0], gs 3, [.ink 1 jh12], gs 8, [.lev 5 nh0], gs 5, [.go [1]
    0], gs 11, [.go [1] 0, .lev 10 nh10], gs 8, [.lev 5 nh0], gs 18, [.lev 10 nh10, .go [] 0, .go [1, 1] 0], gs 4, [.ink 1 jh21], gs 9, [.go [1] 2, .lev 6 nh6], gs 5]),
    [1], bs 60 0xfffaffffeabfaeb, bs 54 0x1f7df7ffc0001f, 1, bs 51 0x3efbefff83f80, [5], bs 90 0x3faeaaaaeaeffabaaaebaeb⟩⟩⟩

/-- Gap 623: even, even, odd, odd. -/
def last14 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, ct15,
  ⟨[1, 1, 1, 1, 1], 0, bs 284 0xbfbfefeffaebbfbfebaeabfefeffaebbfabbfebaefeabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 9, [.go [1] 0, .ink 2 jh22], gs 3,
    [.ink 1 jh4], gs 3, [.go [1] 0], gs 26, [.lev 16 nh2], gs 4, [.lev 3 nh6], gs 4, [.go [1, 1, 1, 2] 2], gs 9, [.ink 1 jh23], gs 9]), [1], bs 112
    0xfebfefffbfabbfebfbfabfaebaeb, bs 106 0x1f7df7df7ffff07c7f07ff1fc1f, 1, bs 114 0x2feabbfefffaeaaaeaaaaebaebaeb⟩⟩

/-- Gap 623: odd, even, odd, odd. -/
def last15 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, true, ct15,
  ⟨[1, 1, 1, 1, 1], 0, bs 282 0x2feffbfbfebaefeffaebaaffbfbfebaefeaeffaebaaabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 10, [.ink 2 jh22, .go [] 0, .go []
    0, .go [1] 0, .ink 1 jh4], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 11 nh14], gs 3, [.go [1] 0], gs 3, [.ink 1 jh12], gs 8, [.lev 5 nh0], gs 5, [.go [1] 0], gs 11,
    [.go [1, 2] 2, .lev 10 nh10], gs 8, [.lev 5 nh0], gs 18, [.lev 10 nh10, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 1 jh26, .go [] 0, .go [] 0, .go [] 2], gs 6, [.go
    [] 1, .ink 1 jh27], gs 4, [.ink 2 jh2, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7]), [1], bs 90 0x3ffffaaffbfabfaebaebaeb, bs 84 0x7df7df7df7dffffc7ffc0, 2, bs 100
    0xfebbfeabfeaaaaebaebaebaeb⟩⟩

/-- Gap 623: even, odd, odd, odd. -/
def last16 : MoreC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, false, ct16,
  ⟨[1, 1, 1, 1, 1], 0, bs 322 0x2abfaffaefeffaaaeffaebbfbfebaeabfefeffaebbfabbfebaefeabaafeabaafeabbfaaefeaeffaeb, (List.flatten [[.ink 2 jh10], gs 9, [.go [1] 0, .ink 2
    jh22], gs 3, [.ink 1 jh4], gs 3, [.go [1] 0], gs 26, [.lev 16 nh2], gs 4, [.lev 3 nh6], gs 4, [.go [1, 1, 1] 0], gs 3, [.go [1, 1] 0], gs 5, [.ink 1 jh23], gs 10,
    [.lev 6 nh0], gs 5, [.go [0] 2], gs 5, [.go [] 1, .go [] 0, .go [] 0]]), [1], bs 146 0x3ffeaabbfebbffebfefeffbfbfefeffbfbfeb, bs 140
    0x7df01ffc07ff01ffc07ff01f01fc01fdfff, 1, bs 148 0xbfaafffaffaeaaffbfbfefeffbfbfefeffaeb⟩⟩

/-- Gap 623: odd, odd, odd, odd. -/
def last17 : TwiceC :=
  ⟨bs 251 0x2feaabfaaaafffafffafeabfafeaabfaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 7, [.ink 1 jh7], gs 4, [.ink 2 jh10, .go [] 0, .go [] 0,
    .ink 1 jh5], gs 4, [.ink 1 jh3], gs 5, [.ink 1 jh19], gs 3]), bs 115 0x7fafeabfafeabfaaefebfabfbffeb, bs 125 0xfbe3f83ff83efe0fbffe0fbffe0f800, true, ct16,
  ⟨[1, 1, 1, 1, 1], 0, bs 320 0xaafebfebbfbfeaabbfebaefeffaebaaffbfbfebaefeaeffaebaaabaafeabaafeabbfaaefeaeffaeb, ⟨(List.flatten [[.ink 2 jh10], gs 10, [.ink 2 jh22, .go []
    0, .go [] 0, .go [1] 0, .ink 1 jh4], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 11 nh14], gs 3, [.go [1] 0], gs 3, [.ink 1 jh12], gs 8, [.lev 5 nh0], gs 5, [.go [1]
    0], gs 11, [.go [1] 0, .lev 10 nh10], gs 8, [.lev 5 nh0], gs 18, [.lev 10 nh10, .go [] 0, .go [1, 1] 0], gs 4, [.ink 1 jh21], gs 9, [.go [1] 2, .lev 6 nh6], gs 5]),
    [1], bs 60 0xfffaffffeabfaeb, bs 54 0x1f7df7ffc0001f, 1, bs 51 0x3efbefff83f80, [5], bs 90 0x3faeaaaaeaeffabaaaebaeb⟩⟩⟩

/-- Gap 818: even, even. -/
def last18 : MoreC :=
  ⟨bs 197 0xabffebffebfaaafeabffebfaafffafeaabfbfbffeffaafeab, (List.flatten [gs 6, [.ink 2 jh10], gs 28, [.lev 15 nh15], gs 5]), bs 179
    0x7faafffafffafefeafffbffefffaaabaeaebfffbfbfeb, bs 189 0xfbe03ffbf80fe000fff800ffff80ffffe0f800f80fff800, false, ct18,
  ⟨[1, 1, 1, 1, 1], 0, bs 498 0x2abfaffaefeffaebaaaeaeffaaffaeabfaffaaffbfbfaffbfbfebaefefebfefeffaebbfabbfebafffebfaaabaabfaaabbfbfeafebaafebfebbfeaefeffaeb, (List.flatten
    [[.ink 2 jh3], gs 11, [.ink 2 jh31], gs 5, [.ink 2 jh32, .go [] 0, .go [] 0, .ink 1 jh5], gs 3, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 jh5], gs 5, [.ink 1
    jh19], gs 4, [.ink 2 jh2], gs 4, [.go [1] 0, .ink 2 jh3], gs 4, [.ink 1 jh4], gs 10, [.ink 2 jh33], gs 17, [.go [1, 1] 0, .lev 10 nh17], gs 4, [.go [1, 1] 0, .go []
    0, .go [] 0, .go [1, 1, 1] 0, .ink 2 jh34], gs 7, [.ink 1 jh1], gs 5, [.go [0, 3, 3] 3, .ink 2 jh3], gs 6, [.ink 1 jh1], gs 8, [.lev 5 nh0], gs 9, [.go [1] 2], gs 15,
    [.go [1] 2], gs 7]), [1], bs 238 0x3ffeaafffefeffaafebfeabfeabfaaefeabfaebaebaebaebaebaebaebaeb, bs 232 0x7df7df7df7df7df7df7df7df7dfff7f07dfff1fff01f7ffc07ff7f07c0,
    4, bs 264 0xbfaabfebaaababbfbfeabfaffaaffaafeababaaaebaebaebaebaebaebaebaebaeb⟩⟩

/-- Gap 818: odd, even. -/
def last19 : CalmC :=
  ⟨bs 197 0xabffebffebfaaafeabffebfaafffafeaabfbfbffeffaafeab, (List.flatten [gs 6, [.ink 2 jh10], gs 28, [.lev 15 nh15], gs 5]), bs 179
    0x7faafffafffafefeafffbffefffaaabaeaebfffbfbfeb, bs 189 0xfbe03ffbf80fe000fff800ffff80ffffe0f800f80fff800, true, ct18,
  [1, 1, 1, 1, 1], 0, bs 496 0xaafebfebbfbfebaeaababbfeabfebaafebfeabfefefebfefeffaebbfbfaffbfbfebaefffaffaaffaabfaaabaabfaaabbfbfeafebaafebfebbfeaefeffaeb, (List.flatten
    [[.ink 2 jh3], gs 11, [.ink 2 jh31], gs 5, [.ink 2 jh32, .go [] 0, .go [] 0, .ink 1 jh5], gs 6, [.ink 2 jh5], gs 5, [.ink 1 jh19], gs 6, [.ink 2 jh10], gs 9, [.go [1]
    0, .lev 6 nh0], gs 4, [.ink 2 jh2], gs 4, [.lev 3 nh0], gs 5, [.ink 1 jh3], gs 5, [.ink 2 jh10, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 jh3], gs 5, [.ink 2
    jh5, .go [] 0, .go [1, 1] 0], gs 7, [.ink 2 jh12], gs 26, [.lev 14 nh18, .go [] 0, .go [1] 0], gs 3, [.ink 1 jh21], gs 17, [.go [1, 1] 0, .lev 10 nh9], gs 26, [.lev
    14 nh2], gs 6, [.lev 4 nh0, .go [] 0, .go [1, 1] 0, .ink 1 jh2, .ink 2 jh3, .ink 1 jh4]])⟩

/-- Gap 965: even. -/
def last20 : TwiceC :=
  ⟨bs 49 0xbfabfabffeab, (List.flatten [gs 8, [.ink 2 jh21, .go [] 0]]), bs 41 0x1fffbffffbf, bs 51 0x3e0fffffe0000, false, ct19,
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 184 0xaaffbfbfebaeabfeabfebbfbfefeaeffaebbfeaaafeaeb, ⟨(List.flatten [gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 jh12, .go [] 0, .go [1, 1]
    0], gs 3, [.ink 1 jh3], gs 5, [.ink 2 jh10], gs 7, [.go [1] 0, .ink 1 jh12], gs 28, [.lev 15 nh2], gs 5, [.go [1, 0] 2, .ink 2 jh3], gs 3]), [1], bs 86
    0x3ffebfbfbfebfefeffaaff, bs 80 0x7c7ffc07ff01f01ffc1f, 1, bs 77 0xf8fff80ffe3fffbf83e, [1], bs 84 0xbfaaeaeaaffbfbfeabfeb⟩⟩⟩

/-- Gap 965: odd. -/
def last21 : TwiceC :=
  ⟨bs 49 0xbfabfabffeab, (List.flatten [gs 8, [.ink 2 jh21, .go [] 0]]), bs 41 0x1fffbffffbf, bs 51 0x3e0fffffe0000, true, ct19,
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 182 0x2abfefeffaebaaffaaffaefeffbfabbfebaeaeaaafeaeb, ⟨(List.flatten [gs 7, [.ink 2 jh12, .go [] 0, .go [1] 0], gs 7, [.go [1, 1] 0], gs 16,
    [.lev 14 nh20, .lev 1 nh0, .go [1] 0], gs 3, [.go [1] 0], gs 15, [.go [0] 2, .lev 12 nh14, .go [] 0, .go [1] 2], gs 3]), [1], bs 64 0xfffbfbffebfefeff, bs 58
    0x1f01ffc07c007ff, 0, bs 47 0x3e03ff80f8fe, [1], bs 54 0x3faeaaffbfbfeb⟩⟩⟩

/-- Gap 967: even. -/
def last22 : TwiceC :=
  ⟨bs 279 0x2feaabfaaafeabfaafefebffeafeabfaaabfafebfaaafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 6, [.ink 1 jh7], gs 5, [.ink 1 jh19], gs 10,
    [.ink 2 jh12, .go [] 0, .go [] 0, .lev 2 nh0], gs 5, [.ink 1 jh3], gs 6, [.lev 4 nh0], gs 4, [.ink 1 jh21], gs 4, [.ink 1 jh5, .go [] 0, .go [] 0, .ink 1 jh5], gs
    13]), bs 135 0x7fafefeafffaafebaeffbfabfaebaebaeb, bs 145 0xfbefbefbefbffff8fe03efff80ffffe0f800, false, ct20,
  ⟨[1, 1, 1, 1, 1], 0, bs 440 0xaafebfafeabbfefefebfeabfebaefeffaebaaffaefeffaebbfabbfebaefeffaebbfabbfebaefeabaabfbfeabfaffbfeaaaaebaebaebaeb, ⟨(List.flatten [gs 12, [.lev
    14 nh8, .go [] 0, .ink 1 jh4], gs 3, [.ink 1 jh5, .go [] 0, .go [1] 0, .go [] 0, .go [1, 1] 0, .ink 1 jh3], gs 3, [.ink 1 jh11], gs 4, [.lev 3 nh0], gs 5, [.ink 1
    jh3], gs 5, [.ink 2 jh10], gs 3, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 jh21], gs 5, [.go [1, 1] 0, .ink 2 jh3], gs 13, [.ink 1 jh39], gs 10, [.lev 6 nh0], gs
    10, [.lev 6 nh0], gs 4, [.go [1] 0], gs 7, [.ink 2 jh27], gs 23, [.go [1] 0, .lev 13 nh8], gs 4, [.ink 1 jh5], gs 4, [.ink 1 jh11, .go [] 0, .go [0] 2], gs 6, [.go
    [1] 3], gs 7]), [1], bs 160 0xfffafefeffffebfaaffbfababababbfaffbfbfeb, bs 154 0x1f7c07ff01f7f7f7f7f07ff1fff07c0001ffc1f, 1, bs 151
    0x3ef80ffe03efefefefe0ffe3ffe0f803fbf83e, [1, 0], bs 146 0x2abfebbfaaeabfefeaeaeaeaefebfefeffaeb⟩⟩⟩

/-- Gap 967: odd. -/
def last23 : MoreC :=
  ⟨bs 279 0x2feaabfaaafeabfaafefebffeafeabfaaabfafebfaaafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jh6], gs 6, [.ink 1 jh7], gs 5, [.ink 1 jh19], gs 10,
    [.ink 2 jh12, .go [] 0, .go [] 0, .lev 2 nh0], gs 5, [.ink 1 jh3], gs 6, [.lev 4 nh0], gs 4, [.ink 1 jh21], gs 4, [.ink 1 jh5, .go [] 0, .go [] 0, .ink 1 jh5], gs
    13]), bs 135 0x7fafefeafffaafebaeffbfabfaebaebaeb, bs 145 0xfbefbefbefbffff8fe03efff80ffffe0f800, true, ct20,
  ⟨[1, 1, 1, 1, 1], 0, bs 438 0x2abfafebfaaeffbfbfaffaaffaebbfbfebaeabfebbfbfebaefeaeffaebbfbfebaefeaeffaebaaabaabfbfeabfaffbfeaaaaebaebaebaeb, (List.flatten [gs 12, [.lev
    14 nh8, .go [] 0, .ink 1 jh4], gs 3, [.ink 1 jh5], gs 4, [.go [1] 0, .ink 1 jh21], gs 9, [.go [1, 1] 0], gs 20, [.lev 16 nh21, .go [] 0, .go [1, 1, 1] 0, .go [] 0,
    .go [] 0, .ink 1 jh41], gs 8, [.ink 1 jh42], gs 4, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 jh3], gs 6, [.ink 2 jh3, .go [] 0, .ink 1 jh4], gs 10, [.lev 6 nh22],
    gs 5, [.go [1] 0, .ink 1 jh43, .go [] 0, .go [0] 2], gs 4, [.ink 1 jh19], gs 3, [.go [1] 2, .ink 2 jh10, .go [] 0]]), [1], bs 26 0x3ffeabf, bs 20 0x7dfff, 0, bs 20
    0xaaaeb⟩⟩

def lastMore : List (MoreC × Kind) := [(last0, ld0), (last2, ld2), (last3, ld3), (last4, ld4), (last6, ld2), (last7, ld3), (last8, ld4), (last10, ld2), (last11, ld3),
    (last12, ld4), (last14, ld2), (last15, ld3), (last16, ld4), (last18, ld5), (last23, ld9)]

def lastTwice : List (TwiceC × Kind) := [(last1, ld1), (last5, ld1), (last9, ld1), (last13, ld1), (last17, ld1), (last20, ld6), (last21, ld7), (last22, ld8)]

def lastCalm : List (CalmC) := [last19]

end H60438
