import GrownMore

/-!
# More strings of the old row whose erased run becomes a new stock, the data: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/

def mh0 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
def mh1 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩
def mh2 : Mark := ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩
def mh3 : Mark := ⟨bs 74 0x2feffaaffbfabababaa, bs 78 0x2feffaaffbfababababf, bs 76 0xbfbfeabfefeaeaefeaa, bs 80 0xbfbfeabfefeaeaefeabf⟩
def mh4 : Mark := ⟨bs 24 0xbfabaa, bs 28 0xbfababf, bs 26 0x2fefeaa, bs 30 0x2fefeabf⟩
def mh5 : Mark := ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩
def mh6 : Mark := ⟨bs 68 0xaaffbfbfaaefeabaa, bs 72 0xaaffbfbfaaefeababf, bs 70 0x2abfefefeabbfafeaa, bs 74 0x2abfefefeabbfafeabf⟩
def mh7 : Mark := ⟨bs 56 0xaafebfeaababaa, bs 60 0xaafebfeaabababf, bs 58 0x2abfaffaaaefeaa, bs 62 0x2abfaffaaaefeabf⟩
def mh8 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩
def mh9 : Mark := ⟨bs 46 0x2aababbfeaaa, bs 50 0x2aababbfeaabf, bs 48 0xaaaeaeffbfaa, bs 52 0xaaaeaeffbfabf⟩
def mh10 : Mark := ⟨bs 72 0xbfbfeabfeaabababaa, bs 76 0xbfbfeabfeaababababf, bs 74 0x2feffaaffaaaeaefeaa, bs 78 0x2feffaaffaaaeaefeabf⟩
def mh11 : Mark := ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩
def mh12 : Mark := ⟨bs 46 0x2abfeabfeaaa, bs 50 0x2abfeabfeaabf, bs 48 0xaaffaaffbfaa, bs 52 0xaaffaaffbfabf⟩
def mh13 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩
def mh14 : Mark := ⟨bs 74 0x2abfefeffaafebfeaaa, bs 78 0x2abfefeffaafebfeaabf, bs 76 0xaaffbfbfeabfaffbfaa, bs 80 0xaaffbfbfeabfaffbfabf⟩
def mh15 : Mark := ⟨bs 54 0x2abfeabfeaabaa, bs 58 0x2abfeabfeaababf, bs 56 0xaaffaaffaafeaa, bs 60 0xaaffaaffaafeabf⟩
def mh16 : Mark := ⟨bs 110 0x2feffbfabbfefeffaaffaafeabaa, bs 114 0x2feffbfabbfefeffaaffaafeababf, bs 112 0xbfbfefeaeffbfbfeabfeabfafeaa, bs 116
    0xbfbfefeaeffbfbfeabfeabfafeabf⟩
def mh17 : Mark := ⟨bs 80 0xaaaeaeffaaffaafeabaa, bs 84 0xaaaeaeffaaffaafeababf, bs 82 0x2aababbfeabfeabfafeaa, bs 86 0x2aababbfeabfeabfafeabf⟩
def mh18 : Mark := ⟨bs 32 0xaafeabaa, bs 36 0xaafeababf, bs 34 0x2abfafeaa, bs 38 0x2abfafeabf⟩
def mh19 : Mark := ⟨bs 42 0x2fefebfeaaa, bs 46 0x2fefebfeaabf, bs 44 0xbfbfaffbfaa, bs 48 0xbfbfaffbfabf⟩
def mh20 : Mark := ⟨bs 52 0xbfbfefefeabaa, bs 56 0xbfbfefefeababf, bs 54 0x2feffbfbfafeaa, bs 58 0x2feffbfbfafeabf⟩
def mh21 : Mark := ⟨bs 74 0x2feffaaffaaaefeabaa, bs 78 0x2feffaaffaaaefeababf, bs 76 0xbfbfeabfeaabbfafeaa, bs 80 0xbfbfeabfeaabbfafeabf⟩
def mh22 : Mark := ⟨bs 134 0x2fefebfeabfeabfeabfefeaefebfeaabaa, bs 138 0x2fefebfeabfeabfeabfefeaefebfeaababf, bs 136 0xbfbfaffaaffaaffaaffbfabbfaffaafeaa, bs 140
    0xbfbfaffaaffaaffaaffbfabbfaffaafeabf⟩
def mh23 : Mark := ⟨bs 92 0xaafebfeabfefeaefebfeaaa, bs 96 0xaafebfeabfefeaefebfeaabf, bs 94 0x2abfaffaaffbfabbfaffbfaa, bs 98 0x2abfaffaaffbfabbfaffbfabf⟩
def mh24 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩
def mh25 : Mark := ⟨bs 64 0xbfbfeabfeaababaa, bs 68 0xbfbfeabfeaabababf, bs 66 0x2feffaaffaaaefeaa, bs 70 0x2feffaaffaaaefeabf⟩
def mh26 : Mark := ⟨bs 46 0x2abfeaababaa, bs 50 0x2abfeaabababf, bs 48 0xaaffaaaefeaa, bs 52 0xaaffaaaefeabf⟩
def mh27 : Mark := ⟨bs 74 0x2abfaffbfababbfeaaa, bs 78 0x2abfaffbfababbfeaabf, bs 76 0xaafebfefeaeaeffbfaa, bs 80 0xaafebfefeaeaeffbfabf⟩
def mh28 : Mark := ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩
def mh29 : Mark := ⟨bs 70 0x2abfeaabbfeabfeaaa, bs 74 0x2abfeaabbfeabfeaabf, bs 72 0xaaffaaaeffaaffbfaa, bs 76 0xaaffaaaeffaaffbfabf⟩
def mh30 : Mark := ⟨bs 62 0x2abfeaababbfeaaa, bs 66 0x2abfeaababbfeaabf, bs 64 0xaaffaaaeaeffbfaa, bs 68 0xaaffaaaeaeffbfabf⟩
def mh31 : Mark := ⟨bs 96 0xaaffaaffbfbfeabfeaababaa, bs 100 0xaaffaaffbfbfeabfeaabababf, bs 98 0x2abfeabfefeffaaffaaaefeaa, bs 102 0x2abfeabfefeffaaffaaaefeabf⟩
def mh32 : Mark := ⟨bs 84 0xbfbfeaabbfaaefeababaa, bs 88 0xbfbfeaabbfaaefeabababf, bs 86 0x2feffaaaefeabbfaaefeaa, bs 90 0x2feffaaaefeabbfaaefeabf⟩
def mh33 : Mark := ⟨bs 70 0x2abfeabfeaabababaa, bs 74 0x2abfeabfeaababababf, bs 72 0xaaffaaffaaaeaefeaa, bs 76 0xaaffaaffaaaeaefeabf⟩
def mh34 : Mark := ⟨bs 40 0xaaaefeabaa, bs 44 0xaaaefeababf, bs 42 0x2aabbfafeaa, bs 46 0x2aabbfafeabf⟩
def mh35 : Mark := ⟨bs 34 0x2fefeabaa, bs 38 0x2fefeababf, bs 36 0xbfbfafeaa, bs 40 0xbfbfafeabf⟩
def mh36 : Mark := ⟨bs 64 0xbfbfeabfeabfeaaa, bs 68 0xbfbfeabfeabfeaabf, bs 66 0x2feffaaffaaffbfaa, bs 70 0x2feffaaffaaffbfabf⟩
def mh37 : Mark := ⟨bs 74 0x2abfeabfefefeababaa, bs 78 0x2abfeabfefefeabababf, bs 76 0xaaffaaffbfbfaaefeaa, bs 80 0xaaffaaffbfbfaaefeabf⟩
def mh38 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩
def mh39 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩
def mh40 : Mark := ⟨bs 40 0xbfabbfeaaa, bs 44 0xbfabbfeaabf, bs 42 0x2feaeffbfaa, bs 46 0x2feaeffbfabf⟩
def mh41 : Mark := ⟨bs 56 0xbfbfeabfeaabaa, bs 60 0xbfbfeabfeaababf, bs 58 0x2feffaaffaafeaa, bs 62 0x2feffaaffaafeabf⟩
def mh42 : Mark := ⟨bs 56 0xaaffbfbfeaabaa, bs 60 0xaaffbfbfeaababf, bs 58 0x2abfefeffaafeaa, bs 62 0x2abfefeffaafeabf⟩
def mh43 : Mark := ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩
def mh44 : Mark := ⟨bs 60 0xbfbfefeaefeabaa, bs 64 0xbfbfefeaefeababf, bs 62 0x2feffbfabbfafeaa, bs 66 0x2feffbfabbfafeabf⟩
def mh45 : Mark := ⟨bs 64 0xaaffbfbfeabfeaaa, bs 68 0xaaffbfbfeabfeaabf, bs 66 0x2abfefeffaaffbfaa, bs 70 0x2abfefeffaaffbfabf⟩
def mh46 : Mark := ⟨bs 56 0xaaaefeabababaa, bs 60 0xaaaefeababababf, bs 58 0x2aabbfaaeaefeaa, bs 62 0x2aabbfaaeaefeabf⟩
def mh47 : Mark := ⟨bs 66 0x2feaeffaaffbfabaa, bs 70 0x2feaeffaaffbfababf, bs 68 0xbfabbfeabfefefeaa, bs 72 0xbfabbfeabfefefeabf⟩
def mh48 : Mark := ⟨bs 40 0xbfbfeaabaa, bs 44 0xbfbfeaababf, bs 42 0x2feffaafeaa, bs 46 0x2feffaafeabf⟩
def mh49 : Mark := ⟨bs 118 0x2feaeffbfbfefeaeffaaffbfbfeaaa, bs 122 0x2feaeffbfbfefeaeffaaffbfbfeaabf, bs 120 0xbfabbfefeffbfabbfeabfefeffbfaa, bs 124
    0xbfabbfefeffbfabbfeabfefeffbfabf⟩
def mh50 : Mark := ⟨bs 66 0x2feffaaffbfbfeaaa, bs 70 0x2feffaaffbfbfeaabf, bs 68 0xbfbfeabfefeffbfaa, bs 72 0xbfbfeabfefeffbfabf⟩
def mh51 : Mark := ⟨bs 56 0xaaffbfabbfeaaa, bs 60 0xaaffbfabbfeaabf, bs 58 0x2abfefeaeffbfaa, bs 62 0x2abfefeaeffbfabf⟩
def mh52 : Mark := ⟨bs 76 0xbfbfefeffaafebfeaaa, bs 80 0xbfbfefeffaafebfeaabf, bs 78 0x2feffbfbfeabfaffbfaa, bs 82 0x2feffbfbfeabfaffbfabf⟩
def mh53 : Mark := ⟨bs 86 0x2aabababbfeabfeabfeaaa, bs 90 0x2aabababbfeabfeabfeaabf, bs 88 0xaaaeaeaeffaaffaaffbfaa, bs 92 0xaaaeaeaeffaaffaaffbfabf⟩
def mh54 : Mark := ⟨bs 94 0x2fefebfeabfefeffbfbfeaaa, bs 98 0x2fefebfeabfefeffbfbfeaabf, bs 96 0xbfbfaffaaffbfbfefeffbfaa, bs 100 0xbfbfaffaaffbfbfefeffbfabf⟩
def mh55 : Mark := ⟨bs 58 0x2feffbfabababaa, bs 62 0x2feffbfababababf, bs 60 0xbfbfefeaeaefeaa, bs 64 0xbfbfefeaeaefeabf⟩
def mh56 : Mark := ⟨bs 60 0xbfbfefefeababaa, bs 64 0xbfbfefefeabababf, bs 62 0x2feffbfbfaaefeaa, bs 66 0x2feffbfbfaaefeabf⟩
def mh57 : Mark := ⟨bs 68 0xbfbfefeffbfbfeaaa, bs 72 0xbfbfefeffbfbfeaabf, bs 70 0x2feffbfbfefeffbfaa, bs 74 0x2feffbfbfefeffbfabf⟩
def mh58 : Mark := ⟨bs 150 0x2abfefeaeffaaffaaffbfbfaffbfbfeabfeaaa, bs 154 0x2abfefeaeffaaffaaffbfbfaffbfbfeabfeaabf, bs 152 0xaaffbfabbfeabfeabfefefebfefeffaaffbfaa, bs
    156 0xaaffbfabbfeabfeabfefefebfefeffaaffbfabf⟩
def mh59 : Mark := ⟨bs 54 0x2aababbfeaabaa, bs 58 0x2aababbfeaababf, bs 56 0xaaaeaeffaafeaa, bs 60 0xaaaeaeffaafeabf⟩
def mh60 : Mark := ⟨bs 58 0x2abfefeffbfabaa, bs 62 0x2abfefeffbfababf, bs 60 0xaaffbfbfefefeaa, bs 64 0xaaffbfbfefefeabf⟩
def mh61 : Mark := ⟨bs 64 0xbfababbfeabfeaaa, bs 68 0xbfababbfeabfeaabf, bs 66 0x2feaeaeffaaffbfaa, bs 70 0x2feaeaeffaaffbfabf⟩
def mh62 : Mark := ⟨bs 48 0xbfababababaa, bs 52 0xbfabababababf, bs 50 0x2feaeaeaefeaa, bs 54 0x2feaeaeaefeabf⟩
def mh63 : Mark := ⟨bs 58 0x2feffaaffbfabaa, bs 62 0x2feffaaffbfababf, bs 60 0xbfbfeabfefefeaa, bs 64 0xbfbfeabfefefeabf⟩
def mh64 : Mark := ⟨bs 86 0x2aababbfeabfeabfeaabaa, bs 90 0x2aababbfeabfeabfeaababf, bs 88 0xaaaeaeffaaffaaffaafeaa, bs 92 0xaaaeaeffaaffaaffaafeabf⟩
def ih0 : List Bool := bs 44 0xbfbfefeaeff
def ih1 : List Bool := bs 50 0x2feffaaffaaff
def ih2 : List Bool := bs 18 0x2feff
def ih3 : List Bool := bs 24 0xaaaeff
def ih4 : List Bool := bs 64 0xaaaeaeffaaffaaff
def ih5 : List Bool := bs 26 0x2abfaff
def ih6 : List Bool := bs 26 0x2feaeff
def ih7 : List Bool := bs 34 0x2abfefeff
def ih8 : List Bool := bs 16 0xaaff
def ih9 : List Bool := bs 68 0xaafebfefeffaaaeff
def ih10 : List Bool := bs 34 0x2feffaaff
def ih11 : List Bool := bs 66 0x2feffaaffaaaeaeff
def ih12 : List Bool := bs 36 0xbfbfefeff
def ih13 : List Bool := bs 144 0xaafeabbfeabfefeffaaffbfbfefeffaaaeff
def ih14 : List Bool := bs 32 0xaaffaaff
def ih15 : List Bool := bs 28 0xbfbfaff
def ih16 : List Bool := bs 58 0x2feffaaaeaeaeff
def ih17 : List Bool := bs 52 0xbfbfeabfefeff
def ih18 : List Bool := bs 58 0x2aabbfeabfefeff
def ih19 : List Bool := bs 76 0xbfbfeabfefeffaaaeff
def ih20 : List Bool := bs 70 0x2abfefeaeffbfbfaff
def ih21 : List Bool := bs 44 0xbfbfaffaaff
def ih22 : List Bool := bs 76 0xaaffbfabbfeabfefeff
def ih23 : List Bool := bs 48 0xaaffaaaeaeff
def ih24 : List Bool := bs 50 0x2aababbfefeff
def ih25 : List Bool := bs 46 0x2feffbfbfaff
def ih26 : List Bool := bs 52 0xbfabbfefeaeff
def ih27 : List Bool := bs 68 0xbfbfefeaeaeaeaeff
def ih28 : List Bool := bs 58 0x2abfefeffaaaeff
def ih29 : List Bool := bs 34 0x2abfaaeff
def ih30 : List Bool := bs 44 0xbfbfeabfaff
def ih31 : List Bool := bs 48 0xaaffaaffaaff
def ih32 : List Bool := bs 86 0x2abfaffbfababbfefeaeff
def ih33 : List Bool := bs 56 0xaaffaaffaaaeff
def ih34 : List Bool := bs 60 0xaaffbfababbfaff
def ih35 : List Bool := bs 40 0xaaaeaeaeff
def ih36 : List Bool := bs 46 0x2fefebfefeff
def ih37 : List Bool := bs 112 0xbfbfeabfefeaeaeffaafebfefeff
def ih38 : List Bool := bs 86 0x2feffbfababbfeabfefeff
def ih39 : List Bool := bs 66 0x2abfeabfaaeaeaeff
def ih40 : List Bool := bs 68 0xaaffbfbfeabfefeff
def ih41 : List Bool := bs 54 0x2feaeffbfbfaff
def ih42 : List Bool := bs 60 0xaaffbfbfefeaeff
def ih43 : List Bool := bs 64 0xbfbfefeffbfbfaff
def ih44 : List Bool := bs 78 0x2abfeabfefefebfefeff
def ih45 : List Bool := bs 76 0xbfbfeabfefeaeaeaeff
def ih46 : List Bool := bs 44 0xaafebfefeff
def ih47 : List Bool := bs 68 0xaafebfefeaeaeaeff
def ih48 : List Bool := bs 58 0x2abfefeaeffaaff
def ih49 : List Bool := bs 68 0xbfbfeabfefeaeaeff
def ih50 : List Bool := bs 36 0xbfbfaaeff
def ih51 : List Bool := bs 70 0x2abfefeaefebfefeff
def ih52 : List Bool := bs 42 0x2abfaaeaeff
def ih53 : List Bool := bs 76 0xaaffaaffbfbfeabfaff
def ih54 : List Bool := bs 70 0x2abfefeffbfbfefeff
def ih55 : List Bool := bs 66 0x2abfefeaeffaaaeff
def ih56 : List Bool := bs 96 0xbfbfeabfeabfaaefebfefeff
def ih57 : List Bool := bs 32 0xaaaeaeff
def ih58 : List Bool := bs 50 0x2feffaaaeaeff
def ih59 : List Bool := bs 42 0x2abfaffaaff
def ih60 : List Bool := bs 42 0x2feffaaaeff
def ih61 : List Bool := bs 68 0xaaffbfababbfefeff
def ih62 : List Bool := bs 96 0xbfbfefeffbfbfefeffaaaeff
def ih63 : List Bool := bs 82 0x2feffbfbfefeffbfbfaff
def ih64 : List Bool := bs 52 0xbfbfeabfaaeff
def ih65 : List Bool := bs 54 0x2feffbfabbfaff
def ih66 : List Bool := bs 78 0x2abfefeffaafebfefeff
def ih67 : List Bool := bs 58 0x2abfeabfefeaeff
def ih68 : List Bool := bs 62 0x2feffaafebfefeff
def ih69 : List Bool := bs 64 0xbfbfefefebfefeff
def ih70 : List Bool := bs 50 0x2abfefeffaaff
def ih71 : List Bool := bs 68 0xbfbfeabfeaabbfaff
def ih72 : List Bool := bs 60 0xbfbfefeffaaaeff
def ih73 : List Bool := bs 54 0x2feffbfbfaaeff
def ih74 : List Bool := bs 50 0x2abfeabfefeff
def ih75 : List Bool := bs 78 0x2feffbfbfefeffaaaeff
def ih76 : List Bool := bs 52 0xaaaefebfefeff
def ih77 : List Bool := bs 80 0xaaffaaffaaffaaffaaff
def ih78 : List Bool := bs 54 0x2fefeabbfaaeff
def ih79 : List Bool := bs 102 0x2aababbfaaefeababbfefeaeff
def ih80 : List Bool := bs 90 0x2fefebfeabfefeffbfbfaff
def ih81 : List Bool := bs 72 0xbfbfaaeaefeabbfaff
def ih82 : List Bool := bs 78 0x2feaeffbfbfeabfefeff
def ih83 : List Bool := bs 50 0x2abfefeaeaeff
def ih84 : List Bool := bs 68 0xbfbfeabfeabfefeff
def ih85 : List Bool := bs 104 0xbfbfefeffaaffbfbfeabfefeff
def ih86 : List Bool := bs 60 0xaaffbfabbfaaeff
def ih87 : List Bool := bs 50 0x2feaeffaaaeff
def ih88 : List Bool := bs 50 0x2abfeabfaaeff
def ih89 : List Bool := bs 76 0xaafebfeabfeabfefeff
def ih90 : List Bool := bs 84 0xaaaefebfeabfefeaeaeff
def ih91 : List Bool := bs 64 0xbfbfaffbfbfaaeff
def ih92 : List Bool := bs 60 0xaaffbfbfaaeaeff
def ih93 : List Bool := bs 84 0xaaffbfababbfefeffaaff
def ih94 : List Bool := bs 52 0xbfbfefeffaaff
def ih95 : List Bool := bs 42 0x2abfefeaeff
def ih96 : List Bool := bs 126 0x2aababbfeaabbfefeffbfbfeabfefeff
def ih97 : List Bool := bs 68 0xaaaefeababbfefeff
def ih98 : List Bool := bs 168 0xbfbfeabfeabfefefebfeabfeabfeabfefeaeaeaeff
def ih99 : List Bool := bs 60 0xbfbfeaabbfaaeff
def ih100 : List Bool := bs 70 0x2feffbfbfeaabbfaff
def ih101 : List Bool := bs 136 0xbfabbfeabfaaeffaaaefeababbfaaeaeff

/-! The tapes behind the erased runs -/

def bt0 : B :=
  .lev false (bs 295 0x5fdff55ff7f7fd75d57fdfdff55ff7f7fd75dfd5dff5d77f577fd75dff555d557f55fff555) (bs 306
    0x2feffaaffbfbfebaeabfefeffaaffbfbfebaefeaeffaebbfabbfebaeffaaaefeafffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 ih6], gs 4, [.go [1] 0, .go [] 0, .go [] 0, .ink 2
    ih7], gs 3, [.go [1] 0, .go [] 0, .go [1] 0, .ink 2 ih2, .go [] 0, .go [] 0, .ink 1 ih8], gs 9, [.go [1, 1] 0]]) 6 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20
    0xbfabf⟩ (bs 216 0xbfbfeabfefeffaebaaffbfbfebffeaaaffaafffeabfeabfeaefeab)
def bt1 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt0
  ⟨[1, 1, 1], 0, bs 164 0xaaffaefeffaebaaffbfbfebaefeaeffaebbfafeab, (List.flatten [gs 3, [.go [1, 1] 0, .ink 2 ih3, .ink 2 ih6, .ink 2 ih7, .ink 2 ih2, .ink 1 ih8]]),
    .calm⟩
def bt2 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt0
  ⟨[1, 1, 1], 0, bs 162 0x2abfebbfbfebaeabfefeffaebbfabbfebaeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6, .ink 2 ih6, .ink 2 ih7, .ink 2 ih2, .ink 1 ih8]]), .calm⟩
def bt3 : B :=
  .hit false (bs 198 0x15fd557f7f7f555d57f57f5fff5fd57ffd7f55fff5fd57f555) (bs 209 0xafeaabfbfbfaaaebfafebfbfeabffeabaafffaaeaaaeabfafeab) 20 (List.flatten [gs 4, [.ink 2
    ih3], gs 6, [.ink 2 ih18], gs 6, [.ink 2 ih2], gs 6, [.ink 1 ih10], gs 23]) (bs 215 0x7fabfaafefefeaaafebaefffaebfbfbfefeafebaebaebaebaebaeb) (bs 225
    0xfbefbefbefbefbefbeffffe03ff83ef8fe03efff83e0ffefffbfffff) 8 4 (bs 233 0xaaaaaaaeaabbfbfaaeabfaffbfffaaefeffaaaabaebaebaebaebaebaeb) [.ink 2 ih3, .ink 2 ih18, .ink 2
    ih2, .ink 1 ih10] 13 ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩ (bs 123 0x2aaaaaabaaaefefeabaafebfefffeab)
def bt4 : B :=
  .lev false (bs 164 0xfd75d5577fd75d5d55755fd7f55fff55fdfff5555) (bs 175 0x7ebaeaabbfebaeaeaabaafebfaaffffefeaeffaafeab) 20 (List.flatten [gs 6, [.ink 2 ih6], gs 30]) 16
    ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩ (bs 143 0x7ebaeaabbfebaefeaaaebafeffaaaeaafeab)
def bt5 : B :=
  .sep false (bs 74 0x157f7f5fff5fd57f555) 20 0 (bs 95 0xfe0f83efffbfff800ffe0f8) false bt4
  ⟨[1, 1, 1, 1], 0, bs 124 0xbffebaabfefeababbfeaaaeabfafeab, (List.flatten [gs 4, [.ink 2 ih3], gs 7, [.ink 2 ih7], gs 5]), (.conv [2, 3, 3] (bs 100
    0xbffebabffefeaebffffbfbfeb) (bs 116 0x7df01ffc1fc0007f7ffdfdfc7ffc0) 2 (bs 132 0xfebbfebfafeaeaeabfaffbfeaefeffaeb) 30 (List.flatten [[.ink 2 ih3, .ink 2 ih7, .ink 2
    ih2], gs 3, [.ink 2 ih5], gs 6, [.ink 2 ih2, .go [] 0, .ink 1 ih15, .go [] 0]]) 2 ⟨bs 40 0xaafeababaa, bs 44 0xaafeabababf, bs 42 0x2abfaaefeaa, bs 46 0x2abfaaefeabf⟩
    (bs 232 0xabababababababababababababababababababababababababbfaabfeb))⟩
def bt6 : B :=
  .run false (bs 52 0x5fd555fd7f555) (bs 63 0x2febfaafebfafeab) 20 (gs 3) (bs 77 0x1febfafeabfafffbffeb) (bs 87 0x3ef8fefff80fff83e0f800) false bt5
  ⟨[1, 1, 1, 1, 1], 0, bs 298 0x2fefebfebbfbfebaeabfaffaebbfbfebaeabfefeffaebaaaeffaebbfafeabafeffaaaeffaeb, (List.flatten [[.go [] 0, .go [1] 0, .ink 2 ih28], gs 5, [.go
    [1] 0, .ink 2 ih29, .go [] 0, .ink 1 ih15], gs 5, [.go [1] 0], gs 11, [.go [1] 0]]), (.lev 10 ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48
    0xbfbfefefeabf⟩ (bs 138 0x2fefebfebbfbfebaeabffeaaffabaaaaaab))⟩
def bt7 : B :=
  .run false (bs 52 0x5fd555fd7f555) (bs 63 0x2febfaafebfafeab) 20 (gs 3) (bs 77 0x1febfafeabfafffbffeb) (bs 87 0x3ef8fefff80fff83e0f800) true bt5
  ⟨[1, 1, 1, 1, 1], 0, bs 296 0xbfbfaffaefeffaebaafebfebaefeffaebaaffbfbfebaeaabbfebaeaafeabafeffaaaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih28], gs 9, [.go [1]
    0]]), (.lev 6 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 220 0xbfbfaffaefeffaebaafebfebaefeffaebaaffbfbfebaeafffaaabab))⟩
def bt8 : B :=
  .sep false (bs 74 0x157f7f5fff5fd57f555) 20 0 (bs 95 0xfe0f83efffbfff800ffe0f8) true bt4
  ⟨[1, 1, 1], 0, bs 126 0x2feaeffaebfeaababbfeaaaeabfafeab, (List.flatten [gs 4, [.ink 2 ih3], gs 3, [.go [1] 0], gs 3, [.ink 2 ih7], gs 6, [.ink 2 ih2, .go [] 0, .go [2,
    3] 2], gs 4, [.ink 2 ih8], gs 5, [.go [] 1, .ink 1 ih10], gs 7, [.go [1] 2, .go [] 0, .go [] 0, .ink 2 ih1], gs 4, [.ink 1 ih8], gs 5]), (.conv [1] (bs 80
    0xfffafebfbffffeabfaeb) (bs 74 0x1f7df7ffc7f7c07ffc0) 2 (bs 90 0x3faeffafeffaeffaaaebaeb) 30 (List.flatten [[.ink 2 ih3, .ink 2 ih7, .ink 2 ih2, .ink 2 ih8, .ink 1
    ih10, .ink 2 ih1, .ink 1 ih8], gs 42]) 25 ⟨bs 104 0xaaffaafeababbfeabfeabfeaaa, bs 108 0xaaffaafeababbfeabfeabfeaabf, bs 106 0x2abfeabfaaeaeffaaffaaffbfaa, bs 110
    0x2abfeabfaaeaeffaaffaaffbfabf⟩ (bs 244 0xababababababababababababababababababababababababfebaabfbfeaab))⟩
def bt9 : B :=
  .run false (bs 52 0x5fd555fd7f555) (bs 63 0x2febfaafebfafeab) 20 (gs 3) (bs 77 0x1febfafeabfafffbffeb) (bs 87 0x3ef8fefff80fff83e0f800) false bt8
  ⟨[1, 1, 1, 1, 1], 0, bs 348 0xaaffaefeffaaffaaffaebbfbfeabfebaaffaebbfbfebaeabfefeffaebaaaeffaebbfafeabafeffaaaeffaeb, (List.flatten [[.go [] 0, .go [1] 0, .ink 2 ih28],
    gs 5, [.go [1] 0, .ink 2 ih29, .go [] 0, .ink 1 ih15], gs 5, [.go [1] 0], gs 11, [.go [1] 0]]), (.lev 10 ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44
    0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩ (bs 188 0xaaffaefeffaaffaaffaebbfbfeabfebafeaaffabaaaaaab))⟩
def bt10 : B :=
  .run false (bs 52 0x5fd555fd7f555) (bs 63 0x2febfaafebfafeab) 20 (gs 3) (bs 77 0x1febfafeabfafffbffeb) (bs 87 0x3ef8fefff80fff83e0f800) true bt8
  ⟨[1, 1, 1, 1, 1], 0, bs 346 0x2abfebbfbfeabfeabfebaefeffaaffaeabfebaefeffaebaaffbfbfebaeaabbfebaeaafeabafeffaaaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih28],
    gs 9, [.go [1] 0]]), (.lev 6 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 270
    0x2abfebbfbfeabfeabfebaefeffaaffaeabfebaefeffaebaaffbfbfebaeafffaaabab))⟩
def bt11 : B :=
  .lev false (bs 114 0x17f5555fd7f5fdfd7f5fff5fff555) (bs 125 0x1faaabfaaeaabafeaeffaaaaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 ih6], gs 7]) 5 ⟨bs 14 0x2aaa, bs 18
    0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 87 0x7eaaafefebaafeabbfebab)
def bt12 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt11
  ⟨[1, 1, 1], 0, bs 66 0x2feaeffaebbfafeab, (List.flatten [gs 3, [.go [1, 1] 0, .ink 2 ih3, .ink 2 ih6]]), .calm⟩
def bt13 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt11
  ⟨[1, 1, 1], 0, bs 64 0xbfabbfebaeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6, .ink 2 ih6]]), .calm⟩
def bt14 : B :=
  .lev false (bs 84 0x55755fd7f55fff55fdfd5) (bs 95 0x2abaafebfaafffafeffffeab) 20 (List.flatten [gs 9, [.ink 2 ih12], gs 10]) 6 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa,
    bs 20 0xbfabf⟩ (bs 73 0xbfaffbfabbfebfaaab)
def bt15 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt14
  ⟨[1, 1, 1], 0, bs 76 0xbfbfefeffaebbfafeab, (List.flatten [gs 3, [.go [1, 1] 0, .ink 2 ih3, .ink 2 ih12]]), .calm⟩
def bt16 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt14
  ⟨[1, 1, 1], 0, bs 74 0x2feffbfbfebaeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6, .ink 2 ih12]]), .calm⟩
def bt17 : B :=
  .lev false (bs 190 0x1d757555d57f5fd57ffd57f7ffd55fd7f55fdfd7ffd7f555) (bs 201 0xebabaaaeabfafebfafeaabbfebabaafebfaaeaeffaabfafeab) 20 (List.flatten [gs 4, [.ink 2 ih3],
    gs 28]) 15 ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩ (bs 155 0x3aeaeafebaafebfafeababfaeaaffaeaabfeaab)
def bt18 : B :=
  .run false (bs 132 0x55fdfd7ffd7f555fd555fd7f5fd57f555) (bs 143 0x2afefebffebfaaafebfaafebfaaeabfafeab) 20 (List.flatten [gs 4, [.ink 2 ih3], gs 7, [.ink 2 ih36], gs 7])
    (bs 123 0x7faafefebffffbfbffeabfaffbfbfeb) (bs 133 0xfbe03ff80fbffe003ff83f800ffe0f800) false bt17
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 162 0x2afebabfafefeabfebafeaeaeffaafebfefeffaeb, (List.flatten [[.ink 2 ih3, .ink 2 ih36], gs 7, [.ink 2 ih37], gs 6]), (.lev 4 ⟨bs 14 0x2aaa,
    bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 52 0xbfaaaaaaebfab))⟩
def bt19 : B :=
  .lev false (bs 355 0x557fd57fd77f577fdfdfd7fd77f7fd57fdfdff555dff5d7555dff5d757555d57f5fd57ffd57f7ffd55fd7f555) (bs 366
    0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebabaaaeabfafeabffeabfbffffaafebfafeab) 20 (List.flatten [gs 12, [.ink 2 ih19], gs 3, [.go [1] 0, .go [] 0,
    .go [] 0, .ink 1 ih41], gs 5, [.ink 1 ih14], gs 6]) 4 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 254
    0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebabfaeaafffebaaaab)
def bt20 : B :=
  .run false (bs 56 0x55fff5557f5555) (bs 67 0x2afffafeaabaafeab) 20 (gs 5) (bs 89 0x1feabffebfaafffbfabbfeb) (bs 99 0x3ef8fe0ffe03ffe0f80fff800) false bt19
  ⟨[1, 1, 1, 1, 1], 0, bs 282 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebfffaaeaaaebfbfefeaeffaeb, (List.flatten [gs 3, [.ink 2 ih42, .go [] 0, .go [1, 1] 0], gs 7,
    [.ink 2 ih36], gs 3, [.go [1, 1, 1] 0], gs 6, [.ink 1 ih43, .go [] 0, .go [] 0, .ink 1 ih8], gs 3, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 ih6, .go [] 0, .go [0, 3]
    2], gs 20]), (.lev 12 ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩ (bs 100 0xfffabfbffebfeababbfeabfab))⟩
def bt21 : B :=
  .run false (bs 202 0x157ffd7ffd7f55fff5fd5557f7f5fd5fd57f55fd5fd57f55555) (bs 213 0xabffebffebfaafffafeaaabfbfafeafeabfaafeafeabfbfaafeab) 20 (List.flatten [gs 6, [.ink 2
    ih6], gs 10, [.ink 2 ih40], gs 6, [.ink 2 ih6, .go [] 0, .go [] 0, .ink 1 ih15], gs 17]) (bs 189 0x1feabffebffebfaafffafefffbfaaffbfabfaebaebaebaeb) (bs 199
    0x3efbefbefbefbeffffe3ffe0ffff83e03ffe0f800f80fff800) false bt20
  ⟨[1, 1, 1, 1, 1], 0, bs 456 0xbfabbfebaeabfebbfbfefeffbfbfaffaefefebfefeffaebaaffbfbfefeaeffaebfffafeaaaeabffeabaaabaafeaeabfeaaaaebaebaebaebaeb, [.ink 2 ih6, .ink 2
    ih40, .ink 2 ih6, .ink 1 ih15], (.lev 10 ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩ (bs 366
    0x2feaeffaebaaffaefeffbfbfefefebfebbfbfaffbfbfebaeabfefeffbfabbfebafffebfaaabaafffaaeaaaeabfab))⟩
def bt22 : B :=
  .run false (bs 202 0x157ffd7ffd7f55fff5fd5557f7f5fd5fd57f55fd5fd57f55555) (bs 213 0xabffebffebfaafffafeaaabfbfafeafeabfaafeafeabfbfaafeab) 20 (List.flatten [gs 6, [.ink 2
    ih6], gs 10, [.ink 2 ih40], gs 6, [.ink 2 ih6, .go [] 0, .go [] 0, .ink 1 ih15], gs 17]) (bs 189 0x1feabffebffebfaafffafefffbfaaffbfabfaebaebaebaeb) (bs 199
    0x3efbefbefbefbeffffe3ffe0ffff83e03ffe0f800f80fff800) true bt20
  ⟨[1, 1, 1, 1, 1], 0, bs 454 0x2feaeffaebaaffaefeffbfbfefefebfebbfbfaffbfbfebaeabfefeffbffebfeabfeaafeaaaeabffeabaaabaafeaeabfeaaaaebaebaebaebaeb, [.ink 2 ih6, .ink 2
    ih40, .ink 2 ih6, .ink 1 ih15], (.lev 10 ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩ (bs 364
    0xbfabbfebaeabfebbfbfefeffbfbfaffaefefebfefeffaebaaffbfbfefffaffaaffaabfaaabaafffaaeaaaeabfab))⟩
def bt23 : B :=
  .run false (bs 56 0x55fff5557f5555) (bs 67 0x2afffafeaabaafeab) 20 (gs 5) (bs 89 0x1feabffebfaafffbfabbfeb) (bs 99 0x3ef8fe0ffe03ffe0f80fff800) true bt19
  ⟨[1, 1, 1, 1, 1], 0, bs 280 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeafebfeabfeaaaeaaaebfbfefeaeffaeb, (List.flatten [gs 3, [.ink 2 ih42], gs 7, [.ink 2 ih7], gs 7, [.ink
    2 ih42], gs 4, [.go [1, 1] 0], gs 8, [.ink 2 ih47], gs 9, [.go [1, 1] 0], gs 3, [.go [0] 2], gs 8]), (.lev 12 ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50
    0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩ (bs 84 0xfebfbffeababfebaafeab))⟩
def bt24 : B :=
  .run false (bs 202 0x157ffd7ffd7f55fff5fd5557f7f5fd5fd57f55fd5fd57f55555) (bs 213 0xabffebffebfaafffafeaaabfbfafeafeabfaafeafeabfbfaafeab) 20 (List.flatten [gs 6, [.ink 2
    ih6], gs 10, [.ink 2 ih40], gs 6, [.ink 2 ih6, .go [] 0, .go [] 0, .ink 1 ih15], gs 17]) (bs 189 0x1feabffebffebfaafffafefffbfaaffbfabfaebaebaebaeb) (bs 199
    0x3efbefbefbefbeffffe3ffe0ffff83e03ffe0f800f80fff800) false bt23
  ⟨[1, 1, 1, 1, 1], 0, bs 466 0x2abfaffbfabababbfebaeabfefeffbfabbfebaeabfefeffaebaaffbfbfefeaeffaebfffafeaaaeabffeabaaabaafeaeabfeaaaaebaebaebaebaeb, [.ink 2 ih6, .ink 2
    ih40, .ink 2 ih6, .ink 1 ih15], (.lev 10 ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩ (bs 376
    0xaafebfefeaeaeaeffaebaaffbfbfefeaeffaebaaffbfbfebaeabfefeffbfabbfebafffebfaaabaafffaaeaaaeabfab))⟩
def bt25 : B :=
  .run false (bs 202 0x157ffd7ffd7f55fff5fd5557f7f5fd5fd57f55fd5fd57f55555) (bs 213 0xabffebffebfaafffafeaaabfbfafeafeabfaafeafeabfbfaafeab) 20 (List.flatten [gs 6, [.ink 2
    ih6], gs 10, [.ink 2 ih40], gs 6, [.ink 2 ih6, .go [] 0, .go [] 0, .ink 1 ih15], gs 17]) (bs 189 0x1feabffebffebfaafffafefffbfaaffbfabfaebaebaebaeb) (bs 199
    0x3efbefbefbefbeffffe3ffe0ffff83e03ffe0f800f80fff800) true bt23
  ⟨[1, 1, 1, 1, 1], 0, bs 464 0xaafebfefeaeaeaeffaebaaffbfbfefeaeffaebaaffbfbfebaeabfefeffbffebfeabfeaafeaaaeabffeabaaabaafeaeabfeaaaaebaebaebaebaeb, [.ink 2 ih6, .ink 2
    ih40, .ink 2 ih6, .ink 1 ih15], (.lev 10 ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩ (bs 374
    0x2abfaffbfabababbfebaeabfefeffbfabbfebaeabfefeffaebaaffbfbfefffaffaaffaabfaaabaafffaaeaaaeabfab))⟩
def bt26 : B :=
  .lev false (bs 405 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd75d5d55755fd7f55fff5fd5fd5575557f555fd7f7f5fdfd5) (bs 416
    0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeaabbfebaeaeaabaafebfaafffafeafeaabaaabfaaafebfbffeffffeab) 20 (List.flatten [gs 8, [.ink 2 ih12], gs 10, [.ink 1
    ih48], gs 5, [.ink 1 ih36, .go [] 0, .go [] 0, .ink 1 ih8], gs 12, [.ink 1 ih49], gs 5, [.go [1] 0, .ink 2 ih2], gs 6, [.ink 1 ih10], gs 3, [.ink 1 ih8], gs 22]) 12
    ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩ (bs 252 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeafffabfbfeafeaab)
def bt27 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt26
  ⟨[1, 1, 1], 0, bs 380 0xaaffaefeffaaffaefeffaebbfbfeabfefeaeaeffaeabfebbfbfaffbfbfebaaffbfabbfeabfebbfbfefeffaebbfafeab, (List.flatten [gs 3, [.go [1, 1] 0, .ink 2 ih3,
    .ink 2 ih12, .ink 1 ih48, .ink 1 ih36, .ink 1 ih8, .ink 1 ih49, .ink 2 ih2, .ink 1 ih10, .ink 1 ih8]]), .calm⟩
def bt28 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt26
  ⟨[1, 1, 1], 0, bs 378 0x2abfebbfbfeabfebbfbfebaefeffaaffbfababbfebaaffaefefebfefeffaeabfefeaeffaaffaefeffbfbfebaeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6, .ink
    2 ih12, .ink 1 ih48, .ink 1 ih36, .ink 1 ih8, .ink 1 ih49, .ink 2 ih2, .ink 1 ih10, .ink 1 ih8]]), .calm⟩
def bt29 : B :=
  .lev false (bs 427 0x557fdfdff7f7f5ff55ff5d77f7fd75d57fd77f7fd57fd755ff5dfdff555dff5d7555dff5d757555d57f5fd57ffd57f7ffd55fd7f555) (bs 438
    0x2abfefeffbfbfaffaaffaebbfbfebaeabfebbfbfeabfebaaffaefeffaaaeffaebaaaeffaebabaaaeabfafeabffeabfbffffaafebfafeab) 20 (List.flatten [gs 12, [.ink 2 ih19], gs 3, [.go
    [1] 0, .go [] 0, .go [] 0, .ink 1 ih41], gs 5, [.ink 1 ih14], gs 6]) 4 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 326
    0x2abfefeffbfbfaffaaffaebbfbfebaeabfebbfbfeabfebaaffaefeffaaaeffaebabfaeaafffebaaaab)
def bt30 : B :=
  .lev false (bs 401 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd75d5d55755fd7f55fff55fdfdfdfd7f57f5fd7f55fff555) (bs 412
    0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaeaabbfebaeaeaabaafebfaafffaafefefefffaaabfafefffaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 ih6], gs 6, [.ink 2 ih36],
    gs 4, [.ink 2 ih6, .go [] 0, .go [] 0, .ink 1 ih8], gs 7, [.ink 2 ih2], gs 10, [.go [1] 0], gs 6, [.ink 2 ih62], gs 7, [.go [1] 0], gs 3, [.ink 4 ih14], gs 24]) 13
    ⟨bs 50 0x2feffbfababaa, bs 54 0x2feffbfabababf, bs 52 0xbfbfefeaefeaa, bs 56 0xbfbfefeaefeabf⟩ (bs 226 0x2abfeabfebbfabbfefefebfebbfbfebfafeaefeabfafeaeaabbfeffab)
def bt31 : B :=
  .lev false (bs 138 0x3fd57ffd555fd557f7f555fff5fd7f55555) (bs 149 0x1feabffeaaafeaabfbfaaafffafebfbfaafeab) 20 (List.flatten [gs 6, [.ink 2 ih6], gs 8, [.ink 2 ih46], gs
    20]) 11 ⟨bs 56 0xaaffbfabbfeaaa, bs 60 0xaaffbfabbfeaabf, bs 58 0x2abfefeaeffbfaa, bs 62 0x2abfefeaeffbfabf⟩ (bs 69 0x1feabffebfaafebfab)
def bt32 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt31
  ⟨[1, 1, 1], 0, bs 122 0x2abfaffbfbfebaefeaeffaebbfafeab, (List.flatten [gs 3, [.go [1, 1] 0, .ink 2 ih3, .ink 2 ih6, .ink 2 ih46]]), .calm⟩
def bt33 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt31
  ⟨[1, 1, 1], 0, bs 120 0xaafebfefeffaebbfabbfebaeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6, .ink 2 ih6, .ink 2 ih46]]), .calm⟩
def bt34 : B :=
  .hit false (bs 142 0x15fd57f55fff55fdfd7ffd7f55fd5fd7f555) (bs 153 0xafeabfaafffaafefebffebfafeaaafebfafeab) 20 (gs 5) (bs 175
    0x7fabfaafeabffeabfbfafffafebfafffbfbfeaabbfeb) (bs 185 0xfbe3fbffe03ff800f83efffe003ff83e03ffefffbfffff) 8 4 (bs 193
    0xaaaaaaaeafffaaffaaaeaeffaabfafffbfefeffaaaeffaeb) (List.flatten [gs 3, [.ink 2 ih72], gs 32]) 17 ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50
    0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩ (bs 111 0x2aaafeaabbfabfebfbfeaaaaaaab)
def bt35 : B :=
  .lev false (bs 116 0xf57f557f5fff57f5ffffd5fd7f555) (bs 127 0x7abfaabfafffabffeaaaaaafebfafeab) 20 (List.flatten [gs 10, [.ink 2 ih75, .go [] 0, .go [] 0]]) 2 ⟨bs 14
    0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 59 0x7abfaabffeabfab)
def bt36 : B :=
  .sep false (bs 36 0x5fd57f555) 20 0 (bs 57 0x3f83e0fbffe0f8) false bt35
  ⟨[1, 1, 1], 0, bs 142 0x2feffbfbfefeffaaaeffaebbfaaeabfafeab, (List.flatten [gs 4, [.ink 2 ih3, .go [] 0, .go [1] 0], gs 3, [.go [2] 2, .go [] 0, .go [] 0, .ink 2 ih76],
    gs 3, [.ink 1 ih15], gs 4]), (.lev 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 62 0x3faffabaffffefeb))⟩
def bt37 : B :=
  .run false (bs 82 0x17f555fd57ffd5fd7f555) (bs 93 0xbfaaafebfaaaaafebfafeab) 20 (List.flatten [gs 8, [.ink 2 ih72, .go [] 0]]) (bs 59 0x7ffefeaffbfbfff) (bs 69
    0xf8003ff8ffffe0000) false bt36
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 196 0xbfbfaffaeaabbfaffbfbfebaeaabbfebaeffaabfafffaeaeb, (List.flatten [[.ink 2 ih72, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 ih8], gs
    4, [.ink 1 ih8], gs 10, [.ink 1 ih77], gs 6, [.ink 2 ih6], gs 9, [.ink 2 ih7, .go [] 0, .go [1, 1, 1, 2] 2], gs 5, [.ink 1 ih7], gs 7, [.ink 1 ih12, .go [] 0, .go []
    0]]), (.lev 2 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 62 0x3fafffebaffffeab))⟩
def bt38 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt37
  ⟨[1, 1, 1], 0, bs 402 0x2feffbfbfebaaffbfbfebaaffbfbfebaefeaeffaebaaffaaffaaffaaffaaffaeabfebaaffaebbfbfefeffaaaeffaebbfafeab, (List.flatten [gs 3, [.go [1, 1] 0, .ink 2
    ih3, .ink 2 ih72, .ink 2 ih8, .ink 1 ih8, .ink 1 ih77, .ink 2 ih6, .ink 2 ih7, .ink 1 ih7, .ink 1 ih12]]), .calm⟩
def bt39 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt37
  ⟨[1, 1, 1], 0, bs 400 0xbfbfefeffaeabfefeffaeabfefeffaebbfabbfebaeabfeabfeabfeabfeabfebaaffaeabfebaefeffbfbfeaabbfebaeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6,
    .ink 2 ih72, .ink 2 ih8, .ink 1 ih8, .ink 1 ih77, .ink 2 ih6, .ink 2 ih7, .ink 1 ih7, .ink 1 ih12]]), .calm⟩
def bt40 : B :=
  .run false (bs 82 0x17f555fd57ffd5fd7f555) (bs 93 0xbfaaafebfaaaaafebfafeab) 20 (List.flatten [gs 8, [.ink 2 ih72, .go [] 0]]) (bs 59 0x7ffefeaffbfbfff) (bs 69
    0xf8003ff8ffffe0000) true bt36
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 194 0x2fefebfebaaaefebfefeffaebaaaeffaebabaabfafffaeaeb, (List.flatten [[.ink 2 ih72], gs 4, [.ink 2 ih8], gs 5, [.ink 1 ih14], gs 3, [.go [1]
    0], gs 4, [.ink 2 ih7], gs 5, [.go [1] 0, .ink 2 ih2], gs 5, [.ink 1 ih8], gs 8, [.ink 1 ih43], gs 4, [.ink 1 ih5], gs 5, [.go [1, 1, 2] 2, .ink 2 ih6, .go [] 0, .go
    [] 0, .ink 1 ih8, .go [] 0, .go [1] 3], gs 9, [.ink 2 ih82, .go [] 0, .go [] 1], gs 7, [.go [] 1]]), (.lev 6 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20
    0xbfabf⟩ (bs 28 0xfeaaaab))⟩
def bt41 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt40
  ⟨[1, 1, 1], 0, bs 516 0xbfabbfefeffaaffbfbfebaeabfebbfabbfebaeabfaffaefeffbfbfefefebfebaaffaefeffaebaaffbfbfebaeabfeabfebaaffaebbfbfefeffaaaeffaebbfafeab, (List.flatten
    [gs 3, [.go [1, 1] 0, .ink 2 ih3, .ink 2 ih72, .ink 2 ih8, .ink 1 ih14, .ink 2 ih7, .ink 2 ih2, .ink 1 ih8, .ink 1 ih43, .ink 1 ih5, .ink 2 ih6, .ink 1 ih8, .ink 2
    ih82]]), .calm⟩
def bt42 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt40
  ⟨[1, 1, 1], 0, bs 514 0x2feaeffbfbfeabfefeffaebaaffaefeaeffaebaafebfebbfbfefeffbfbfaffaeabfebbfbfebaeabfefeffaebaaffaaffaeabfebaefeffbfbfeaabbfebaeaafeab, (List.flatten
    [gs 3, [.go [1] 0, .ink 2 ih6, .ink 2 ih72, .ink 2 ih8, .ink 1 ih14, .ink 2 ih7, .ink 2 ih2, .ink 1 ih8, .ink 1 ih43, .ink 1 ih5, .ink 2 ih6, .ink 1 ih8, .ink 2
    ih82]]), .calm⟩
def bt43 : B :=
  .sep false (bs 36 0x5fd57f555) 20 0 (bs 57 0x3f83e0fbffe0f8) true bt35
  ⟨[1, 1, 1], 0, bs 140 0xbfbfefeffbfbfeaabbfebaeaaaeabfafeab, (List.flatten [gs 4, [.ink 2 ih3], gs 3, [.go [1] 0, .go [] 0, .go [1] 0, .go [] 0, .go [2] 2, .go [] 0, .go
    [] 0, .ink 2 ih89], gs 14]), (.lev 8 ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩ (bs 46 0x3ffeaabfaaab))⟩
def bt44 : B :=
  .run false (bs 82 0x17f555fd57ffd5fd7f555) (bs 93 0xbfaaafebfaaaaafebfafeab) 20 (List.flatten [gs 8, [.ink 2 ih72, .go [] 0]]) (bs 59 0x7ffefeaffbfbfff) (bs 69
    0xf8003ff8ffffe0000) false bt43
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 186 0x2abfaffaaffaaffbfbfebaeaabbfebaeffaabfafffaeaeb, (List.flatten [[.ink 2 ih72, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 ih8], gs 4,
    [.ink 1 ih8], gs 10, [.ink 1 ih77], gs 6, [.ink 2 ih6], gs 9, [.ink 2 ih7, .go [] 0, .go [1] 0], gs 5, [.ink 1 ih7], gs 3, [.go [1, 1] 0], gs 10]), (.lev 8 ⟨bs 14
    0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 64 0xafefffffafefebab))⟩
def bt45 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt44
  ⟨[1, 1, 1], 0, bs 360 0xaaffbfbfebaaffbfbfebaefeaeffaebaaffaaffaaffaaffaaffaeabfebaaffaebbfbfefeffaaaeffaebbfafeab, (List.flatten [gs 3, [.go [1, 1] 0, .ink 2 ih3, .ink 2
    ih72, .ink 2 ih8, .ink 1 ih8, .ink 1 ih77, .ink 2 ih6, .ink 2 ih7, .ink 1 ih7]]), .calm⟩
def bt46 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt44
  ⟨[1, 1, 1], 0, bs 358 0x2abfefeffaeabfefeffaebbfabbfebaeabfeabfeabfeabfeabfebaaffaeabfebaefeffbfbfeaabbfebaeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6, .ink 2
    ih72, .ink 2 ih8, .ink 1 ih8, .ink 1 ih77, .ink 2 ih6, .ink 2 ih7, .ink 1 ih7]]), .calm⟩
def bt47 : B :=
  .run false (bs 82 0x17f555fd57ffd5fd7f555) (bs 93 0xbfaaafebfaaaaafebfafeab) 20 (List.flatten [gs 8, [.ink 2 ih72, .go [] 0]]) (bs 59 0x7ffefeaffbfbfff) (bs 69
    0xf8003ff8ffffe0000) true bt43
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 184 0xaafebfeabfeabfefeffaebaaaeffaebabaabfafffaeaeb, (List.flatten [[.ink 2 ih72], gs 4, [.ink 2 ih8], gs 5, [.ink 1 ih14], gs 3, [.go [1] 0],
    gs 4, [.ink 2 ih7], gs 5, [.go [1] 0, .ink 2 ih2], gs 5, [.ink 1 ih8], gs 8, [.ink 1 ih43], gs 4, [.ink 1 ih5], gs 3, [.go [1] 0], gs 5, [.ink 2 ih7], gs 6, [.go [0]
    2, .ink 1 ih7], gs 3, [.go [1] 2, .go [] 0, .go [] 1, .ink 2 ih60], gs 3]), (.conv [1] (bs 36 0xffffefeff) (bs 30 0x1f01ffc0) 2 (bs 46 0x3faeffbfbfeb) 30
    (List.flatten [[.ink 2 ih72, .ink 2 ih8, .ink 1 ih14, .ink 2 ih7, .ink 2 ih2, .ink 1 ih8, .ink 1 ih43, .ink 1 ih5, .ink 2 ih7, .ink 1 ih7, .ink 2 ih60], gs 3, [.ink 1
    ih24], gs 6, [.ink 2 ih2], gs 4, [.ink 1 ih5], gs 8]) 5 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 208
    0xababababababababababababababababababababababfebaaaab))⟩
def bt48 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt47
  ⟨[1, 1, 1], 0, bs 624
    0xaafebfebbfbfebaeaababbfefeffaefeffaaaeffaebaaffbfbfebaaffbfbfebaeabfaffaefeffbfbfefefebfebaaffaefeffaebaaffbfbfebaeabfeabfebaaffaebbfbfefeffaaaeffaebbfafeab,
    (List.flatten [gs 3, [.go [1, 1] 0, .ink 2 ih3, .ink 2 ih72, .ink 2 ih8, .ink 1 ih14, .ink 2 ih7, .ink 2 ih2, .ink 1 ih8, .ink 1 ih43, .ink 1 ih5, .ink 2 ih7, .ink 1
    ih7, .ink 2 ih60, .ink 1 ih24, .ink 2 ih2, .ink 1 ih5]]), .calm⟩
def bt49 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt47
  ⟨[1, 1, 1], 0, bs 622
    0x2abfaffaefeffaebaaaeaeffbfbfebbfbfeaabbfebaeabfefeffaeabfefeffaebaafebfebbfbfefeffbfbfaffaeabfebbfbfebaeabfefeffaebaaffaaffaeabfebaefeffbfbfeaabbfebaeaafeab,
    (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6, .ink 2 ih72, .ink 2 ih8, .ink 1 ih14, .ink 2 ih7, .ink 2 ih2, .ink 1 ih8, .ink 1 ih43, .ink 1 ih5, .ink 2 ih7, .ink 1
    ih7, .ink 2 ih60, .ink 1 ih24, .ink 2 ih2, .ink 1 ih5]]), .calm⟩
def bt50 : B :=
  .lev false (bs 138 0x155555555d5575fdff555dfd5d557f55555) (bs 149 0xaaaaaaaaeaabafeffaaaefeaeaabfbfaafeab) 20 (List.flatten [gs 6, [.ink 2 ih6], gs 8, [.ink 2 ih7], gs
    10, [.ink 2 ih97], gs 10]) 6 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 71 0x2aaabfaafebfabfeab)
def bt51 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) false bt50
  ⟨[1, 1, 1], 0, bs 192 0xaaaefeababbfefeffaebaaffbfbfebaefeaeffaebbfafeab, (List.flatten [gs 3, [.go [1, 1] 0, .ink 2 ih3, .ink 2 ih6, .ink 2 ih7, .ink 2 ih97]]), .calm⟩
def bt52 : B :=
  .sep false (bs 12 0x555) 20 0 (bs 33 0x3f83e0f8) true bt50
  ⟨[1, 1, 1], 0, bs 190 0x2aabbfaaeaeffbfbfebaeabfefeffaebbfabbfebaeaafeab, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih6, .ink 2 ih6, .ink 2 ih7, .ink 2 ih97]]), .calm⟩
def bt53 : B :=
  .lev false (bs 114 0x17f57f5fff5fd57ffd57ffd57f555) (bs 125 0x1fafebfbfeaaaebfbfebfbfeabfafeab) 20 (List.flatten [gs 4, [.ink 2 ih3], gs 42]) 22 ⟨bs 90
    0x2abfeabfefeffaaffbfabaa, bs 94 0x2abfeabfefeffaaffbfababf, bs 92 0xaaffaaffbfbfeabfefefeaa, bs 96 0xaaffaaffbfbfeabfefefeabf⟩ (bs 51 0x7ffafffaafeab)
def bt54 : B :=
  .run false (bs 70 0x17f5557f5fd7f55555) (bs 81 0xbfaaabfafebfbfaafeab) 20 (List.flatten [gs 6, [.ink 2 ih6, .go [] 0]]) (bs 73 0x1febfafeabfafefffbf) (bs 83
    0x3e0ffff83efff83e0f800) true bt53
  ⟨[1, 1, 1, 1, 1], 0, bs 114 0x2aabbfebaeaafeabaafeabaafeaeb, (List.flatten [[.ink 2 ih6], gs 5, [.ink 2 ih36], gs 8, [.ink 2 ih46], gs 7, [.go [1] 1], gs 3, [.go [1] 2],
    gs 11, [.go [1] 2]]), (.lev 13 ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩ (bs 56 0xffffebfaafebab))⟩

/-! How the new stocks are used -/

def kd0 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 88 0xfebaaaababbfeabfeabfeb) 9, .run [.go [] 0] 12 (bs 92 0xfebafeaababbfeabfeabfeb) 12, .run [.go [] 0, .ink 1 ih4] 12 (bs 42
    0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run
    [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0]
    12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36
    0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go []
    0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64
    0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb)
    12]
def kd1 : Kind :=
  .slow [.far 0 (bs 55 0x3ef8fe00fff83e) [1] (bs 62 0x2fefffaaeaeffaeb), .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaffaeaaaeaeffaeb) 8, .run [.go [] 0] 12 (bs 102
    0x3faeaaaaeaffaffaaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faeaaafeafeaaffaaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaafeafffaaffaaaeaeffaeb) 12, .run
    [.go [] 0] 12 (bs 114 0x3faeaafeaafeffaaffaaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaafeafefeffaaffaaaeaeffaeb) 12, .run [.go [] 0, .ink 2 ih11] 12 (bs 44
    0xfebabfaaaab) 12, .run [.go [] 0] 12 (bs 48 0xfebabfaaafeb) 12, .run [.go [] 0] 12 (bs 52 0xfebabfbfaaaeb) 12, .run [.go [] 0] 12 (bs 56 0xfebabfbfabfaeb) 12, .run
    [.go [] 0, .lev 3 mh0] 12 (bs 28 0xfffaaab) 12, .run [.go [] 0] 12 (bs 32 0xfffaafeb) 12, .run [.go [] 0] 12 (bs 60 0xfebaaaababaaaeb) 9, .run [.go [] 0] 12 (bs 64
    0xfebaaaabababfaeb) 12, .run [.go [] 0] 12 (bs 68 0xfebaaaabbfaaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xfebaaaabbfaafebaeb) 12, .run [.go [] 0] 12 (bs 76
    0xfebafeaababaaaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebafeaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebafeaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 88
    0xfebafeaabbfaafebaebaeb) 12, .run [.go [] 0, .lev 6 mh5] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50
    0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb)
    12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go []
    0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44
    0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run
    [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go
    [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd2 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 166 0x3faeffaaaffaeffabfaaafebbfaaefeababfaebaeb) 12, .run [.go [] 0] 12 (bs 170 0x3faeffaaaffaeffabfaaafebbfaaefebfaaabaebaeb) 12, .run
    [.go [] 0] 12 (bs 174 0x3faeffaaaffaeffabfaaafebbfaaefebfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 178 0x3faeffaaaffaeffabfbfafeffbfaaefeabaaaebaebaeb) 12, .run [.go []
    0] 12 (bs 182 0x3faeffaaaffaeffabfbfafeffbfaaefeababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 186 0x3faeffaaaffaeffabfbfafeffbfaaefebfaaabaebaebaeb) 12, .run [.go [] 0]
    12 (bs 190 0x3faeffaaaffaeffabfbfafeffbfaaefebfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194 0x3faeffaaaffaeffbfbfbfaaebfbfaaefeabaaaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 198 0x3faeffaaaffaeffbfbfbfaaebfbfaaefeababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 202 0x3faeffaaaffaeffbfbfbfaaebfbfaaefebfaaabaebaebaebaeb) 12, .run [.go
    [] 0] 12 (bs 206 0x3faeffaaaffaeffbfbfbfaaebfbfaaefebfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 210 0x3faeffaaaffaeffbfbfbfaaffbfbfaaefeabaaaebaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 214 0x3faeffaaaffaeffbfbfbfaaffbfbfaaefeababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 218
    0x3faeffaaaffaeffbfbfbfaaffbfbfaaefebfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 222 0x3faeffaaaffaeffbfbfbfaaffbfbfaaefebfaafebaebaebaebaebaeb) 12, .run [.go []
    0, .lev 12 mh6] 12 (bs 86 0x3faeffbfaaffaebfabbfab) 12, .run [.go [] 0] 12 (bs 90 0x3faeffbfaaffaebfabbffeb) 12, .run [.go [] 0] 12 (bs 94 0x3faeffbfaaffaffbffebbfeb)
    12, .run [.go [] 0] 12 (bs 114 0x2feaaffaebffffbfaefeaebabbfeb) 10, .run [.go [] 0] 12 (bs 118 0x2feaaffaffaaabfabaeaaaffabbfeb) 12, .run [.go [] 0] 12 (bs 122
    0x2feaaffaffaaabfabaeaafebfabbfeb) 12, .run [.go [] 0] 12 (bs 126 0x2feaaffaffaaabfabaeaafffbfabbfeb) 12, .run [.go [] 0] 12 (bs 130
    0x2feaaffaffaaabfabaffafeffbfabbfeb) 12, .run [.go [] 0] 12 (bs 134 0x2feaaffaffaaabfabafffefeffbfabbfeb) 12, .run [.go [] 0, .ink 1 ih0] 12 (bs 88
    0xbffebfabfabfbfabaeffab) 12, .run [.go [] 0] 12 (bs 92 0xbffebfabfabfbfabaefffeb) 12, .run [.go [] 0] 12 (bs 96 0xbffebfbfaaafffaaeabfeaeb) 12, .run [.go [] 0] 12
    (bs 100 0xbffebfbfaaafffaaeabfffaeb) 12, .run [.go [] 0] 12 (bs 104 0xbffebfbfaafeabfabfeababaeb) 12, .run [.go [] 0] 12 (bs 108 0xbffebfbfaafeabfabfeabfebaeb) 12,
    .run [.go [] 0] 12 (bs 112 0xbffebfbfaafebfaaabfeabfebaeb) 12, .run [.go [] 0] 12 (bs 116 0xbffebfbfaafebfafeabfeabfebaeb) 12, .run [.go [] 0, .ink 3 ih14] 12 (bs 70
    0x2ffffefeaeabfafeab) 12, .run [.go [] 0] 12 (bs 74 0x2ffffefeaeabfafefeb) 12, .run [.go [] 0] 12 (bs 78 0x2ffffefeaeabffefeaeb) 12, .run [.go [] 0] 12 (bs 82
    0x2ffffefeaeabffefffaeb) 12, .run [.go [] 0, .ink 2 ih3] 12 (bs 50 0x2ffffeffffeab) 12, .run [.go [] 0] 12 (bs 54 0x2ffffeffffefeb) 12, .far 0 (bs 47 0x3e0fffffe000)
    [4] (bs 78 0x2fffaaffaeaeaaafeaeb), .run [.go [] 0] 12 (bs 82 0x2fffaaffaeaeaaafffaeb) 12, .run [.go [] 0] 12 (bs 86 0x2fffaaffaeaebfafeffaeb) 12, .run [.go [] 0] 12
    (bs 90 0x2fffaaffaeaebffefeffaeb) 12, .run [.go [] 0] 12 (bs 94 0x2fffaaffafffffbfefeffaeb) 12, .run [.go [] 0] 12 (bs 98 0x2fffaafffeaaabfbfefeffaeb) 12, .run [.go
    [] 0] 12 (bs 102 0x2fffaafffeaabfbfbfefeffaeb) 12, .run [.go [] 0, .ink 2 ih12] 12 (bs 58 0x2fffaafffefeaab) 12, .run [.go [] 0] 12 (bs 62 0x2fffaafffefeafeb) 12,
    .far 0 (bs 55 0x3effffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaaaaeb), .run [.go [] 0] 12 (bs 98 0x3faeaaaaffaeaaaeaeaabfaeb) 12, .run [.go [] 0] 12 (bs 102
    0x3faeaaaaffaeaaaeaefeaabaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaefeafebaeb) 12, .run [.go [] 0, .lev 4 mh0] 12 (bs 72 0xfebaaaabfebaaabfeb) 12, .run
    [.go [] 0] 12 (bs 76 0xfebaaaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 58 0x3faeabfaafffeab) 12, .run [.go [] 0] 12 (bs 62 0x3faeabfaafffefeb) 12, .run
    [.go [] 0] 12 (bs 66 0x3faeabfafeaafeaeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeabfafeaafffaeb) 12, .run [.go [] 0] 12 (bs 74 0x3faeabfafffafeffaeb) 12, .run [.go [] 0]
    12 (bs 78 0x3faeabfaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 68 0xbffeabfebfefeffab) 10, .run [.go [] 0] 12 (bs 72 0xbffeabfebfefefffeb) 12, .far 0 (bs 65
    0xf8003ff80f8fff80) [2] (bs 80 0xfebbfebfabfafffaeaeb), .run [.go [] 0] 12 (bs 84 0xfebbfebfabfafffaffaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebbfffafebfbfeaaffaeb) 12,
    .run [.go [] 0] 12 (bs 92 0xfebbfffafebfbfffaaffaeb) 12, .run [.go [] 0, .ink 2 ih8] 12 (bs 68 0xfebbffffeabffebab) 12, .run [.go [] 0] 12 (bs 72
    0xfebbffffeabffebfeb) 12, .run [.go [] 0] 12 (bs 116 0xbfaabfffaaabfeabfebaaabaabfeb) 7, .run [.go [] 0] 12 (bs 120 0xbfaabfffaaabfeabfebaaabfeabfeb) 12, .run [.go []
    0] 12 (bs 124 0xbfaabfffaaabfeabfebafeabfeabfeb) 12, .run [.go [] 0, .ink 1 ih14] 12 (bs 90 0x2feaafffebfaaffaafffeab) 12, .run [.go [] 0] 12 (bs 94
    0x2feaafffebfaaffaafffefeb) 12, .run [.go [] 0] 12 (bs 98 0x2feaafffebfaaffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 102 0x2feaafffebfaaffafeaafffaeb) 12, .run [.go []
    0] 12 (bs 106 0x2feaafffebfaaffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 110 0x2feaafffebfaaffaffffefeffaeb) 12, .far 0 (bs 103 0x3ef80ffe0000f8fff83efe0f80) [4] (bs
    134 0x2feaaffaeaaaefeabfeaabfaeaefeffaeb), .run [.go [] 0, .ink 2 ih2] 12 (bs 108 0xbfaabfebaaabbfaaffaaafebfeb) 12, .run [.go [] 0] 12 (bs 112
    0xbfaabfebaaabbfaaffbfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 84 0xbfaabfebaaabbfafebfab) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfebaaabbfafebffeb) 12, .run
    [.go [] 0] 12 (bs 92 0xbfaabfebfeaabbfafffbfeb) 12, .run [.go [] 0] 12 (bs 96 0xbfaabfebfeaabbffeabfbfeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaabfebfeaabbffebfbfbfeb)
    12, .run [.go [] 0, .ink 1 ih2] 12 (bs 80 0xbffebfabfaaaaaebaaab) 12, .run [.go [] 0] 12 (bs 84 0xbffebfabfaaaaaebaafeb) 12, .run [.go [] 0] 12 (bs 88
    0xbffebfabfaaabfaebaaaeb) 12, .run [.go [] 0] 12 (bs 92 0xbffebfabfaaabfaebabfaeb) 12, .run [.go [] 0] 12 (bs 96 0xbffebfabfaaabfaffaaabaeb) 12, .run [.go [] 0] 12
    (bs 100 0xbffebfabfaaabfaffaafebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbffebfabfafeabfaffaaaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xbffebfabfafeabfaffabfaebaeb) 12,
    .run [.go [] 0] 12 (bs 112 0xbffebfabfafeabffeaaaabaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xbffebfabfafeabffeaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xbffebfabfafeabffebfaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xbffebfabfafeabffebfabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xbffebfabfafeabffffaaaabaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xbffebfabfafeabffffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xbffebfabfafeabffffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xbffebfabfafeabffffbfabfaebaebaebaeb) 12, .run [.go [] 0, .lev 9 mh0] 12 (bs 76 0xbffffaaabfbffefebab) 12, .run [.go [] 0] 12 (bs 80 0xbffffaaabfbffefebfeb) 12,
    .run [.go [] 0] 12 (bs 84 0xbffffafeaabaafefebfeb) 12, .run [.go [] 0] 12 (bs 88 0xbffffafeaabafefefebfeb) 12, .run [.go [] 0, .ink 1 ih15] 12 (bs 58
    0x2ffffebfabffeab) 12, .run [.go [] 0] 12 (bs 62 0x2ffffebfabffefeb) 12, .run [.go [] 0] 12 (bs 66 0x2ffffebfbfaafeaeb) 12, .run [.go [] 0] 12 (bs 70
    0x2ffffebfbfaafffaeb) 12, .run [.go [] 0] 12 (bs 74 0x2ffffffbfabafeffaeb) 12, .run [.go [] 0] 12 (bs 78 0x2ffffffbfabfefeffaeb) 12, .far 0 (bs 71
    0x3ef80ffe3ffff80000) [4, 2] (bs 106 0x3faeffaaffaeffaaabfefeffaeb), .run [.go [] 0] 12 (bs 110 0x3faeffaaffaeffafeabfefeffaeb) 12, .run [.go [] 0, .ink 2 ih7] 12 (bs
    92 0xfebafeaabfebaaabfebaaab) 9, .run [.go [] 0] 12 (bs 96 0xfebafeaabfebaaabfebaafeb) 12, .run [.go [] 0] 12 (bs 100 0xfebafeaabfebafeabfebaaaeb) 12, .run [.go [] 0]
    12 (bs 104 0xfebafeaabfebafeabfebabfaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebafeaabfebafeabfffaaabaeb) 12, .run [.go [] 0] 12 (bs 112 0xfebafeaabfebafeabfffaafebaeb)
    12, .run [.go [] 0] 12 (bs 116 0xfebafefeabfffbffeababaaaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebafefeabfffbffeabababfaebaeb) 12, .run [.go [] 0] 12 (bs 124
    0xfebafefeabfffbffeabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafefeabfffbffeabbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafefebffeafebaaababaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafefebffeafebaaabababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafefebffeafebaaabbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xfebafefebffeafebaaabbfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfebafefebffeafebfeaababaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebafefebffeafebfeaabababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xfebafefebffeafebfeaabbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebafefebffeafebfeaabbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164
    0xfebafefffaaaaafebfeaababaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168 0xfebafefffaaaaafebfeaabababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172
    0xfebafefffaaaaafebfeaabbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176 0xfebafefffaaaaafebfeaabbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xfebafefffaabfaafebfeaababaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184 0xfebafefffaabfaafebfeaabababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xfebafefffaabfaafebfeaabbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xfebafefffaabfaafebfeaabbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 mh7]
    12 (bs 56 0xfebafeffffeaab) 12, .run [.go [] 0] 12 (bs 60 0xfebafeffffeafeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfffaaeaaaaaaaeb) 10, .run [.go [] 0] 12 (bs 84
    0xbfaabfffaaeaaaaabfaeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfffaaeaaafeaabaeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfffaaeaaafeafebaeb) 12, .run [.go [] 0] 12 (bs
    96 0xbfaabfffaaeaafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaabfffaaeaafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbfaabfffaaeaafefeaabaebaeb) 12, .run [.go
    [] 0] 12 (bs 108 0xbfaabfffaaeaafefeafebaebaeb) 12, .run [.go [] 0, .lev 6 mh0] 12 (bs 62 0x2feaafffeabfeaab) 12, .run [.go [] 0] 12 (bs 66 0x2feaafffeabfeafeb) 12,
    .run [.go [] 0] 12 (bs 70 0x2feaafffebfaaaaaeb) 12, .run [.go [] 0] 12 (bs 74 0x2feaafffebfaaabfaeb) 12, .run [.go [] 0] 12 (bs 78 0x2feaafffebfafeaabaeb) 12, .run
    [.go [] 0] 12 (bs 82 0x2feaafffebfafeafebaeb) 12, .run [.go [] 0] 12 (bs 86 0x2feaafffebffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 90 0x2feaafffebffeaabfaebaeb) 12,
    .run [.go [] 0] 12 (bs 94 0x2feaafffebffefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 98 0x2feaafffebffefeafebaebaeb) 12, .far 0 (bs 91 0x3efbefbeffffe003efe0f80) [4] (bs
    122 0x2feaaffaeaaaefffbfeaaaaebaebaeb), .run [.go [] 0] 12 (bs 126 0x2feaaffaeaaaefffbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x2feaaffaeaaaefffbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x2feaaffaeaaaefffbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x2feaaffaeabfaeabfbfeaaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x2feaaffaeabfaeabfbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x2feaaffaeabfaeabfbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x2feaaffaeabfaeabfbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x2feaaffaeabfaebfbfbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x2feaaffaeabfaebfbfbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x2feaaffaeabfaebfbfbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 166 0x2feaaffaeabfaebfbfbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 mh8] 12 (bs 66
    0x2fffaaffaeaabfeab) 12, .run [.go [] 0] 12 (bs 70 0x2fffaaffaeaabfefeb) 12, .run [.go [] 0] 12 (bs 74 0x2fffaaffaeabfafeaeb) 12, .run [.go [] 0] 12 (bs 78
    0x2fffaaffaeabfafffaeb) 12, .far 0 (bs 71 0x3ef800fbffef8fff80) [2] (bs 86 0x3faeffaaffaeabffeffaeb), .run [.go [] 0] 12 (bs 90 0x3faeffaaffaebfaafeffaeb) 12, .run
    [.go [] 0] 12 (bs 94 0x3faeffaaffaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 92 0xfebaaaababbfeabfffafeab) 9, .run [.go [] 0] 12 (bs 96
    0xfebaaaababbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 100 0xfebaaaababbfeabffffefeaeb) 12, .run [.go [] 0] 12 (bs 104 0xfebaaaababbfeabffffefffaeb) 12, .run [.go []
    0] 12 (bs 108 0xfebaaaababbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ih3] 12 (bs 76 0xfebaaaababbfffaaaab) 12, .run [.go [] 0] 12 (bs 80 0xfebaaaababbfffaaafeb)
    12, .run [.go [] 0] 12 (bs 84 0xfebaaaababbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaababbfffbfabfaeb) 12, .run [.go [] 0, .lev 3 mh0] 12 (bs 60
    0xfebafefeabfebab) 12, .run [.go [] 0] 12 (bs 64 0xfebafefeabfebfeb) 12, .run [.go [] 0] 12 (bs 68 0xfebfefeaebfaabfeb) 12, .run [.go [] 0] 12 (bs 72
    0xfebfefeaebffeabfeb) 12, .run [.go [] 0] 12 (bs 76 0xfebfeffffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbfabfaabfeaaaabfbfeabfeb) 10, .run [.go [] 0] 12 (bs 100
    0xbfabfaabfeaaabfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 64 0xbfabfaabfeafeaab) 12, .run [.go [] 0] 12 (bs 68 0xbfabfaabfeafeafeb) 12, .run [.go [] 0] 12
    (bs 72 0xbfabfaabfefeaaaaeb) 12, .run [.go [] 0] 12 (bs 76 0xbfabfaabfefeaabfaeb) 12, .run [.go [] 0] 12 (bs 80 0xbfabfaabfefefeaabaeb) 12, .run [.go [] 0] 12 (bs 84
    0xbfabfaabfefefeafebaeb) 12, .run [.go [] 0, .lev 4 mh0] 12 (bs 50 0x2feafeafebfab) 12, .run [.go [] 0] 12 (bs 54 0x2feafeafebffeb) 12, .run [.go [] 0] 12 (bs 58
    0x2fefeaaafffbfeb) 12, .run [.go [] 0] 12 (bs 62 0x2fefeaafeabfbfeb) 12, .run [.go [] 0] 12 (bs 66 0x2fefeaafebfbfbfeb) 12, .run [.go [] 0, .ink 1 ih2] 12 (bs 46
    0x2fefffaafeab) 12, .run [.go [] 0] 12 (bs 50 0x2fefffaafefeb) 12, .run [.go [] 0] 12 (bs 54 0x2fefffafefeaeb) 12, .run [.go [] 0] 12 (bs 58 0x2fefffafefffaeb) 12,
    .far 0 (bs 51 0x3ef8fe0fffffe) [0] (bs 50 0x2aaafeaeffaeb), .run [.go [] 0] 12 (bs 54 0x2aafefeaeffaeb) 12, .run [.go [] 0, .ink 2 ih6] 12 (bs 20 0xfeaab) 12, .run
    [.go [] 0] 12 (bs 24 0xfeafeb) 12, .run [.go [] 0] 12 (bs 36 0xbfaaaaaeb) 11, .run [.go [] 0] 12 (bs 40 0xbfaaabfaeb) 12, .run [.go [] 0] 12 (bs 44 0xbfafeaabaeb) 12,
    .run [.go [] 0] 12 (bs 48 0xbfafeafebaeb) 12, .run [.go [] 0] 12 (bs 52 0xbffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 56 0xbffeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 60
    0xbffefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbffefeafebaebaeb) 12, .far 0 (bs 57 0xfbefbefbffff80) [2] (bs 72 0xfebbfeaaaaebaebaeb), .run [.go [] 0] 12 (bs 76
    0xfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebaaaababbfeaaaaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafeaababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafeaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 mh9] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12
    (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd3 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 104 0xbfaabfebbfbfbfeaabababbfeb) 12, .far 0 (bs 97 0xf8fefefefff80ffefefe0f80) [4] (bs 128 0xbfaabfebaaabababbfbfeaabababbfeb), .run [.go
    [] 0, .ink 1 ih16] 12 (bs 68 0xbfaabfebaaababfeb) 12, .run [.go [] 0] 12 (bs 72 0xbfaabfebaabfaabfeb) 12, .run [.go [] 0] 12 (bs 76 0xbfaabfebaabffeabfeb) 12, .run
    [.go [] 0] 12 (bs 80 0xbfaabfebfebfbfeabfeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebfffbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 48 0xbffffaaaabab) 12,
    .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12, .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12, .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb), .run
    [.go [] 0, .ink 1 ih8] 12 (bs 62 0x2fffaaffaeaeafeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12, .run [.go [] 0] 12 (bs 70 0x2fffaaffaefeabfaeb) 12, .far 0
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
    [] 0, .lev 17 mh10] 12 (bs 56 0xbffeabfffafeab) 12]
def kd4 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 96 0xbfaaeabfbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaaeabfbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 104
    0xbfaaeabfbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xbfaaebfbfbfeaaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xbfaaebfbfbfeaabfaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 116 0xbfaaebfbfbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xbfaaebfbfbfefeafebaebaebaebaeb) 12, .run [.go [] 0, .lev 10 mh8] 12 (bs 32
    0xbfbffeab) 12, .run [.go [] 0] 12 (bs 36 0xbfbffefeb) 12, .far 0 (bs 29 0xf83fffe) [0] (bs 28 0xaafeaeb), .run [.go [] 0] 12 (bs 32 0xaafffaeb) 12, .run [.go [] 0]
    12 (bs 44 0xfebafeffaeb) 11, .run [.go [] 0] 12 (bs 48 0xfebfefeffaeb) 12, .run [.go [] 0] 12 (bs 68 0xbfabfaabfefeffaeb) 10, .run [.go [] 0] 12 (bs 72
    0xbfabffeabfefeffaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaabfbfeabfefeffaeb) 11, .run [.go [] 0] 12 (bs 88 0xfebabfbfbfeabfefeffaeb) 12, .run [.go [] 0, .ink 2 ih17]
    12 (bs 28 0xfffaaab) 12, .run [.go [] 0] 12 (bs 32 0xfffaafeb) 12, .run [.go [] 0] 12 (bs 60 0xfebaaaababaaaeb) 9, .run [.go [] 0] 12 (bs 64 0xfebaaaabababfaeb) 12,
    .run [.go [] 0] 12 (bs 68 0xfebaaaabbfaaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xfebaaaabbfaafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebafeaababaaaebaeb) 12, .run [.go
    [] 0] 12 (bs 80 0xfebafeaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebafeaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebafeaabbfaafebaebaeb) 12, .run [.go
    [] 0, .lev 6 mh5] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54
    0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44
    0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run
    [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48
    0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
    .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go []
    0] 12 (bs 36 0xbffeabfeb) 12]
def kd5 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 74 0x3faeaaaaeaeffbfbfeb) 9, .run [.go [] 0] 12 (bs 78 0x3faebfaaaeaeffbfbfeb) 12, .run [.go [] 0, .ink 1 ih24] 12 (bs 42 0x2feaafffeab) 10,
    .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58
    0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48
    0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab)
    11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52
    0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb)
    12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd6 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 44 0xaaaeafebaeb) 12, .run [.go [] 0] 12 (bs 48 0xaafeaaaebaeb) 12, .run [.go [] 0] 12 (bs 52 0xaafeabfaebaeb) 12, .run [.go [] 0, .lev 5
    mh13] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd7 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 70 0x3faeabffefffeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 68 0xbfaabfffaaeafebab) 10, .run [.go [] 0] 12 (bs 72 0xbfaabfffaaeafebfeb)
    12, .run [.go [] 0] 12 (bs 76 0xbfaabfffafeaafebfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfffafffaafebfeb) 12, .far 0 (bs 73 0xf80fbffe003efe0f80) [4] (bs 104
    0xbfaabfebaaabbffeffaafebfeb), .run [.go [] 0] 12 (bs 108 0xbfaabfebaafebaafeffaafebfeb) 12, .run [.go [] 0] 12 (bs 112 0xbfaabfebaafebafefeffaafebfeb) 12, .run [.go
    [] 0, .ink 1 ih30] 12 (bs 66 0x2fffaaffaeaabfeab) 12, .run [.go [] 0] 12 (bs 70 0x2fffaaffaeaabfefeb) 12, .run [.go [] 0] 12 (bs 74 0x2fffaaffaeabfafeaeb) 12, .run
    [.go [] 0] 12 (bs 78 0x2fffaaffaeabfafffaeb) 12, .far 0 (bs 71 0x3ef800fbffef8fff80) [2] (bs 86 0x3faeffaaffaeabffeffaeb), .run [.go [] 0] 12 (bs 90
    0x3faeffaaffaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 94 0x3faeffaaffaebfafefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 92 0xfebaaaababbfeabfffafeab) 9, .run [.go
    [] 0] 12 (bs 96 0xfebaaaababbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 100 0xfebaaaababbfeabffffefeaeb) 12, .run [.go [] 0] 12 (bs 104 0xfebaaaababbfeabffffefffaeb)
    12, .run [.go [] 0] 12 (bs 108 0xfebaaaababbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ih3] 12 (bs 76 0xfebaaaababbfffaaaab) 12, .run [.go [] 0] 12 (bs 80
    0xfebaaaababbfffaaafeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaaaababbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaababbfffbfabfaeb) 12, .run [.go [] 0, .lev 3 mh0]
    12 (bs 60 0xfebafefeabfebab) 12, .run [.go [] 0] 12 (bs 64 0xfebafefeabfebfeb) 12, .run [.go [] 0] 12 (bs 68 0xfebfefeaebfaabfeb) 12, .run [.go [] 0] 12 (bs 72
    0xfebfefeaebffeabfeb) 12, .run [.go [] 0] 12 (bs 76 0xfebfeffffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbfabfaabfeaaaabfbfeabfeb) 10, .run [.go [] 0] 12 (bs 100
    0xbfabfaabfeaaabfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 64 0xbfabfaabfeafeaab) 12, .run [.go [] 0] 12 (bs 68 0xbfabfaabfeafeafeb) 12, .run [.go [] 0] 12
    (bs 72 0xbfabfaabfefeaaaaeb) 12, .run [.go [] 0] 12 (bs 76 0xbfabfaabfefeaabfaeb) 12, .run [.go [] 0] 12 (bs 80 0xbfabfaabfefefeaabaeb) 12, .run [.go [] 0] 12 (bs 84
    0xbfabfaabfefefeafebaeb) 12, .run [.go [] 0, .lev 4 mh0] 12 (bs 50 0x2feafeafebfab) 12, .run [.go [] 0] 12 (bs 54 0x2feafeafebffeb) 12, .run [.go [] 0] 12 (bs 58
    0x2fefeaaafffbfeb) 12, .run [.go [] 0] 12 (bs 62 0x2fefeaafeabfbfeb) 12, .run [.go [] 0] 12 (bs 66 0x2fefeaafebfbfbfeb) 12, .run [.go [] 0, .ink 1 ih2] 12 (bs 46
    0x2fefffaafeab) 12, .run [.go [] 0] 12 (bs 50 0x2fefffaafefeb) 12, .run [.go [] 0] 12 (bs 54 0x2fefffafefeaeb) 12, .run [.go [] 0] 12 (bs 58 0x2fefffafefffaeb) 12,
    .far 0 (bs 51 0x3ef8fe0fffffe) [0] (bs 50 0x2aaafeaeffaeb), .run [.go [] 0] 12 (bs 54 0x2aafefeaeffaeb) 12, .run [.go [] 0, .ink 2 ih6] 12 (bs 20 0xfeaab) 12, .run
    [.go [] 0] 12 (bs 24 0xfeafeb) 12, .run [.go [] 0] 12 (bs 36 0xbfaaaaaeb) 11, .run [.go [] 0] 12 (bs 40 0xbfaaabfaeb) 12, .run [.go [] 0] 12 (bs 44 0xbfafeaabaeb) 12,
    .run [.go [] 0] 12 (bs 48 0xbfafeafebaeb) 12, .run [.go [] 0] 12 (bs 52 0xbffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 56 0xbffeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 60
    0xbffefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbffefeafebaebaeb) 12, .far 0 (bs 57 0xfbefbefbffff80) [2] (bs 72 0xfebbfeaaaaebaebaeb), .run [.go [] 0] 12 (bs 76
    0xfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebaaaababbfeaaaaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfebafeaababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafeaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 mh9] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12
    (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd8 : Kind :=
  .slow [.run [.go [] 0, .ink 1 ih10] 12 (bs 44 0xaabfaaeafeb) 12, .run [.go [] 0] 12 (bs 48 0xaabfafeaaaeb) 12, .run [.go [] 0] 12 (bs 52 0xaabfafeabfaeb) 12, .run [.go []
    0] 12 (bs 56 0xfeabfaaeaabaeb) 12, .run [.go [] 0] 12 (bs 60 0xfeabfaaeafebaeb) 12, .run [.go [] 0] 12 (bs 64 0xfeabfafeaaaebaeb) 12, .run [.go [] 0] 12 (bs 68
    0xfeabfafeabfaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfeabfaaeaabaebaeb) 10, .run [.go [] 0] 12 (bs 92 0xbfaabfeabfaaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 96
    0xbfaabfeabfafeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaabfeabfafeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbffeabfeabfaaeaabaebaebaeb) 12, .run [.go []
    0] 12 (bs 108 0xbffeabfeabfaaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xbffeabfeabfafeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 116
    0xbffeabfeabfafeabfaebaebaebaeb) 12, .far 0 (bs 109 0xfbefbefbefbefff83efff8fff80) [2] (bs 124 0xfebbfeabfeabfaaeaabaebaebaebaeb), .run [.go [] 0] 12 (bs 128
    0xfebbfeabfeabfaaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132 0xfebbfeabfeabfafeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136
    0xfebbfeabfeabfafeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164 0xfebaaaababbfeabfeabfaaeaabaebaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 168
    0xfebaaaababbfeabfeabfaaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172 0xfebaaaababbfeabfeabfafeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176
    0xfebaaaababbfeabfeabfafeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180 0xfebafeaababbfeabfeabfaaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184
    0xfebafeaababbfeabfeabfaaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188 0xfebafeaababbfeabfeabfafeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192
    0xfebafeaababbfeabfeabfafeabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 15 mh17] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run
    [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd9 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 48 0xaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaebaebaeb) 12, .run [.go [] 0, .lev 7
    mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd10 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 102 0x3faeaaaaffaeaaaefeababfaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaefebfaaabaeb) 12, .run [.go [] 0] 12 (bs 110
    0x3faeaaaaffaeaaaefebfaafebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaffaaaefeabaaaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaefeababfaebaeb) 12,
    .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaefebfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaefebfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x3faeabfafeaaffaaaefeabaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaefeababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x3faeabfafeaaffaaaefebfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffaaaefebfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x3faeabfafffaaffaaaefeabaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaefeababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x3faeabfafffaaffaaaefebfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffaaaefebfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 178
    0x2feaaffaeabffeffaaffaaaefeabaaaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaefeababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 186
    0x2feaaffaeabffeffaaffaaaefebfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffaaaefebfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194
    0x2feaaffaebfaafeffaaffaaaefeabaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaefeababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    202 0x2feaaffaebfaafeffaaffaaaefebfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffaaaefebfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 210 0x2feaaffaebfafefeffaaffaaaefeabaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaefeababfaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaefebfaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 222
    0x2feaaffaebfafefeffaaffaaaefebfaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 16 mh21] 12 (bs 56 0xbffeabfffafeab) 12]
def kd11 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 272 0xbfbfaeaaffaaffaaffbfabbfaffaaaeafebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 276
    0xbfbfaeaaffaaffaaffbfabbfaffaafeaaaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 280
    0xbfbfaeaaffaaffaaffbfabbfaffaafeabfaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 25 mh22] 12 ([]) 12, .run [.go [] 0] 12 (bs 12 0xfeb) 11, .run [.go
    [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd12 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 126 0x2feaaffaeaaaeabfaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 130 0x2feaaffaeaaaeabfaaefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 134
    0x2feaaffaeaaaeabfaaefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 mh0] 12 (bs 76 0xbfaabfebaaabaafefeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaaabafefeaeb) 12, .run
    [.go [] 0] 12 (bs 84 0xbfaabfebaaabafefffaeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfebaabfafeaeffaeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebaabffefeaeffaeb) 12,
    .run [.go [] 0] 12 (bs 96 0xbfaabfebfebfbfefeaeffaeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaabfebfffbfbfefeaeffaeb) 12, .run [.go [] 0, .ink 2 ih0] 12 (bs 48
    0xbffffaaaabab) 12, .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12, .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12, .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80
    0xbffeabfebabaaaeabfeb), .run [.go [] 0, .ink 1 ih8] 12 (bs 62 0x2fffaaffaeaeafeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12, .run [.go [] 0] 12 (bs 70
    0x2fffaaffaefeabfaeb) 12, .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb), .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12,
    .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaeaaaeaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaeaaaeaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 118
    0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaeaefeaaaebaebaeb)
    12, .run [.go [] 0] 12 (bs 130 0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaeaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs
    138 0x3faeabfafeaaffaaaeaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffaaaeaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x3faeabfafeaaffaaaeaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaeaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x3faeabfafffaaffaaaeaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffaaaeaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x3faeabfafffaaffaaaeaefeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaeaeaeaabaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 186
    0x2feaaffaeabffeffaaffaaaeaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffaaaeaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194
    0x2feaaffaeabffeffaaffaaaeaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaeaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    202 0x2feaaffaebfaafeffaaffaaaeaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffaaaeaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 210 0x2feaaffaebfaafeffaaffaaaeaefeabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaeaeaeaabaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaeaeaeafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 222
    0x2feaaffaebfafefeffaaffaaaeaefeaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226 0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go
    [] 0, .lev 17 mh10] 12 (bs 56 0xbffeabfffafeab) 12]
def kd13 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 76 0xfebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 112 0xfebaaaababbfeaaaaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xfebaaaababbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xfebafeaababbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xfebafeaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 mh9] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0]
    12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd14 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 30 0x2aabfaeb) 12, .run [.go [] 0] 12 (bs 34 0x2feaabaeb) 12, .run [.go [] 0] 12 (bs 38 0x2feafebaeb) 12, .run [.go [] 0, .lev 4 mh0] 12 (bs
    12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd15 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 100 0xfebbfbffeafebababbfaffaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebaaaabababaaaafeffababbfaffaeb) 9, .run [.go [] 0] 12 (bs 132
    0xfebaaaababababfaaaebfababbfaffaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebaaaababababfaaaffbfababbfaffaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebaaaababababfbfaaffbfababbfaffaeb) 12, .run [.go [] 0, .ink 2 ih34] 12 (bs 72 0xfebaaaabababbfbfab) 12, .run [.go [] 0] 12 (bs 76 0xfebaaaabababbfbffeb) 12, .run
    [.go [] 0] 12 (bs 80 0xfebaabfaaaabababbfeb) 12, .run [.go [] 0] 12 (bs 84 0xfebaabfafeaabababbfeb) 12, .run [.go [] 0, .ink 1 ih35] 12 (bs 42 0x3faffaafeab) 12, .run
    [.go [] 0] 12 (bs 46 0x3faffaafefeb) 12, .run [.go [] 0] 12 (bs 50 0x3faffafefeaeb) 12, .run [.go [] 0] 12 (bs 54 0x3faffafefffaeb) 12, .run [.go [] 0] 12 (bs 58
    0x3ffeaafeaeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x3ffeafefeaeffaeb) 12, .run [.go [] 0, .ink 2 ih6] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40
    0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go
    [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0,
    .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd16 : Kind :=
  .slow [.run [.go [] 0, .ink 1 ih8] 12 (bs 52 0xbfaabfebaafeb) 12, .run [.go [] 0] 12 (bs 56 0xbffeabfebaaaeb) 12, .run [.go [] 0] 12 (bs 60 0xbffeabfebabfaeb) 12, .run
    [.go [] 0] 12 (bs 64 0xbffeabfffaaabaeb) 12, .run [.go [] 0] 12 (bs 68 0xbffeabfffaafebaeb) 12, .far 0 (bs 61 0xfbefbffe00fff80) [5] (bs 100
    0xfebaaaabfebaaababaaaebaeb), .run [.go [] 0] 12 (bs 104 0xfebaaaabfebaaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebaaaabfebaaabbfaaabaebaeb) 12, .run [.go []
    0] 12 (bs 112 0xfebaaaabfebaaabbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebaaaabfebfeaababaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xfebaaaabfebfeaabababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xfebaaaabfebfeaabbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebaaaabfebfeaabbfaafebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xfebaafebfaabfeaababaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebaafebfaabfeaabababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xfebaafebfaabfeaabbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xfebaafebfaabfeaabbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfebaafebffeabfeaababaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebaafebffeabfeaabababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xfebaafebffeabfeaabbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebaafebffeabfeaabbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xbfaabfebaafffbfeabfeaababaaaebaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 184 0xbfaabfebaafffbfeabfeaabababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xbfaabfebaafffbfeabfeaabbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xbfaabfebaafffbfeabfeaabbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196
    0xbfaabfebafeabfbfeabfeaababaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 200 0xbfaabfebafeabfbfeabfeaabababfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    204 0xbfaabfebafeabfbfeabfeaabbfaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 208 0xbfaabfebafeabfbfeabfeaabbfaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 212 0xbfaabfebafebfbfbfeabfeaababaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 216 0xbfaabfebafebfbfbfeabfeaabababfaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 220 0xbfaabfebafebfbfbfeabfeaabbfaaabaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 224
    0xbfaabfebafebfbfbfeabfeaabbfaafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 18 mh25] 12 (bs 56 0xbffeabfffafeab) 12]
def kd17 : Kind :=
  .slow [.run [.go [] 0, .ink 1 ih2] 12 (bs 118 0x3faeaabfaefeaebababbfffaefffeb) 12, .run [.go [] 0] 12 (bs 122 0x3faefeaabaefefefeabaaababbfeaeb) 12, .run [.go [] 0] 12
    (bs 126 0x3faefeaabaefefefeabaaababbfffaeb) 12, .run [.go [] 0] 12 (bs 130 0x3faefeaabaefefefeabfefeabfebabaeb) 12, .run [.go [] 0] 12 (bs 134
    0x3faefeaabaefefefeabfefeabfebfebaeb) 12, .run [.go [] 0] 12 (bs 138 0x3faefeaabaefefefebfafeaebfaabfebaeb) 12, .run [.go [] 0] 12 (bs 142
    0x3faefeaabaefefefebfafeaebffeabfebaeb) 12, .run [.go [] 0] 12 (bs 146 0x3faefeaabaefefefebfaffffffbfeabfebaeb) 12, .run [.go [] 0] 12 (bs 150
    0x3faefeaabaefefefebffeaaaabfbfeabfebaeb) 12, .run [.go [] 0] 12 (bs 154 0x3faefeaabaefefefebffeaaabfbfbfeabfebaeb) 12, .run [.go [] 0, .ink 3 ih10] 12 (bs 106
    0x3faefeaabaefefefebffeafeaab) 12, .run [.go [] 0] 12 (bs 110 0x3faefeaabaefefefebffeafeafeb) 12, .run [.go [] 0] 12 (bs 114 0x3faefeaabaefefefebffefeaaaaeb) 12, .run
    [.go [] 0] 12 (bs 118 0x3faefeaabaefefefebffefeaabfaeb) 12, .run [.go [] 0] 12 (bs 122 0x3faefeaabaefefefebffefefeaabaeb) 12, .run [.go [] 0] 12 (bs 126
    0x3faefeaabaefefefebffefefeafebaeb) 12, .run [.go [] 0, .lev 4 mh0] 12 (bs 92 0xfebbfaaaebbfbfbffeabfab) 12, .run [.go [] 0] 12 (bs 96 0xfebbfaaaebbfbfbffeabffeb) 12,
    .run [.go [] 0] 12 (bs 100 0xfebbfbfafebfababbfebfbfeb) 12, .run [.go [] 0] 12 (bs 104 0xfebbfbfafebfababbfffbfbfeb) 12, .run [.go [] 0, .ink 1 ih2] 12 (bs 100
    0xbfaabfebbfbffeffaaabfebab) 10, .run [.go [] 0] 12 (bs 104 0xbfaabfebbfbffeffaaabfebfeb) 12, .run [.go [] 0] 12 (bs 108 0xbfaabfebbfbffeffafebfaabfeb) 12, .run [.go
    [] 0] 12 (bs 112 0xbfaabfebbfbffeffafebffeabfeb) 12, .far 0 (bs 105 0xf8fff800f83e03fffefefe0f80) [4] (bs 136 0xbfaabfebaaababfebaaaeaafffbfeabfeb), .run [.go [] 0]
    12 (bs 140 0xbfaabfebaaababfebaaaeafeabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 144 0xbfaabfebaaababfebaaaeafebfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 108
    0xbfaabfebaaababfebaafeaafeab) 12, .run [.go [] 0] 12 (bs 112 0xbfaabfebaaababfebaafeaafefeb) 12, .run [.go [] 0] 12 (bs 116 0xbfaabfebaaababfebaafeafefeaeb) 12, .run
    [.go [] 0] 12 (bs 120 0xbfaabfebaaababfebaafeafefffaeb) 12, .run [.go [] 0, .ink 2 ih6] 12 (bs 86 0x2feaaffaeaafeaaffaeaab) 12, .run [.go [] 0] 12 (bs 90
    0x2feaaffaeaafeaaffaeafeb) 12, .run [.go [] 0] 12 (bs 94 0x2feaaffaeaafeaafffeaaaeb) 12, .run [.go [] 0] 12 (bs 98 0x2feaaffaeaafeaafffeabfaeb) 12, .run [.go [] 0] 12
    (bs 102 0x2fffafeafeaaaeaaaeaeaabaeb) 12, .run [.go [] 0] 12 (bs 106 0x2fffafeafeaaaeaaaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 110 0x2fffafeafeaaaeaaaefeaaaebaeb) 12,
    .run [.go [] 0] 12 (bs 114 0x2fffafeafeaaaeaaaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x2fffafeafeaaaffaaaeaeaabaebaeb) 12, .run [.go [] 0] 12 (bs 122
    0x2fffafeafeaaaffaaaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x2fffafeafeaaaffaaaefeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x2fffafeafeaaaffaaaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x2fffafeafebfaaffaaaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x2fffafeafebfaaffaaaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x2fffafeafebfaaffaaaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x2fffafeafebfaaffaaaefeabfaebaebaebaeb) 12, .run [.go [] 0, .lev 9 mh26] 12 (bs 50 0x2ffffeaaafeab) 12, .run [.go [] 0] 12 (bs 54 0x2ffffeaaafefeb) 12, .run [.go []
    0] 12 (bs 58 0x2ffffeaafefeaeb) 12, .run [.go [] 0] 12 (bs 62 0x2ffffeaafefffaeb) 12, .run [.go [] 0] 12 (bs 66 0x2ffffefefeaeffaeb) 12, .run [.go [] 0, .ink 2 ih6]
    12 (bs 40 0xfebaaabfab) 11, .run [.go [] 0] 12 (bs 44 0xfebaaabffeb) 12, .run [.go [] 0] 12 (bs 48 0xfebafebfbfeb) 12, .run [.go [] 0] 12 (bs 52 0xfebafffbfbfeb) 12,
    .run [.go [] 0] 12 (bs 72 0xbfaabffffeffbfbfeb) 10, .run [.go [] 0] 12 (bs 76 0xbfabfaaaafeffbfbfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfabfaaafefeffbfbfeb) 12, .run
    [.go [] 0, .ink 1 ih12] 12 (bs 42 0x2feafefeaab) 12, .run [.go [] 0] 12 (bs 46 0x2feafefeafeb) 12, .run [.go [] 0, .lev 2 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run
    [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd18 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 128 0xfebaaafebbfabaeaffaebfabababbfeb) 12, .run [.go [] 0] 12 (bs 132 0xfebaaafebbfabaeaffaffbfabababbfeb) 12, .run [.go [] 0] 12 (bs 136
    0xfebaaafebbfabfeafeaaffbfabababbfeb) 12, .run [.go [] 0] 12 (bs 140 0xfebaaafebbfabfeafffaaffbfabababbfeb) 12, .run [.go [] 0] 12 (bs 144
    0xfebaaafebbfbfaaafeffaaffbfabababbfeb) 12, .run [.go [] 0] 12 (bs 148 0xfebaaafebbfbfaafefeffaaffbfabababbfeb) 12, .run [.go [] 0, .ink 1 ih45, .lev 1 mh4] 12 (bs 40
    0xfebbfaaaeb) 12, .run [.go [] 0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3 mh0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd19 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 152 0xbffeabfebabbfbfeaabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156 0xbffeabfebabbfbfefeaabaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 160 0xbffeabfebabbfbfefeafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 mh8] 12 (bs 48 0xbffeabfebfeb) 12, .far 0 (bs 41 0xf80f8fff80) [2] (bs 56
    0xfebbfebfaabfeb), .run [.go [] 0] 12 (bs 60 0xfebbfebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaabfebabfbfeabfeb) 9, .run [.go [] 0] 12 (bs 92
    0xfebaaaabfebbfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 72 0xbfaabfebaafeababab) 10, .run [.go [] 0] 12 (bs 76 0xbfaabfebaafeababfeb) 12, .run [.go [] 0]
    12 (bs 80 0xbfaabfebaafebfaabfeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebaafebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfebaafffbfeabfeb) 12, .run [.go [] 0]
    12 (bs 92 0xbffeabfebafeabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbffeabfebafebfbfbfeabfeb) 12, .far 0 (bs 89 0xf8fff80ffe0f83ef8fff80) [2] (bs 104
    0xfebbfeabfffafeabbfbfeabfeb), .run [.go [] 0, .ink 1 ih10] 12 (bs 68 0xfebbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 72 0xfebbfeabffffefeaeb) 12, .run [.go [] 0] 12
    (bs 76 0xfebbfeabffffefffaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ih3] 12 (bs 48 0xfebbfffaaaab) 12, .run [.go [] 0] 12
    (bs 52 0xfebbfffaaafeb) 12, .run [.go [] 0] 12 (bs 56 0xfebbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 60 0xfebbfffbfabfaeb) 12, .run [.go [] 0, .lev 3 mh0] 12 (bs 56
    0xfebaafeabfebab) 9, .run [.go [] 0] 12 (bs 60 0xfebaafeabfebfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaaaebfaabfeb) 10, .run [.go [] 0] 12 (bs 84
    0xbfaabfebaaaebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfebabffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebbfaaabfbfeabfeb) 12, .run [.go [] 0] 12 (bs
    96 0xbfaabfebbfaabfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 60 0xbfaabfebbffeaab) 12, .run [.go [] 0] 12 (bs 64 0xbfaabfebbffeafeb) 12, .run [.go [] 0] 12
    (bs 68 0xbffeabfebaaaaaaeb) 12, .run [.go [] 0] 12 (bs 72 0xbffeabfebaaaabfaeb) 12, .run [.go [] 0] 12 (bs 76 0xbffeabfebaafeaabaeb) 12, .run [.go [] 0] 12 (bs 80
    0xbffeabfebaafeafebaeb) 12, .run [.go [] 0] 12 (bs 84 0xbffeabfebafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfebafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 92
    0xbffeabfebafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xbffeabfebafefeafebaebaeb) 12, .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104
    0xfebbfeabfffaaeaaaaebaebaeb), .run [.go [] 0] 12 (bs 108 0xfebbfeabfffaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xfebbfeabfffaaefeaabaebaebaeb) 12, .run [.go
    [] 0] 12 (bs 116 0xfebbfeabfffaaefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 mh0] 12 (bs 58 0x3faeffaafffefeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeffafeaafeaeb) 12,
    .run [.go [] 0] 12 (bs 66 0x3faeffafeaafffaeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 74 0x3faeffaffffefeffaeb) 12, .run [.go
    [] 0, .ink 2 ih2] 12 (bs 72 0xfebaaaabfffaafebab) 9, .run [.go [] 0] 12 (bs 76 0xfebaaaabfffaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 64 0xbfaabfebaafeabab)
    10, .run [.go [] 0] 12 (bs 68 0xbfaabfebaafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 50 0x2fffaaffaeaab) 12, .run [.go [] 0] 12 (bs 54 0x2fffaaffaeafeb) 12, .run
    [.go [] 0] 12 (bs 58 0x2fffaafffeaaaeb) 12, .run [.go [] 0] 12 (bs 62 0x2fffaafffeabfaeb) 12, .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb),
    .run [.go [] 0] 12 (bs 98 0x3faeaaaaffaeaaaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 102 0x3faeaaaaffaeaaaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 106
    0x3faeaaaaffaeaaaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaffaaaeaeaabaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaffaaaeaeafebaebaeb) 12, .run
    [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaefeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 126
    0x3faeabfafeaaffaaaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 130 0x3faeabfafeaaffaaaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134
    0x3faeabfafeaaffaaaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142
    0x3faeabfafffaaffaaaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146 0x3faeabfafffaaffaaaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150
    0x3faeabfafffaaffaaaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaefeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 174
    0x2feaaffaeabffeffaaffaaaeaeaabaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 178 0x2feaaffaeabffeffaaffaaaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182
    0x2feaaffaeabffeffaaffaaaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190
    0x2feaaffaebfaafeffaaffaaaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194 0x2feaaffaebfaafeffaaffaaaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198
    0x2feaaffaebfaafeffaaffaaaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaefeabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    206 0x2feaaffaebfafefeffaaffaaaeaeaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 210 0x2feaaffaebfafefeffaaffaaaeaeafebaebaebaebaebaebaebaeb) 12, .run [.go []
    0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaefeaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaefeabfaebaebaebaebaebaebaebaeb) 12,
    .run [.go [] 0, .lev 17 mh25] 12 (bs 56 0xbffeabfffafeab) 12]
def kd20 : Kind :=
  .slow [.run [.go [] 0, .ink 1 ih10] 12 (bs 52 0xfefeffaaabfeb) 12, .run [.go [] 0] 12 (bs 56 0xfefeffafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 54 0x2feafebfabaaab)
    10, .run [.go [] 0] 12 (bs 58 0x2feafebfabaafeb) 12, .run [.go [] 0] 12 (bs 62 0x2feafebffebaaaeb) 12, .run [.go [] 0] 12 (bs 66 0x2feafebffebabfaeb) 12, .run [.go []
    0] 12 (bs 70 0x2feafebffffaaabaeb) 12, .run [.go [] 0] 12 (bs 74 0x2feafebffffaafebaeb) 12, .run [.go [] 0] 12 (bs 86 0x3faebffefeffabaaaebaeb) 11, .run [.go [] 0] 12
    (bs 90 0x3faebffefeffababfaebaeb) 12, .run [.go [] 0] 12 (bs 94 0x3faebffefeffbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faebffefeffbfaafebaebaeb) 12, .run [.go
    [] 0] 12 (bs 102 0x3faffaafeaebfabaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faffaafeaebfababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 110
    0x3faffaafeaebfbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faffaafeaebfbfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faffaafeaffbfabaaaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 122 0x3faffaafeaffbfababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faffaafeaffbfbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x3faffaafeaffbfbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x3faffafeaaaffbfabaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x3faffafeaaaffbfababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x3faffafeaaaffbfbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x3faffafeaaaffbfbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x3faffafebfaaffbfabaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x3faffafebfaaffbfababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x3faffafebfaaffbfbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x3faffafebfaaffbfbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 mh2] 12 (bs 58 0x2feafeafeaafeab) 10, .run [.go [] 0] 12 (bs 62 0x2feafeafeaafefeb) 12, .run
    [.go [] 0] 12 (bs 66 0x2feafeafeafefeaeb) 12, .run [.go [] 0] 12 (bs 70 0x2feafeafeafefffaeb) 12, .run [.go [] 0, .ink 2 ih6] 12 (bs 36 0xbfbfaaaab) 12, .run [.go []
    0] 12 (bs 40 0xbfbfaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfbfbfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfbfbfabfaeb) 12, .run [.go [] 0, .lev 3 mh0] 12 (bs 28
    0xfebbfab) 11, .run [.go [] 0] 12 (bs 32 0xfebbffeb) 12, .run [.go [] 0] 12 (bs 60 0xfebaaaabfebbfeb) 9, .run [.go [] 0, .ink 1 ih52] 12 (bs 32 0xbfaabfeb) 10, .run
    [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd21 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 122 0x2bfbfeffafeabfaebfbfeffaafebfeb) 12, .run [.go [] 0] 12 (bs 134 0x3ffefffaaeaaaeaabfeabafeffaafebfeb) 11, .run [.go [] 0] 12 (bs 138
    0x3ffefffaaeaaaeaabfeabfefeffaafebfeb) 12, .run [.go [] 0] 12 (bs 142 0x3ffefffaaeaaaefeabfeabfefeffaafebfeb) 12, .run [.go [] 0, .ink 1 ih53] 12 (bs 64
    0xfffbffeabfeaabab) 12, .run [.go [] 0] 12 (bs 68 0xfffbffeabfeaabfeb) 12, .run [.go [] 0] 12 (bs 72 0xfffbffeabfefeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 54
    0x3ffefffafebfab) 12, .run [.go [] 0] 12 (bs 58 0x3ffefffafebffeb) 12, .run [.go [] 0] 12 (bs 70 0x2fffabfaeaafffbfeb) 11, .run [.go [] 0] 12 (bs 74
    0x2fffabfaeafeabfbfeb) 12, .run [.go [] 0] 12 (bs 78 0x2fffabfaeafebfbfbfeb) 12, .run [.go [] 0, .ink 1 ih2] 12 (bs 58 0x2fffabffeaafeab) 12, .run [.go [] 0] 12 (bs
    62 0x2fffabffeaafefeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffabffeafefeaeb) 12, .run [.go [] 0] 12 (bs 70 0x2fffabffeafefffaeb) 12, .run [.go [] 0] 12 (bs 82
    0x3faeaaabfbfefeaeffaeb) 11, .run [.go [] 0] 12 (bs 86 0x3faeaabfbfbfefeaeffaeb) 12, .run [.go [] 0, .ink 2 ih0] 12 (bs 34 0x3faefeaab) 12, .run [.go [] 0] 12 (bs 38
    0x3faefeafeb) 12, .run [.go [] 0, .lev 2 mh0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd22 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 64 0xafeffabfefeffaeb) 12, .run [.go [] 0] 12 (bs 76 0xfffaaeaaabfefeffaeb) 11, .run [.go [] 0] 12 (bs 80 0xfffaaeafeabfefeffaeb) 12, .run
    [.go [] 0, .ink 2 ih7] 12 (bs 38 0x3ffebfaaab) 12, .run [.go [] 0] 12 (bs 42 0x3ffebfaafeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeaaaaefeabaaaeb) 9, .run [.go [] 0] 12
    (bs 74 0x3faeaaaaefeababfaeb) 12, .run [.go [] 0] 12 (bs 78 0x3faeaaaaefebfaaabaeb) 12, .run [.go [] 0] 12 (bs 82 0x3faeaaaaefebfaafebaeb) 12, .run [.go [] 0] 12 (bs
    86 0x3faebfaaaefeabaaaebaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faebfaaaefeababfaebaeb) 12, .run [.go [] 0] 12 (bs 94 0x3faebfaaaefebfaaabaebaeb) 12, .run [.go [] 0] 12
    (bs 98 0x3faebfaaaefebfaafebaebaeb) 12, .run [.go [] 0, .lev 6 mh34] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs
    50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb)
    12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go []
    0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44
    0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run
    [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go
    [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd23 : Kind :=
  .slow [.run [.go [] 0, .ink 1 ih2] 12 (bs 86 0x2ffffeafeffaaaeaefffeb) 12, .run [.go [] 0] 12 (bs 90 0x2ffffefefeffbfaaffaeaeb) 12, .run [.go [] 0] 12 (bs 94
    0x2ffffefefeffbfaaffaffaeb) 12, .far 0 (bs 87 0x3ef80f8fff83ffe0ffe000) [4] (bs 118 0x2fffaaffaeaefeaebfabafeaaffaeb), .run [.go [] 0] 12 (bs 122
    0x2fffaaffaeaefeaebfabafffaaffaeb) 12, .run [.go [] 0] 12 (bs 126 0x2fffaaffaeaefeaebfffffeffaaffaeb) 12, .run [.go [] 0] 12 (bs 130
    0x2fffaaffaeaefeaffaaaaafeffaaffaeb) 12, .run [.go [] 0] 12 (bs 134 0x2fffaaffaeaefeaffaaaafefeffaaffaeb) 12, .run [.go [] 0, .ink 2 ih10] 12 (bs 92
    0xbffeabfebabbfabfeafeaab) 12, .run [.go [] 0] 12 (bs 96 0xbffeabfebabbfabfeafeafeb) 12, .run [.go [] 0] 12 (bs 100 0xbffeabfebabbfabfefeaaaaeb) 12, .run [.go [] 0]
    12 (bs 104 0xbffeabfebabbfabfefeaabfaeb) 12, .run [.go [] 0] 12 (bs 108 0xbffeabfebabbfabfefefeaabaeb) 12, .run [.go [] 0] 12 (bs 112 0xbffeabfebabbfabfefefeafebaeb)
    12, .run [.go [] 0, .lev 4 mh0] 12 (bs 78 0x2fffaaffaeaefefebfab) 12, .run [.go [] 0] 12 (bs 82 0x2fffaaffaeaefefebffeb) 12, .run [.go [] 0] 12 (bs 86
    0x2fffaaffaffaefefffbfeb) 12, .far 0 (bs 79 0x3e03fffefe000f8fff80) [2] (bs 94 0x3faefffeaaaaeaeaeabfbfeb), .run [.go [] 0] 12 (bs 98 0x3faefffeaaaaeaeaebfbfbfeb) 12,
    .run [.go [] 0, .ink 1 ih2] 12 (bs 78 0x3faefffeaaaaeafffeab) 12, .run [.go [] 0] 12 (bs 82 0x3faefffeaaaaeafffefeb) 12, .run [.go [] 0] 12 (bs 86
    0x3faefffeaaaaefeaafeaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faefffeaaaaefeaafffaeb) 12, .run [.go [] 0] 12 (bs 94 0x3faefffeaaaaefffafeffaeb) 12, .run [.go [] 0] 12
    (bs 98 0x3faefffeaaaaeffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 72 0xfebbffffeaabfaebab) 12, .run [.go [] 0] 12 (bs 76 0xfebbffffeaabfaebfeb) 12, .run [.go
    [] 0] 12 (bs 80 0xfebbffffefeaabfebfeb) 12, .run [.go [] 0] 12 (bs 84 0xfebbffffefefebfaabfeb) 12, .run [.go [] 0] 12 (bs 88 0xfebbffffefefebffeabfeb) 12, .run [.go
    [] 0] 12 (bs 132 0xbfaabfebaaaeabfebbfefefffbfeabfeb) 7, .run [.go [] 0] 12 (bs 136 0xbfaabfebabfaeabfebafeaeabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 140
    0xbfaabfebabfaeabfebafeaebfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 104 0xbfaabfebabfaeabfebaffffeab) 12, .run [.go [] 0] 12 (bs 108
    0xbfaabfebabfaeabfebaffffefeb) 12, .run [.go [] 0] 12 (bs 112 0xbfaabfebabfaeabfebfeaaafeaeb) 12, .run [.go [] 0] 12 (bs 116 0xbfaabfebabfaeabfebfeaaafffaeb) 12, .run
    [.go [] 0] 12 (bs 120 0xbfaabfebabfaeabfebfebfafeffaeb) 12, .run [.go [] 0] 12 (bs 124 0xbfaabfebabfaeabfebfebffefeffaeb) 12, .run [.go [] 0] 12 (bs 128
    0xbfaabfffaaabaebfabfabfbfefeffaeb) 12, .run [.go [] 0] 12 (bs 132 0xbfaabfffaaabaebfabfbfbfbfefeffaeb) 12, .run [.go [] 0, .ink 2 ih12] 12 (bs 88
    0xbfaabfffaaabaebfbfbfab) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfffaaabaebfbfbffeb) 12, .far 0 (bs 85 0xf8fefe0f80fbffefe0f80) [4] (bs 116
    0xbfaabfebaaababaafffaaababbfeb), .run [.go [] 0] 12 (bs 120 0xbfaabfebaaababaaffffeaababbfeb) 12, .run [.go [] 0, .ink 1 ih57] 12 (bs 86 0x2feaaffaebfaafffefebab)
    12, .run [.go [] 0] 12 (bs 90 0x2feaaffaebfaafffefebfeb) 12, .run [.go [] 0] 12 (bs 94 0x2feaaffaebfafeaafefebfeb) 12, .run [.go [] 0] 12 (bs 98
    0x2feaaffaebfafeafefefebfeb) 12, .run [.go [] 0, .ink 1 ih15] 12 (bs 68 0xbfaabfebafffaaaab) 12, .run [.go [] 0] 12 (bs 72 0xbfaabfebafffaaafeb) 12, .run [.go [] 0]
    12 (bs 76 0xbfaabfebafffbfaaaeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebafffbfabfaeb) 12, .run [.go [] 0] 12 (bs 84 0xbffeabffffeffaaaabaeb) 12, .run [.go [] 0] 12
    (bs 88 0xbffeabffffeffaaafebaeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeabffffeffbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xbffeabffffeffbfabfaebaeb) 12, .run [.go []
    0] 12 (bs 100 0xbffebfaaaafeffaaaabaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbffebfaaaafeffaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xbffebfaaaafeffbfaaaebaebaeb)
    12, .run [.go [] 0] 12 (bs 112 0xbffebfaaaafeffbfabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xbffebfaaafefeffaaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xbffebfaaafefeffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xbffebfaaafefeffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xbffebfaaafefeffbfabfaebaebaebaeb)
    12, .run [.go [] 0, .lev 9 mh8] 12 (bs 46 0x2fffafefeaab) 12, .run [.go [] 0] 12 (bs 50 0x2fffafefeafeb) 12, .far 0 (bs 43 0x3effffe0f80) [4] (bs 74
    0x2feaaffaeaaaeaaaaeb), .run [.go [] 0] 12 (bs 78 0x2feaaffaeaaaeaabfaeb) 12, .run [.go [] 0] 12 (bs 82 0x2feaaffaeaaaefeaabaeb) 12, .run [.go [] 0] 12 (bs 86
    0x2feaaffaeaaaefeafebaeb) 12, .run [.go [] 0, .lev 4 mh0] 12 (bs 52 0xbfaabfebaafeb) 12, .run [.go [] 0] 12 (bs 56 0xbffeabfebaaaeb) 12, .run [.go [] 0] 12 (bs 60
    0xbffeabfebabfaeb) 12, .run [.go [] 0] 12 (bs 64 0xbffeabfffaaabaeb) 12, .run [.go [] 0] 12 (bs 68 0xbffeabfffaafebaeb) 12, .far 0 (bs 61 0xfbefbffe00fff80) [5] (bs
    100 0xfebaaaabfebaaababaaaebaeb), .run [.go [] 0] 12 (bs 104 0xfebaaaabfebaaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebaaaabfebaaabbfaaabaebaeb) 12, .run [.go
    [] 0] 12 (bs 112 0xfebaaaabfebaaabbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebaaaabfebfeaababaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xfebaaaabfebfeaabababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xfebaaaabfebfeaabbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebaaaabfebfeaabbfaafebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xfebaafebfaabfeaababaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebaafebfaabfeaabababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xfebaafebfaabfeaabbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xfebaafebfaabfeaabbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfebaafebffeabfeaababaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebaafebffeabfeaabababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xfebaafebffeabfeaabbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebaafebffeabfeaabbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xbfaabfebaafffbfeabfeaababaaaebaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 184 0xbfaabfebaafffbfeabfeaabababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xbfaabfebaafffbfeabfeaabbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xbfaabfebaafffbfeabfeaabbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196
    0xbfaabfebafeabfbfeabfeaababaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 200 0xbfaabfebafeabfbfeabfeaabababfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    204 0xbfaabfebafeabfbfeabfeaabbfaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 208 0xbfaabfebafeabfbfeabfeaabbfaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 212 0xbfaabfebafebfbfbfeabfeaababaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 216 0xbfaabfebafebfbfbfeabfeaabababfaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 220 0xbfaabfebafebfbfbfeabfeaabbfaaabaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 224
    0xbfaabfebafebfbfbfeabfeaabbfaafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 18 mh25] 12 (bs 56 0xbffeabfffafeab) 12]
def kd24 : Kind :=
  .slow [.run [.go [] 0, .ink 1 ih58] 12 (bs 96 0xbfabbfebfeabbfbffefebfeb) 12, .run [.go [] 0] 12 (bs 108 0xfebbffebabfaaababaafefebfeb) 11, .run [.go [] 0] 12 (bs 112
    0xfebbffebabfaaababafefefebfeb) 12, .run [.go [] 0, .ink 1 ih15] 12 (bs 82 0x3faefffaeafeaaafffeab) 12, .run [.go [] 0] 12 (bs 86 0x3faefffaeafeaaafffefeb) 12, .run
    [.go [] 0] 12 (bs 90 0x3faefffaeafeaafeaafeaeb) 12, .run [.go [] 0] 12 (bs 94 0x3faefffaeafeaafeaafffaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faefffaeafeaafffafeffaeb)
    12, .run [.go [] 0] 12 (bs 102 0x3faefffaeafeaaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 92 0xbfaabfebaaaaaaabaafebab) 10, .run [.go [] 0, .ink 1 ih5] 12
    (bs 64 0xbfaabfebaaaaaaab) 12, .run [.go [] 0] 12 (bs 68 0xbfaabfebaaaaaafeb) 12, .run [.go [] 0] 12 (bs 72 0xbfaabfebaaabfaaaeb) 12, .run [.go [] 0] 12 (bs 76
    0xbfaabfebaaabfabfaeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebaabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 88
    0xbfaabfebaabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebaabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0] 12 (bs 52 0xbfaabfebfeaab) 12, .run [.go [] 0] 12
    (bs 56 0xbfaabfebfeafeb) 12, .run [.go [] 0] 12 (bs 60 0xbfaabfffaaaaaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfaabfffaaabfaeb) 12, .run [.go [] 0] 12 (bs 68
    0xbfaabfffafeaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xbfaabfffafeafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xbfaabffffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 80
    0xbfaabffffeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabffffefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabffffefeafebaebaeb) 12, .far 0 (bs 81
    0xfbefbefbffff80fe0f80) [4] (bs 112 0xbfaabfebaafebbfeaaaaebaebaeb), .run [.go [] 0] 12 (bs 116 0xbfaabfebaafebbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xbfaabfebaafebbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xbfaabfebaafebbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xbffeabfebafeffbfeaaaaebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xbffeabfebafeffbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xbffeabfebafeffbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xbffeabfebafeffbfefeafebaebaebaebaeb) 12, .far 0 (bs 133 0xfbefbefbefbefbffff80fff83ef8fff80) [2] (bs 148 0xfebbfeabfffaaebfbfeaaaaebaebaebaebaeb), .run [.go []
    0] 12 (bs 152 0xfebbfeabfffaaebfbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156 0xfebbfeabfffaaebfbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160
    0xfebbfeabfffaaebfbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164 0xfebbfeabfffaaffbfbfeaaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168
    0xfebbfeabfffaaffbfbfeaabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172 0xfebbfeabfffaaffbfbfefeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176
    0xfebbfeabfffaaffbfbfefeafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 mh11] 12 (bs 72 0xfebafeaabfebaaabab) 9, .run [.go [] 0] 12 (bs 76 0xfebafeaabfebaaabfeb)
    12, .run [.go [] 0] 12 (bs 80 0xfebafeaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 62 0x3faebfbfaafffeab) 12, .run [.go [] 0] 12 (bs 66 0x3faebfbfaafffefeb)
    12, .run [.go [] 0] 12 (bs 70 0x3faebfbfafeaafeaeb) 12, .run [.go [] 0] 12 (bs 74 0x3faebfbfafeaafffaeb) 12, .run [.go [] 0] 12 (bs 78 0x3faebfbfafffafeffaeb) 12,
    .run [.go [] 0] 12 (bs 82 0x3faebfbfaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 72 0xbfabfabffefeaeffab) 10, .run [.go [] 0] 12 (bs 76
    0xbfabfabffefeaefffeb) 12, .run [.go [] 0] 12 (bs 80 0xbfbffeafffaaeffaeaeb) 12, .run [.go [] 0] 12 (bs 84 0xbfbffeafffaaeffaffaeb) 12, .far 0 (bs 77
    0xfbe03e3f83e03fffffe) [0] (bs 76 0xabfaaaeabfaeaaffaeb), .run [.go [] 0, .ink 2 ih59] 12 (bs 18 0x3eaab) 13, .run [.go [] 0] 12 (bs 22 0x3eafeb) 12, .run [.go [] 0]
    12 (bs 34 0x2feaaaaeb) 11, .run [.go [] 0] 12 (bs 38 0x2feaabfaeb) 12, .run [.go [] 0] 12 (bs 42 0x2fefeaabaeb) 12, .run [.go [] 0] 12 (bs 46 0x2fefeafebaeb) 12, .far
    0 (bs 39 0x3efbeffffe) [0] (bs 38 0x2aaaaebaeb), .run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12, .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12, .run [.go [] 0] 12 (bs 50
    0x2feafebaebaeb) 12, .run [.go [] 0, .lev 6 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd25 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [] 0
def kd26 : Kind :=
  .third ⟨bs 84 0xbfaaeffbfabbfeaababaa, bs 110 0x2aefeabbfefeaeffaaaefeabfaeb, bs 109 0xfbefbffefefff8fe0ffe3f83efe⟩ [] 7
def kd27 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 44 0xbfaaefffaeb) 12, .far 0 (bs 37 0xfbe03f83e) [1] (bs 44 0xbfbfaeffaeb), .run [.go [] 0] 12 (bs 80 0xfebaaaabababbfeffaeb) 8, .run [.go
    [] 0] 12 (bs 84 0xfebaaaababfebafeffaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaababfebfefeffaeb) 12, .run [.go [] 0] 12 (bs 92 0xfebaaabfabfaabfefeffaeb) 12, .run
    [.go [] 0] 12 (bs 96 0xfebaaabfabffeabfefeffaeb) 12, .run [.go [] 0] 12 (bs 100 0xfebaabfaabfbfeabfefeffaeb) 12, .run [.go [] 0] 12 (bs 104
    0xfebaabfabfbfbfeabfefeffaeb) 12, .run [.go [] 0, .ink 2 ih17] 12 (bs 44 0xfebabfaaaab) 12, .run [.go [] 0] 12 (bs 48 0xfebabfaaafeb) 12, .run [.go [] 0] 12 (bs 52
    0xfebabfbfaaaeb) 12, .run [.go [] 0] 12 (bs 56 0xfebabfbfabfaeb) 12, .run [.go [] 0, .lev 3 mh0] 12 (bs 28 0xfffaaab) 12, .run [.go [] 0] 12 (bs 32 0xfffaafeb) 12,
    .run [.go [] 0] 12 (bs 60 0xfebaaaababaaaeb) 9, .run [.go [] 0] 12 (bs 64 0xfebaaaabababfaeb) 12, .run [.go [] 0] 12 (bs 68 0xfebaaaabbfaaabaeb) 12, .run [.go [] 0]
    12 (bs 72 0xfebaaaabbfaafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebafeaababaaaebaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebafeaabababfaebaeb) 12, .run [.go [] 0] 12 (bs
    84 0xfebafeaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebafeaabbfaafebaebaeb) 12, .run [.go [] 0, .lev 6 mh5] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12
    (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb)
    12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go
    [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40
    0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go
    [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0,
    .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd28 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 42 0x3faeabfbfeb) 11, .run [.go [] 0] 12 (bs 46 0x3faebfbfbfeb) 12, .run [.go [] 0, .ink 1 ih2] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0]
    12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58
    0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48
    0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab)
    11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52
    0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb)
    12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd29 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 110 0x2feaaffaeaaaeafebababfaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x2feaaffaeaaaeafebbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 118
    0x2feaaffaeaaaeafebbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x2feaaffaeaafeafeffabaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x2feaaffaeaafeafeffababfaebaebaeb)
    12, .run [.go [] 0] 12 (bs 130 0x2feaaffaeaafeafeffbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x2feaaffaeaafeafeffbfaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    138 0x2feaaffaeafeaaaaebfabaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x2feaaffaeafeaaaaebfababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x2feaaffaeafeaaaaebfbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x2feaaffaeafeaaaaebfbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x2feaaffaeafeaaaaffbfabaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x2feaaffaeafeaaaaffbfababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x2feaaffaeafeaaaaffbfbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 166 0x2feaaffaeafeaaaaffbfbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 170
    0x2feaaffaeafeabfaaffbfabaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 174 0x2feaaffaeafeabfaaffbfababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 178
    0x2feaaffaeafeabfaaffbfbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182 0x2feaaffaeafeabfaaffbfbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 mh2] 12
    (bs 62 0x2feaafffeaaaeaab) 12, .run [.go [] 0] 12 (bs 66 0x2feaafffeaaaeafeb) 12, .run [.go [] 0] 12 (bs 70 0x2feaafffeaafeaaaeb) 12, .run [.go [] 0] 12 (bs 74
    0x2feaafffeaafeabfaeb) 12, .run [.go [] 0] 12 (bs 78 0x2feaafffffaaaeaabaeb) 12, .run [.go [] 0] 12 (bs 82 0x2feaafffffaaaeafebaeb) 12, .run [.go [] 0] 12 (bs 86
    0x2feaafffffaafeaaaebaeb) 12, .run [.go [] 0] 12 (bs 90 0x2feaafffffaafeabfaebaeb) 12, .far 0 (bs 83 0x3efbefbffefff80fe0f80) [4] (bs 114
    0x2feaaffaeabfaeffaaaeaabaebaeb), .run [.go [] 0] 12 (bs 118 0x2feaaffaeabfaeffaaaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x2feaaffaeabfaeffaafeaaaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 126 0x2feaaffaeabfaeffaafeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 130 0x2fffaaffaebfbfeffaaaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 134
    0x2fffaaffaebfbfeffaaaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138 0x2fffaaffaebfbfeffaafeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142
    0x2fffaaffaebfbfeffaafeabfaebaebaebaeb) 12, .far 0 (bs 135 0x3efbefbefbefbffefff80fff83ef8fff80) [2] (bs 150 0x3faeffaafffeabafeffaaaeaabaebaebaebaeb), .run [.go []
    0] 12 (bs 154 0x3faeffaafffeabafeffaaaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x3faeffaafffeabafeffaafeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x3faeffaafffeabafeffaafeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 166 0x3faeffaafffeabfefeffaaaeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 170
    0x3faeffaafffeabfefeffaaaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 174 0x3faeffaafffeabfefeffaafeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 178
    0x3faeffaafffeabfefeffaafeabfaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 13 mh42] 12 (bs 72 0xfebafeaabfebaaabab) 9, .run [.go [] 0] 12 (bs 76 0xfebafeaabfebaaabfeb)
    12, .run [.go [] 0] 12 (bs 80 0xfebafeaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 62 0x3faebfbfaafffeab) 12, .run [.go [] 0] 12 (bs 66 0x3faebfbfaafffefeb)
    12, .run [.go [] 0] 12 (bs 70 0x3faebfbfafeaafeaeb) 12, .run [.go [] 0] 12 (bs 74 0x3faebfbfafeaafffaeb) 12, .run [.go [] 0] 12 (bs 78 0x3faebfbfafffafeffaeb) 12,
    .run [.go [] 0] 12 (bs 82 0x3faebfbfaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 72 0xbfabfabffefeaeffab) 10, .run [.go [] 0] 12 (bs 76
    0xbfabfabffefeaefffeb) 12, .run [.go [] 0] 12 (bs 80 0xbfbffeafffaaeffaeaeb) 12, .run [.go [] 0] 12 (bs 84 0xbfbffeafffaaeffaffaeb) 12, .far 0 (bs 77
    0xfbe03e3f83e03fffffe) [0] (bs 76 0xabfaaaeabfaeaaffaeb), .run [.go [] 0, .ink 2 ih59] 12 (bs 18 0x3eaab) 13, .run [.go [] 0] 12 (bs 22 0x3eafeb) 12, .run [.go [] 0]
    12 (bs 34 0x2feaaaaeb) 11, .run [.go [] 0] 12 (bs 38 0x2feaabfaeb) 12, .run [.go [] 0] 12 (bs 42 0x2fefeaabaeb) 12, .run [.go [] 0] 12 (bs 46 0x2fefeafebaeb) 12, .far
    0 (bs 39 0x3efbeffffe) [0] (bs 38 0x2aaaaebaeb), .run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12, .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12, .run [.go [] 0] 12 (bs 50
    0x2feafebaebaeb) 12, .run [.go [] 0, .lev 6 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd30 : Kind :=
  .slow [.run [.go [] 0, .ink 2 ih3] 12 (bs 54 0x2febfaaeaebfeb) 12, .run [.go [] 0] 12 (bs 58 0x2febfaafffebfeb) 12, .far 0 (bs 51 0x3e03e00fff83e) [1] (bs 58
    0x2fefffaaefebfeb), .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaffaeaaaefebfeb) 8, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaffaffaaaefebfeb) 12, .run [.go [] 0] 12 (bs 102
    0x3faeaaafeafeaaffaaaefebfeb) 12, .run [.go [] 0] 12 (bs 106 0x3faeaaafeafffaaffaaaefebfeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaafeaafeffaaffaaaefebfeb) 12, .run
    [.go [] 0] 12 (bs 114 0x3faeaafeafefeffaaffaaaefebfeb) 12, .run [.go [] 0, .ink 1 ih71] 12 (bs 44 0xfebabfaaaab) 12, .run [.go [] 0] 12 (bs 48 0xfebabfaaafeb) 12,
    .run [.go [] 0] 12 (bs 52 0xfebabfbfaaaeb) 12, .run [.go [] 0] 12 (bs 56 0xfebabfbfabfaeb) 12, .run [.go [] 0, .lev 3 mh0] 12 (bs 28 0xfffaaab) 12, .run [.go [] 0] 12
    (bs 32 0xfffaafeb) 12, .run [.go [] 0] 12 (bs 60 0xfebaaaababaaaeb) 9, .run [.go [] 0] 12 (bs 64 0xfebaaaabababfaeb) 12, .run [.go [] 0] 12 (bs 68
    0xfebaaaabbfaaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xfebaaaabbfaafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebafeaababaaaebaeb) 12, .run [.go [] 0] 12 (bs 80
    0xfebafeaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfebafeaabbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebafeaabbfaafebaebaeb) 12, .run [.go [] 0, .lev 6 mh5]
    12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb)
    12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run
    [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12
    (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run
    [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64
    0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb)
    12]
def kd31 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 104 0xfebbfeabfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebbfeabfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebbfeabfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140 0xfebaaaababbfeabfeaaaaebaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 144
    0xfebaaaababbfeabfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148 0xfebaaaababbfeabfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152
    0xfebaaaababbfeabfefeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156 0xfebafeaababbfeabfeaaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160
    0xfebafeaababbfeabfeaabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164 0xfebafeaababbfeabfefeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168
    0xfebafeaababbfeabfefeafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 mh43] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go
    [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd32 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 148 0xfebaaaabfebafeaeffaaafeffababbfaffaeb) 9, .run [.go [] 0] 12 (bs 152 0xfebaaaabfebafeaeffbfaaaebfababbfaffaeb) 12, .run [.go [] 0] 12
    (bs 156 0xfebaaaabfebafeaeffbfaaaffbfababbfaffaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebaaaabfebafeaeffbfbfaaffbfababbfaffaeb) 12, .run [.go [] 0, .ink 2 ih34] 12 (bs
    92 0xfebaaaabfebfefeaeffbfab) 12, .run [.go [] 0] 12 (bs 96 0xfebaaaabfebfefeaeffbffeb) 12, .run [.go [] 0] 12 (bs 116 0xbfaabfebaafeabbfaaefffeabbfeb) 10, .run [.go
    [] 0] 12 (bs 120 0xbffeabfebaafefebbfabaefeabbfeb) 12, .run [.go [] 0] 12 (bs 124 0xbffeabfebafefeaebaaabfefeabbfeb) 12, .run [.go [] 0] 12 (bs 128
    0xbffeabfebafefeaebaabfafefeabbfeb) 12, .run [.go [] 0] 12 (bs 132 0xbffeabfebafefeaebaabffefefeabbfeb) 12, .run [.go [] 0] 12 (bs 136
    0xbffeabfebafefeaebfebfbfefefeabbfeb) 12, .run [.go [] 0] 12 (bs 140 0xbffeabfebafefeaebfffbfbfefefeabbfeb) 12, .far 0 (bs 133 0xf8fe0f83ff80ffefe03fbe003e00fff80)
    [5] (bs 172 0xfebaaaabfebaafebaafeffaeffabbfbfefefeabbfeb), .run [.go [] 0, .ink 1 ih73] 12 (bs 116 0xfebaaaabfebaafebaafeffaefffeb) 12, .run [.go [] 0] 12 (bs 136
    0xbfaabfebaaaeabfffaaeabfaeaaffaeaeb) 10, .run [.go [] 0] 12 (bs 140 0xbfaabfebaaaeabfffaaeabfaeaaffaffaeb) 12, .run [.go [] 0] 12 (bs 144
    0xbfaabfebaaaeabfffaaeabfaffafeaaffaeb) 12, .run [.go [] 0] 12 (bs 148 0xbfaabfebaaaeabfffaaeabfaffafffaaffaeb) 12, .run [.go [] 0] 12 (bs 152
    0xbfaabfebaaaeabfffbfaeabffeafeffaaffaeb) 12, .run [.go [] 0] 12 (bs 156 0xbfaabfebaaaeabfffbfaeabffefefeffaaffaeb) 12, .run [.go [] 0, .ink 2 ih10] 12 (bs 114
    0x2feaaffaeaabaafffefebafeabfab) 12, .run [.go [] 0] 12 (bs 118 0x2feaaffaeaabaafffefebafeabffeb) 12, .run [.go [] 0] 12 (bs 122 0x2feaaffaeaabafeaafeaffaaebfbfeb)
    12, .run [.go [] 0] 12 (bs 126 0x2feaaffaeaabafeaafeaffaaffbfbfeb) 12, .run [.go [] 0] 12 (bs 130 0x2feaaffaeaabafeafeaaaffaaffbfbfeb) 12, .run [.go [] 0] 12 (bs 134
    0x2feaaffaeaabafeafebfaaffaaffbfbfeb) 12, .run [.go [] 0, .ink 1 ih74] 12 (bs 82 0x2feaaffaeaabfeaaafeab) 12, .run [.go [] 0] 12 (bs 86 0x2feaaffaeaabfeaaafefeb) 12,
    .run [.go [] 0] 12 (bs 90 0x2feaaffaeaabfeaafefeaeb) 12, .run [.go [] 0] 12 (bs 94 0x2feaaffaeaabfeaafefffaeb) 12, .run [.go [] 0] 12 (bs 98
    0x2feaaffaeaabfefefeaeffaeb) 12, .run [.go [] 0, .ink 2 ih6] 12 (bs 64 0xbfaabfebaafebfab) 12, .run [.go [] 0] 12 (bs 68 0xbfaabfebaafebffeb) 12, .run [.go [] 0] 12
    (bs 72 0xbffeabfebaafffbfeb) 12, .run [.go [] 0] 12 (bs 76 0xbffeabfebafeabfbfeb) 12, .run [.go [] 0] 12 (bs 80 0xbffeabfebafebfbfbfeb) 12, .far 0 (bs 73
    0xf80ffe0f83ef8fff80) [2] (bs 88 0xfebbfeabfffafeabbfbfeb), .run [.go [] 0, .ink 1 ih2] 12 (bs 68 0xfebbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 72
    0xfebbfeabffffefeaeb) 12, .run [.go [] 0] 12 (bs 76 0xfebbfeabffffefffaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ih3] 12
    (bs 48 0xfebbfffaaaab) 12, .run [.go [] 0] 12 (bs 52 0xfebbfffaaafeb) 12, .run [.go [] 0] 12 (bs 56 0xfebbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 60 0xfebbfffbfabfaeb)
    12, .run [.go [] 0, .lev 3 mh0] 12 (bs 56 0xfebaafeabfebab) 9, .run [.go [] 0] 12 (bs 60 0xfebaafeabfebfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaaaebfaabfeb) 10,
    .run [.go [] 0] 12 (bs 84 0xbfaabfebaaaebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfebabffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebbfaaabfbfeabfeb)
    12, .run [.go [] 0] 12 (bs 96 0xbfaabfebbfaabfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 60 0xbfaabfebbffeaab) 12, .run [.go [] 0] 12 (bs 64
    0xbfaabfebbffeafeb) 12, .run [.go [] 0] 12 (bs 68 0xbffeabfebaaaaaaeb) 12, .run [.go [] 0] 12 (bs 72 0xbffeabfebaaaabfaeb) 12, .run [.go [] 0] 12 (bs 76
    0xbffeabfebaafeaabaeb) 12, .run [.go [] 0] 12 (bs 80 0xbffeabfebaafeafebaeb) 12, .run [.go [] 0] 12 (bs 84 0xbffeabfebafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 88
    0xbffeabfebafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeabfebafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xbffeabfebafefeafebaebaeb) 12, .far 0 (bs 89
    0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb), .run [.go [] 0] 12 (bs 108 0xfebbfeabfffaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 112
    0xfebbfeabfffaaefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebbfeabfffaaefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 mh0] 12 (bs 58 0x3faeffaafffefeb) 12, .run
    [.go [] 0] 12 (bs 62 0x3faeffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 66 0x3faeffafeaafffaeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeffafffafeffaeb) 12, .run [.go [] 0] 12
    (bs 74 0x3faeffaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 72 0xfebaaaabfffaafebab) 9, .run [.go [] 0] 12 (bs 76 0xfebaaaabfffaafebfeb) 12, .run [.go [] 0,
    .ink 1 ih5] 12 (bs 64 0xbfaabfebaafeabab) 10, .run [.go [] 0] 12 (bs 68 0xbfaabfebaafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 50 0x2fffaaffaeaab) 12, .run [.go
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
    [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 17 mh25] 12 (bs 56 0xbffeabfffafeab) 12]
def kd33 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 84 0xaaaeaabfebababfaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xaaaeaabfebbfaaabaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xaaaeaabfebbfaafebaebaeb)
    12, .run [.go [] 0, .lev 6 mh46] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd34 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 60 0xbfaaeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfaaefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 68 0xbfaaefeafebaebaeb) 12, .run [.go []
    0, .lev 6 mh0] 12 (bs 22 0x2fefeb) 12, .run [.go [] 0] 12 (bs 34 0x3faefeaeb) 11, .run [.go [] 0] 12 (bs 38 0x3faefffaeb) 12, .run [.go [] 0] 12 (bs 66
    0x3faeaaaaffaeffaeb) 9, .run [.go [] 0, .ink 2 ih52] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd35 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 104 0xfebaaafffeababbfefeaeffaeb) 11, .run [.go [] 0] 12 (bs 132 0xfebaaaababbfaaefeababbfefeaeffaeb) 9, .run [.go [] 0] 12 (bs 136
    0xfebafeaababbfaaefeababbfefeaeffaeb) 12, .run [.go [] 0, .ink 2 ih79] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12
    (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62
    0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd36 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 72 0xaaaefffaaaababbfeb) 12, .run [.go [] 0] 12 (bs 76 0xaaaefffafeaababbfeb) 12, .run [.go [] 0, .ink 1 ih57] 12 (bs 50 0x3ffeaaaebaaab)
    11, .run [.go [] 0] 12 (bs 54 0x3ffeaaaebaafeb) 12, .run [.go [] 0] 12 (bs 58 0x3ffeabfaebaaaeb) 12, .run [.go [] 0] 12 (bs 62 0x3ffeabfaebabfaeb) 12, .run [.go [] 0]
    12 (bs 66 0x3ffeabfaffaaabaeb) 12, .run [.go [] 0] 12 (bs 70 0x3ffeabfaffaafebaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeabfaffaaaebaeb) 9, .run [.go [] 0] 12
    (bs 102 0x3faeaaaaeaeabfaffabfaebaeb) 12, .run [.go [] 0] 12 (bs 106 0x3faeaaaaeaeabffeaaaabaebaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaaaeaeabffeaaafebaebaeb) 12,
    .run [.go [] 0] 12 (bs 114 0x3faeaaaaeaeabffebfaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaaaaeaeabffebfabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 122
    0x3faeaaaaeaeabffffaaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeaaaaeaeabffffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x3faeaaaaeaeabffffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x3faeaaaaeaeabffffbfabfaebaebaebaeb) 12, .run [.go [] 0, .lev 9 mh0] 12 (bs 70
    0x3faeabfaafffefebab) 12, .run [.go [] 0] 12 (bs 74 0x3faeabfaafffefebfeb) 12, .run [.go [] 0] 12 (bs 78 0x3faeabfafeaafefebfeb) 12, .run [.go [] 0] 12 (bs 82
    0x3faeabfafeafefefebfeb) 12, .run [.go [] 0, .ink 1 ih15] 12 (bs 52 0xfebaafffaaaab) 12, .run [.go [] 0] 12 (bs 56 0xfebaafffaaafeb) 12, .run [.go [] 0] 12 (bs 60
    0xfebaafffbfaaaeb) 12, .run [.go [] 0] 12 (bs 64 0xfebaafffbfabfaeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebafeffaaaabaeb) 10, .run [.go [] 0] 12 (bs 88
    0xbfaabfebafeffaaafebaeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebafeffbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xbfaabfebafeffbfabfaebaeb) 12, .run [.go [] 0] 12
    (bs 100 0xbfaabfebfefeffaaaabaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbfaabfebfefeffaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xbfaabfebfefeffbfaaaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 112 0xbfaabfebfefeffbfabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xbffebfaabfefeffaaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xbffebfaabfefeffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xbffebfaabfefeffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xbffebfaabfefeffbfabfaebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xbffebffeabfefeffaaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xbffebffeabfefeffaaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xbffebffeabfefeffbfaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xbffebffeabfefeffbfabfaebaebaebaebaeb) 12, .far 0 (bs 137
    0xfbefbefbefbefbeffffe03ff8fff800f80) [4] (bs 168 0xbfaabfebabfbfeabfefeffaaaabaebaebaebaebaeb), .run [.go [] 0] 12 (bs 172
    0xbfaabfebabfbfeabfefeffaaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176 0xbfaabfebabfbfeabfefeffbfaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xbfaabfebabfbfeabfefeffbfabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184 0xbfaabfebbfbfbfeabfefeffaaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xbfaabfebbfbfbfeabfefeffaaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xbfaabfebbfbfbfeabfefeffbfaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196
    0xbfaabfebbfbfbfeabfefeffbfabfaebaebaebaebaebaebaeb) 12, .far 0 (bs 189 0xfbefbefbefbefbefbefbeffffe03ff8fff80ffefefe0f80) [4] (bs 220
    0xbfaabfebaaabababbfbfeabfefeffaaaabaebaebaebaebaebaebaeb), .run [.go [] 0] 12 (bs 224 0xbfaabfebaaabababbfbfeabfefeffaaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 228 0xbfaabfebaaabababbfbfeabfefeffbfaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 232 0xbfaabfebaaabababbfbfeabfefeffbfabfaebaebaebaebaebaebaebaeb)
    12, .run [.go [] 0, .lev 17 mh50] 12 (bs 68 0xbfaabfebaaababfeb) 12, .run [.go [] 0] 12 (bs 72 0xbfaabfebaabfaabfeb) 12, .run [.go [] 0] 12 (bs 76
    0xbfaabfebaabffeabfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebfebfbfeabfeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebfffbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10]
    12 (bs 48 0xbffffaaaabab) 12, .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12, .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12, .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80
    0xbffeabfebabaaaeabfeb), .run [.go [] 0, .ink 1 ih8] 12 (bs 62 0x2fffaaffaeaeafeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12, .run [.go [] 0] 12 (bs 70
    0x2fffaaffaefeabfaeb) 12, .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb), .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12,
    .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaeaaaeaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaeaaaeaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 118
    0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaeaefeaaaebaebaeb)
    12, .run [.go [] 0] 12 (bs 130 0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaeaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs
    138 0x3faeabfafeaaffaaaeaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffaaaeaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146
    0x3faeabfafeaaffaaaeaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaeaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154
    0x3faeabfafffaaffaaaeaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffaaaeaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162
    0x3faeabfafffaaffaaaeaefeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaeaeaeaabaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 186
    0x2feaaffaeabffeffaaffaaaeaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffaaaeaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194
    0x2feaaffaeabffeffaaffaaaeaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaeaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    202 0x2feaaffaebfaafeffaaffaaaeaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffaaaeaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 210 0x2feaaffaebfaafeffaaffaaaeaefeabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaeaeaeaabaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaeaeaeafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 222
    0x2feaaffaebfafefeffaaffaaaeaefeaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226 0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go
    [] 0, .lev 17 mh10] 12 (bs 56 0xbffeabfffafeab) 12]
def kd37 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 108 0xbfaabfebabfbfeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xbfaabfebabfbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 116
    0xbfaabfebabfbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xbfaabfebbfbfbfeaaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xbfaabfebbfbfbfeaabfaebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 128 0xbfaabfebbfbfbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132 0xbfaabfebbfbfbfefeafebaebaebaebaeb) 12, .far 0 (bs 125
    0xfbefbefbefbefbffff80ffefefe0f80) [4] (bs 156 0xbfaabfebaaabababbfbfeaaaaebaebaebaebaeb), .run [.go [] 0] 12 (bs 160 0xbfaabfebaaabababbfbfeaabfaebaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 164 0xbfaabfebaaabababbfbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168 0xbfaabfebaaabababbfbfefeafebaebaebaebaebaeb) 12, .run [.go []
    0, .lev 12 mh8] 12 (bs 68 0xbfaabfebaaababfeb) 12, .run [.go [] 0] 12 (bs 72 0xbfaabfebaabfaabfeb) 12, .run [.go [] 0] 12 (bs 76 0xbfaabfebaabffeabfeb) 12, .run [.go
    [] 0] 12 (bs 80 0xbfaabfebfebfbfeabfeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebfffbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 48 0xbffffaaaabab) 12, .run
    [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12, .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12, .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb), .run [.go
    [] 0, .ink 1 ih8] 12 (bs 62 0x2fffaaffaeaeafeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12, .run [.go [] 0] 12 (bs 70 0x2fffaaffaefeabfaeb) 12, .far 0 (bs
    63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb), .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 110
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
    [] 0, .lev 17 mh10] 12 (bs 56 0xbffeabfffafeab) 12]
def kd38 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 70 0x3faeffafffbfabbfeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaffaeafeffbfabbfeb) 9, .run [.go [] 0] 12 (bs 102
    0x3faeaaaaffaefefeffbfabbfeb) 12, .run [.go [] 0, .ink 1 ih0] 12 (bs 72 0xbfaabfebaafeababab) 10, .run [.go [] 0] 12 (bs 76 0xbfaabfebaafeababfeb) 12, .run [.go [] 0]
    12 (bs 80 0xbfaabfebaafebfaabfeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebaafebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfebaafffbfeabfeb) 12, .run [.go [] 0]
    12 (bs 92 0xbffeabfebafeabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 96 0xbffeabfebafebfbfbfeabfeb) 12, .far 0 (bs 89 0xf8fff80ffe0f83ef8fff80) [2] (bs 104
    0xfebbfeabfffafeabbfbfeabfeb), .run [.go [] 0, .ink 1 ih10] 12 (bs 68 0xfebbfeabfffafefeb) 12, .run [.go [] 0] 12 (bs 72 0xfebbfeabffffefeaeb) 12, .run [.go [] 0] 12
    (bs 76 0xfebbfeabffffefffaeb) 12, .run [.go [] 0] 12 (bs 80 0xfebbfebfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 ih3] 12 (bs 48 0xfebbfffaaaab) 12, .run [.go [] 0] 12
    (bs 52 0xfebbfffaaafeb) 12, .run [.go [] 0] 12 (bs 56 0xfebbfffbfaaaeb) 12, .run [.go [] 0] 12 (bs 60 0xfebbfffbfabfaeb) 12, .run [.go [] 0, .lev 3 mh0] 12 (bs 56
    0xfebaafeabfebab) 9, .run [.go [] 0] 12 (bs 60 0xfebaafeabfebfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebaaaebfaabfeb) 10, .run [.go [] 0] 12 (bs 84
    0xbfaabfebaaaebffeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfebabffffbfeabfeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfebbfaaabfbfeabfeb) 12, .run [.go [] 0] 12 (bs
    96 0xbfaabfebbfaabfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 60 0xbfaabfebbffeaab) 12, .run [.go [] 0] 12 (bs 64 0xbfaabfebbffeafeb) 12, .run [.go [] 0] 12
    (bs 68 0xbffeabfebaaaaaaeb) 12, .run [.go [] 0] 12 (bs 72 0xbffeabfebaaaabfaeb) 12, .run [.go [] 0] 12 (bs 76 0xbffeabfebaafeaabaeb) 12, .run [.go [] 0] 12 (bs 80
    0xbffeabfebaafeafebaeb) 12, .run [.go [] 0] 12 (bs 84 0xbffeabfebafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeabfebafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 92
    0xbffeabfebafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xbffeabfebafefeafebaebaeb) 12, .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104
    0xfebbfeabfffaaeaaaaebaebaeb), .run [.go [] 0] 12 (bs 108 0xfebbfeabfffaaeaabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xfebbfeabfffaaefeaabaebaebaeb) 12, .run [.go
    [] 0] 12 (bs 116 0xfebbfeabfffaaefeafebaebaebaeb) 12, .run [.go [] 0, .lev 8 mh0] 12 (bs 58 0x3faeffaafffefeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeffafeaafeaeb) 12,
    .run [.go [] 0] 12 (bs 66 0x3faeffafeaafffaeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 74 0x3faeffaffffefeffaeb) 12, .run [.go
    [] 0, .ink 2 ih2] 12 (bs 72 0xfebaaaabfffaafebab) 9, .run [.go [] 0] 12 (bs 76 0xfebaaaabfffaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 64 0xbfaabfebaafeabab)
    10, .run [.go [] 0] 12 (bs 68 0xbfaabfebaafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 50 0x2fffaaffaeaab) 12, .run [.go [] 0] 12 (bs 54 0x2fffaaffaeafeb) 12, .run
    [.go [] 0] 12 (bs 58 0x2fffaafffeaaaeb) 12, .run [.go [] 0] 12 (bs 62 0x2fffaafffeabfaeb) 12, .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb),
    .run [.go [] 0] 12 (bs 98 0x3faeaaaaffaeaaaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 102 0x3faeaaaaffaeaaaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 106
    0x3faeaaaaffaeaaaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaffaaaeaeaabaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaffaaaeaeafebaebaeb) 12, .run
    [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaefeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 126
    0x3faeabfafeaaffaaaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 130 0x3faeabfafeaaffaaaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134
    0x3faeabfafeaaffaaaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142
    0x3faeabfafffaaffaaaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146 0x3faeabfafffaaffaaaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150
    0x3faeabfafffaaffaaaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaefeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 174
    0x2feaaffaeabffeffaaffaaaeaeaabaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 178 0x2feaaffaeabffeffaaffaaaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182
    0x2feaaffaeabffeffaaffaaaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190
    0x2feaaffaebfaafeffaaffaaaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194 0x2feaaffaebfaafeffaaffaaaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198
    0x2feaaffaebfaafeffaaffaaaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaefeabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    206 0x2feaaffaebfafefeffaaffaaaeaeaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 210 0x2feaaffaebfafefeffaaffaaaeaeafebaebaebaebaebaebaebaeb) 12, .run [.go []
    0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaefeaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaefeabfaebaebaebaebaebaebaebaeb) 12,
    .run [.go [] 0, .lev 17 mh25] 12 (bs 56 0xbffeabfffafeab) 12]
def kd39 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 154 0x2feaafffeaaaeaaaabaeaeaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158 0x2feaafffeaaaeaaaabaeaeaefeaaaebaebaebaeb) 12, .run [.go []
    0] 12 (bs 162 0x2feaafffeaaaeaaaabaeaeaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 166 0x2feaafffeaaaeaafeabfeaeaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 170
    0x2feaafffeaaaeaafeabfeaeaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 174 0x2feaafffeaaaeaafeabfeaeaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 178
    0x2feaafffeaaaeaafeabfeaeaefeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182 0x2feaafffeaaaeaafebfafeaeaeaeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 186
    0x2feaafffeaaaeaafebfafeaeaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190 0x2feaafffeaaaeaafebfafeaeaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194
    0x2feaafffeaaaeaafebfafeaeaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198 0x2feaafffeaaaeaafebffefeaeaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    202 0x2feaafffeaaaeaafebffefeaeaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 206 0x2feaafffeaaaeaafebffefeaeaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 210 0x2feaafffeaaaeaafebffefeaeaefeabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 214 0x2feaafffeaaaffaafffbfefeaeaeaeaabaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 218 0x2feaafffeaaaffaafffbfefeaeaeaeafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 222
    0x2feaafffeaaaffaafffbfefeaeaefeaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226 0x2feaafffeaaaffaafffbfefeaeaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go
    [] 0] 12 (bs 230 0x2feaafffeaaaffafeabfbfefeaeaeaeaabaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 234
    0x2feaafffeaaaffafeabfbfefeaeaeaeafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 238 0x2feaafffeaaaffafeabfbfefeaeaefeaaaebaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 242 0x2feaafffeaaaffafeabfbfefeaeaefeabfaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 246
    0x2feaafffeaaaffafebfbfbfefeaeaeaeaabaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 250 0x2feaafffeaaaffafebfbfbfefeaeaeaeafebaebaebaebaebaebaebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 254 0x2feaafffeaaaffafebfbfbfefeaeaefeaaaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 258
    0x2feaafffeaaaffafebfbfbfefeaeaefeabfaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 21 mh55] 12 (bs 78 0x2feaafffebfafeaafeab) 12, .run [.go [] 0] 12 (bs 82
    0x2feaafffebfafeaafefeb) 12, .run [.go [] 0] 12 (bs 86 0x2feaafffebfafeafefeaeb) 12, .run [.go [] 0] 12 (bs 90 0x2feaafffebfafeafefffaeb) 12, .far 0 (bs 83
    0x3ef8fe0ffe0f83efe0f80) [4] (bs 114 0x2feaaffaeaaaefebfaaefeaeffaeb), .run [.go [] 0, .ink 2 ih6] 12 (bs 80 0xbfaabfebaaabbfafefeb) 12, .run [.go [] 0] 12 (bs 84
    0xbfaabfebaaabbffefeaeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabfebaaabbffefffaeb) 12, .run [.go [] 0, .ink 2 ih3] 12 (bs 56 0xbffeabfebaaaeb) 12, .run [.go [] 0] 12
    (bs 60 0xbffeabfebabfaeb) 12, .run [.go [] 0] 12 (bs 64 0xbffeabfffaaabaeb) 12, .run [.go [] 0] 12 (bs 68 0xbffeabfffaafebaeb) 12, .far 0 (bs 61 0xfbefbffe00fff80)
    [5] (bs 100 0xfebaaaabfebaaababaaaebaeb), .run [.go [] 0] 12 (bs 104 0xfebaaaabfebaaabababfaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfebaaaabfebaaabbfaaabaebaeb) 12,
    .run [.go [] 0] 12 (bs 112 0xfebaaaabfebaaabbfaafebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xfebaaaabfebfeaababaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 120
    0xfebaaaabfebfeaabababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xfebaaaabfebfeaabbfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfebaaaabfebfeaabbfaafebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 132 0xfebaafebfaabfeaababaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebaafebfaabfeaabababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    140 0xfebaafebfaabfeaabbfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xfebaafebfaabfeaabbfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfebaafebffeabfeaababaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebaafebffeabfeaabababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xfebaafebffeabfeaabbfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebaafebffeabfeaabbfaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xbfaabfebaafffbfeabfeaababaaaebaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 184 0xbfaabfebaafffbfeabfeaabababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xbfaabfebaafffbfeabfeaabbfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xbfaabfebaafffbfeabfeaabbfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196
    0xbfaabfebafeabfbfeabfeaababaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 200 0xbfaabfebafeabfbfeabfeaabababfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    204 0xbfaabfebafeabfbfeabfeaabbfaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 208 0xbfaabfebafeabfbfeabfeaabbfaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 212 0xbfaabfebafebfbfbfeabfeaababaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 216 0xbfaabfebafebfbfbfeabfeaabababfaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 220 0xbfaabfebafebfbfbfeabfeaabbfaaabaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 224
    0xbfaabfebafebfbfbfeabfeaabbfaafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 18 mh25] 12 (bs 56 0xbffeabfffafeab) 12]
def kd40 : Kind :=
  .slow [.run [.go [] 0, .ink 2 ih6] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd41 : Kind :=
  .slow [.run [.go [] 0, .ink 1 ih2] 12 (bs 22 0x2fefeb) 12, .run [.go [] 0] 12 (bs 34 0x3faefeaeb) 11, .run [.go [] 0] 12 (bs 38 0x3faefffaeb) 12, .run [.go [] 0] 12 (bs
    66 0x3faeaaaaffaeffaeb) 9, .run [.go [] 0, .ink 2 ih52] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd42 : Kind :=
  .slow [.run [.go [] 0, .ink 1 ih8] 12 (bs 72 0xfaffaeaaaeabfeafeb) 13, .run [.go [] 0] 12 (bs 76 0xfaffaeaaaebfaaaaaeb) 12, .run [.go [] 0] 12 (bs 80
    0xfaffaeaaaebfaaabfaeb) 12, .run [.go [] 0] 12 (bs 84 0xfaffaeaaaebfafeaabaeb) 12, .run [.go [] 0] 12 (bs 88 0xfaffaeaaaebfafeafebaeb) 12, .run [.go [] 0] 12 (bs 92
    0xfaffaeaaaebffeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 96 0xfaffaeaaaebffeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xfaffaeaaaebffefeaabaebaeb) 12, .run [.go [] 0]
    12 (bs 104 0xfaffaeaaaebffefeafebaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xfaffaeabffffbfeaaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xfaffaeabffffbfeaabfaebaebaeb)
    12, .run [.go [] 0] 12 (bs 116 0xfaffaeabffffbfefeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 120 0xfaffaeabffffbfefeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 124
    0xfaffaebfaaabfbfeaaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xfaffaebfaaabfbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132
    0xfaffaebfaaabfbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfaffaebfaaabfbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfaffaebfaabfbfbfeaaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xfaffaebfaabfbfbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfaffaebfaabfbfbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfaffaebfaabfbfbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 mh8] 12 (bs 52
    0xfaffaebffeaab) 12, .run [.go [] 0] 12 (bs 56 0xfaffaebffeafeb) 12, .run [.go [] 0] 12 (bs 60 0xfaffaffaaaaaaeb) 12, .run [.go [] 0] 12 (bs 64 0xfaffaffaaaabfaeb)
    12, .run [.go [] 0] 12 (bs 68 0xfaffaffaafeaabaeb) 12, .run [.go [] 0] 12 (bs 72 0xfaffaffaafeafebaeb) 12, .run [.go [] 0] 12 (bs 76 0xfaffaffafeaaaaebaeb) 12, .run
    [.go [] 0] 12 (bs 80 0xfaffaffafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 84 0xfaffaffafefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfaffaffafefeafebaebaeb) 12, .run
    [.go [] 0, .lev 6 mh0] 12 (bs 58 0x2feaafffabfaaab) 10, .run [.go [] 0] 12 (bs 62 0x2feaafffabfaafeb) 12, .run [.go [] 0] 12 (bs 66 0x2feafeaaaaabaaaeb) 12, .run [.go
    [] 0] 12 (bs 70 0x2feafeaaaaababfaeb) 12, .run [.go [] 0] 12 (bs 74 0x2feafeaaaabfaaabaeb) 12, .run [.go [] 0] 12 (bs 78 0x2feafeaaaabfaafebaeb) 12, .run [.go [] 0]
    12 (bs 82 0x2feafeaafeaabaaaebaeb) 12, .run [.go [] 0] 12 (bs 86 0x2feafeaafeaababfaebaeb) 12, .run [.go [] 0] 12 (bs 90 0x2feafeaafeabfaaabaebaeb) 12, .run [.go []
    0] 12 (bs 94 0x2feafeaafeabfaafebaebaeb) 12, .run [.go [] 0, .lev 6 mh13] 12 (bs 40 0xbfabffeaab) 12, .run [.go [] 0] 12 (bs 44 0xbfabffeafeb) 12, .run [.go [] 0] 12
    (bs 48 0xbfbfaaaaaaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfbfaaaabfaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfbfaafeaabaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfbfaafeafebaeb)
    12, .run [.go [] 0] 12 (bs 64 0xbfbfafeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 68 0xbfbfafeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 72 0xbfbfafefeaabaebaeb) 12, .run [.go
    [] 0] 12 (bs 76 0xbfbfafefeafebaebaeb) 12, .run [.go [] 0, .lev 6 mh0] 12 (bs 38 0x3faefefeab) 11, .run [.go [] 0] 12 (bs 42 0x3faefefefeb) 12, .run [.go [] 0] 12 (bs
    70 0x3faeaaaaeaeaefeaeb) 9, .run [.go [] 0] 12 (bs 74 0x3faeaaaaeaeaefffaeb) 12, .run [.go [] 0] 12 (bs 78 0x3faebfaaaeaffaeffaeb) 12, .run [.go [] 0] 12 (bs 82
    0x3faebfafeaaaaeaeffaeb) 12, .run [.go [] 0] 12 (bs 86 0x3faebfafebfaaaeaeffaeb) 12, .run [.go [] 0, .ink 2 ih57] 12 (bs 62 0x2feaafffebfafeab) 10, .run [.go [] 0] 12
    (bs 66 0x2feaafffebfafefeb) 12, .run [.go [] 0] 12 (bs 70 0x2feaafffebffefeaeb) 12, .run [.go [] 0] 12 (bs 74 0x2feaafffebffefffaeb) 12, .far 0 (bs 67
    0x3ef8fefff80fe0f80) [4] (bs 98 0x2feaaffaeabfaeffaaaeffaeb), .run [.go [] 0] 12 (bs 102 0x2fffaaffaebfbfeffaaaeffaeb) 12, .far 0 (bs 95 0x3ef8fefff80fff83ef8fff80)
    [2] (bs 110 0x3faeffaafffeabafeffaaaeffaeb), .run [.go [] 0] 12 (bs 114 0x3faeffaafffeabfefeffaaaeffaeb) 12, .run [.go [] 0, .ink 2 ih28] 12 (bs 72
    0xfebafeaabfebaaabab) 9, .run [.go [] 0] 12 (bs 76 0xfebafeaabfebaaabfeb) 12, .run [.go [] 0] 12 (bs 80 0xfebafeaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs
    62 0x3faebfbfaafffeab) 12, .run [.go [] 0] 12 (bs 66 0x3faebfbfaafffefeb) 12, .run [.go [] 0] 12 (bs 70 0x3faebfbfafeaafeaeb) 12, .run [.go [] 0] 12 (bs 74
    0x3faebfbfafeaafffaeb) 12, .run [.go [] 0] 12 (bs 78 0x3faebfbfafffafeffaeb) 12, .run [.go [] 0] 12 (bs 82 0x3faebfbfaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12
    (bs 72 0xbfabfabffefeaeffab) 10, .run [.go [] 0] 12 (bs 76 0xbfabfabffefeaefffeb) 12, .run [.go [] 0] 12 (bs 80 0xbfbffeafffaaeffaeaeb) 12, .run [.go [] 0] 12 (bs 84
    0xbfbffeafffaaeffaffaeb) 12, .far 0 (bs 77 0xfbe03e3f83e03fffffe) [0] (bs 76 0xabfaaaeabfaeaaffaeb), .run [.go [] 0, .ink 2 ih59] 12 (bs 18 0x3eaab) 13, .run [.go []
    0] 12 (bs 22 0x3eafeb) 12, .run [.go [] 0] 12 (bs 34 0x2feaaaaeb) 11, .run [.go [] 0] 12 (bs 38 0x2feaabfaeb) 12, .run [.go [] 0] 12 (bs 42 0x2fefeaabaeb) 12, .run
    [.go [] 0] 12 (bs 46 0x2fefeafebaeb) 12, .far 0 (bs 39 0x3efbeffffe) [0] (bs 38 0x2aaaaebaeb), .run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12, .run [.go [] 0] 12 (bs 46
    0x2feaabaebaeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafebaebaeb) 12, .run [.go [] 0, .lev 6 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run
    [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd43 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 88 0xfaeaeffaaafebaebaebaeb) 13, .run [.go [] 0] 12 (bs 92 0xfaeaeffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 96
    0xfaeaeffbfabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xbfabfbfeaeffaaaabaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 120 0xbfabfbfeaeffaaafebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 124 0xbfabfbfeaeffbfaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128 0xbfabfbfeaeffbfabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebaaaabafeaeffaaaabaebaebaebaebaeb) 11, .run [.go [] 0] 12 (bs 144 0xfebaaaabafeaeffaaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfebaaaabafeaeffbfaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebaaaabafeaeffbfabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xfebaaaabfefeaeffaaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebaaaabfefeaeffaaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164
    0xfebaaaabfefeaeffbfaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168 0xfebaaaabfefeaeffbfabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172
    0xfebaafeabfefeaeffaaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176 0xfebaafeabfefeaeffaaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xfebaafeabfefeaeffbfaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184 0xfebaafeabfefeaeffbfabfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 17 mh51] 12
    (bs 46 0x2feaaffaeaab) 10, .run [.go [] 0] 12 (bs 50 0x2feaaffaeafeb) 12, .run [.go [] 0] 12 (bs 54 0x2feaafffeaaaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feaafffeabfaeb)
    12, .far 0 (bs 51 0x3efbffefe0f80) [4] (bs 82 0x2feaaffaeaaaeaeaabaeb), .run [.go [] 0] 12 (bs 86 0x2feaaffaeaaaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 90
    0x2feaaffaeaaaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 94 0x2feaaffaeaaaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 98 0x2feaaffaffaaaeaeaabaebaeb) 12, .run [.go [] 0] 12
    (bs 102 0x2feaaffaffaaaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 106 0x2feaaffaffaaaefeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 110 0x2feaaffaffaaaefeabfaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 114 0x2fffafeaaffaaaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x2fffafeaaffaaaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 122
    0x2fffafeaaffaaaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 126 0x2fffafeaaffaaaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 130
    0x2fffafffaaffaaaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134 0x2fffafffaaffaaaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138
    0x2fffafffaaffaaaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142 0x2fffafffaaffaaaefeabfaebaebaebaebaeb) 12, .far 0 (bs 135 0x3efbefbefbefbefbffefefff8fff800f80)
    [4] (bs 166 0x2feaaffaeafeffaaffaaaeaeaabaebaebaebaebaeb), .run [.go [] 0] 12 (bs 170 0x2feaaffaeafeffaaffaaaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 174
    0x2feaaffaeafeffaaffaaaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 178 0x2feaaffaeafeffaaffaaaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182
    0x2feaaffaefefeffaaffaaaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 186 0x2feaaffaefefeffaaffaaaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190
    0x2feaaffaefefeffaaffaaaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194 0x2feaaffaefefeffaaffaaaefeabfaebaebaebaebaebaebaeb) 12, .far 0 (bs 187
    0x3efbefbefbefbefbefbefbffefefff8fff80ffefefe0f80) [4] (bs 218 0x2feaaffaeaaaeaeaefeffaaffaaaeaeaabaebaebaebaebaebaebaeb), .run [.go [] 0] 12 (bs 222
    0x2feaaffaeaaaeaeaefeffaaffaaaeaeafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226 0x2feaaffaeaaaeaeaefeffaaffaaaefeaaaebaebaebaebaebaebaebaeb) 12, .run [.go
    [] 0] 12 (bs 230 0x2feaaffaeaaaeaeaefeffaaffaaaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 17 mh25] 12 (bs 68 0xbfaabfebaaababfeb) 12, .run [.go [] 0] 12
    (bs 72 0xbfaabfebaabfaabfeb) 12, .run [.go [] 0] 12 (bs 76 0xbfaabfebaabffeabfeb) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebfebfbfeabfeb) 12, .run [.go [] 0] 12 (bs 84
    0xbfaabfebfffbfbfeabfeb) 12, .run [.go [] 0, .ink 1 ih10] 12 (bs 48 0xbffffaaaabab) 12, .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12, .run [.go [] 0] 12 (bs 56
    0xbffffaafeabfeb) 12, .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb), .run [.go [] 0, .ink 1 ih8] 12 (bs 62 0x2fffaaffaeaeafeb) 12, .run [.go [] 0]
    12 (bs 66 0x2fffaaffaefeaaaeb) 12, .run [.go [] 0] 12 (bs 70 0x2fffaaffaefeabfaeb) 12, .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb),
    .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaeaaaeaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 114
    0x3faeaaaaffaeaaaeaefeabfaebaeb) 12, .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb)
    12, .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaeaefeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 130 0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 134
    0x3faeabfafeaaffaaaeaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaeaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142
    0x3faeabfafeaaffaaaeaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146 0x3faeabfafeaaffaaaeaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 150
    0x3faeabfafffaaffaaaeaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaeaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 158
    0x3faeabfafffaaffaaaeaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 162 0x3faeabfafffaaffaaaeaefeabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 182
    0x2feaaffaeabffeffaaffaaaeaeaeaabaebaebaebaebaeb) 10, .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaeaeaeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190
    0x2feaaffaeabffeffaaffaaaeaefeaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 194 0x2feaaffaeabffeffaaffaaaeaefeabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198
    0x2feaaffaebfaafeffaaffaaaeaeaeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaeaeaeafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    206 0x2feaaffaebfaafeffaaffaaaeaefeaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 210 0x2feaaffaebfaafeffaaffaaaeaefeabfaebaebaebaebaebaebaeb) 12, .run [.go []
    0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaeaeaeaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaeaeaeafebaebaebaebaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 222 0x2feaaffaebfafefeffaaffaaaeaefeaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226
    0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 17 mh10] 12 (bs 56 0xbffeabfffafeab) 12]
def kd44 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 84 0xfebbfeaababfaebaebaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebbfeabfaaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xfebbfeabfaafebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 120 0xfebaaaababbfeaabaaaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 124 0xfebaaaababbfeaababfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 128
    0xfebaaaababbfeabfaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 132 0xfebaaaababbfeabfaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136
    0xfebafeaababbfeaabaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140 0xfebafeaababbfeaababfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144
    0xfebafeaababbfeabfaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148 0xfebafeaababbfeabfaafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 mh59] 12 (bs 42
    0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run
    [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0]
    12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36
    0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go []
    0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64
    0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb)
    12]
def kd45 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 150 0x3faeaaaaeaeffaaaeffbfbfefeffaaffbfbfeb) 9, .run [.go [] 0] 12 (bs 154 0x3faebfaaaeaeffaaaeffbfbfefeffaaffbfbfeb) 12, .run [.go [] 0,
    .ink 1 ih96] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54
    0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44
    0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run
    [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48
    0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
    .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go []
    0] 12 (bs 36 0xbffeabfeb) 12]
def kd46 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12, .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafebaebaeb) 12, .run [.go [] 0, .lev 6
    mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd47 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 88 0xfebbfeaabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 92 0xfebbfefeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 96
    0xfebbfefeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 124 0xfebaaaababbfeaaaaebaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 128 0xfebaaaababbfeaabfaebaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 132 0xfebaaaababbfefeaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 136 0xfebaaaababbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 140
    0xfebafeaababbfeaaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 144 0xfebafeaababbfeaabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 148
    0xfebafeaababbfefeaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebafeaababbfefeafebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 14 mh9] 12 (bs 42
    0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run
    [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0]
    12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36
    0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go []
    0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64
    0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb)
    12]
def kd48 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 152 0xfebbfeabfeabfeaababfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156 0xfebbfeabfeabfeabfaaabaebaebaebaebaebaeb) 12, .run [.go [] 0]
    12 (bs 160 0xfebbfeabfeabfeabfaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188 0xfebaaaababbfeabfeabfeaabaaaebaebaebaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 192
    0xfebaaaababbfeabfeabfeaababfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196 0xfebaaaababbfeabfeabfeabfaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 200
    0xfebaaaababbfeabfeabfeabfaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 204 0xfebafeaababbfeabfeabfeaabaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    208 0xfebafeaababbfeabfeabfeaababfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 212 0xfebafeaababbfeabfeabfeabfaaabaebaebaebaebaebaebaebaeb) 12, .run [.go []
    0] 12 (bs 216 0xfebafeaababbfeabfeabfeabfaafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 18 mh64] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46
    0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
    .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go []
    0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40
    0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go
    [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 mh0,
    .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd49 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 66 0x3faeabfbfefeffaeb) 11, .run [.go [] 0] 12 (bs 70 0x3faebfbfbfefeffaeb) 12, .run [.go [] 0, .ink 2 ih12] 12 (bs 42 0x2feaafffeab) 10,
    .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58
    0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 ih2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48
    0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 ih5] 12 (bs 36 0xbfaaaaaab)
    11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52
    0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb)
    12, .run [.go [] 0, .lev 5 mh0, .lev 1 mh0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def kd50 : Kind :=
  .fast [.run [.go [] 0] 12 (bs 84 0xbfaaeabfebfbfeaabfaeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaaeabfebfbfefeaabaeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaaeabfebfbfefeafebaeb)
    12, .run [.go [] 0] 12 (bs 96 0xbfaaeabfffbfbfeaaaaebaeb) 12, .run [.go [] 0] 12 (bs 100 0xbfaaeabfffbfbfeaabfaebaeb) 12, .run [.go [] 0] 12 (bs 104
    0xbfaaeabfffbfbfefeaabaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xbfaaeabfffbfbfefeafebaebaeb) 12, .run [.go [] 0, .lev 6 mh8] 12 (bs 52 0xfebbfabfeabab) 11, .run [.go
    [] 0] 12 (bs 56 0xfebbfabfeabfeb) 12, .run [.go [] 0] 12 (bs 76 0xbfaabfebaaabfeabfeb) 10, .run [.go [] 0] 12 (bs 80 0xbfaabfebafeabfeabfeb) 12, .run [.go [] 0, .ink
    1 ih14] 12 (bs 46 0x2fffaafffeab) 12] [.run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12, .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 58
    0x2fffafeaafffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12, .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs
    90 0x2feaafffeabfaeaefeffaeb), .run [.go [] 0, .ink 2 ih2] 12 (bs 64 0xbfaabfffaafebfeb) 12, .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb),
    .run [.go [] 0, .ink 1 ih5] 12 (bs 60 0xbfaabfebaaabfeb) 12, .run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 ih8] 12 (bs 46 0x2fffaafffeab)
    12] (bs 46 0x2fffaafffeab) 1 6 2

/-! The strings in front of the first run, and the packet that erases it -/

def hd0 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 191 0x2afefebfafeaaafeabfaafffabfaafeabfabffeaabaafeab, (List.flatten [gs 8, [.ink 2 ih0], gs 9, [.ink 1 ih1], gs 10, [.lev 6 mh0], gs 6, [.ink 2 ih2, .go [] 0, .go
    [] 0, .ink 1 ih3], gs 7]), bs 139 0x7faafefebfafffafeabfaffbfbfeaabbfeb, bs 149 0xfbe3fbffe03ff80fbffefffe003e0ffe0f800, o, x, v⟩
def hd1 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 153 0xbfaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 183 0x7fafeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 193
    0xfbe3fbffe03ff8fff8000fefff83e0fbfff80fff83e0f800, o, x, v⟩
def hd2 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 107 0x2afffafffafeabffebfbfaafeab, (gs 3), bs 121 0x1feabffebffebfaafffafefebfbffeb, bs 131 0x3ef8fe0ffff83e03ffe0f800f80fff800, o, x, v⟩
def hd3 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 303 0x2feaaafebfabfafffafeaabfaafffafeaaafeabfaafebfaaabfaafeabffeaaafeabaabfafeab, (List.flatten [gs 4, [.ink 2 ih3], gs 6, [.lev 4 mh18], gs 44, [.lev 23 mh14], gs
    6, [.lev 4 mh1], gs 26, [.lev 14 mh8], gs 16, [.lev 9 mh19], gs 3, [.ink 1 ih8], gs 6, [.ink 1 ih7], gs 4, [.ink 1 ih5], gs 3]), bs 113
    0x1febfaaabffebfafefffefeabffeb, bs 123 0x3ef80fff83ffff83efffe0f83e0f800, o, x, v⟩
def hd4 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 97 0xbfaaabfaafebfaafebfafeab, (List.flatten [gs 6, [.ink 2 ih28], gs 18, [.lev 10 mh1], gs 3]), bs 47 0x7ffebffefeff, bs 57 0xf80ffe003e0000, o, x, v⟩
def hd5 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 93 0xbfafeabfafefffaaeaafeab, (List.flatten [gs 4, [.ink 2 ih6]]), bs 73 0x1febfafeabfafefffbf, bs 83 0x3e0ffff83efff83e0f800, o, x, v⟩
def hd6 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 149 0xbfaafebfaaafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ih19], gs 3]), bs 123 0x7fafeabffefeaeabffefefffbfbfaff, bs 133
    0xf80f83ff8fe0fff83ef8fefff83e0f800, o, x, v⟩
def hd7 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 71 0x2fefeafffaaeaafeab, (List.flatten [gs 4, [.ink 2 ih6, .go [] 0, .go [] 0]]), bs 59 0x7fafefefeabffeb, bs 69 0xfbe03ffe0ffe0f800, o, x, v⟩
def hd8 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 131 0x2bfaabfaabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ih19], gs 4, [.ink 1 ih15], gs 7]), bs 103 0x7fbffefebfafffaeaeffbfbfeb, bs 113
    0xfbe03ff8fefe0000f83e0ffff800, o, x, v⟩
def hd9 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 251 0x2afffafffafeabffeafeaafeaafeabfabfaaaeaaabffeabfbfafeaaaeaafeab, (List.flatten [gs 4, [.ink 2 ih6], gs 5, [.lev 4 mh35], gs 44, [.lev 23 mh36], gs 26, [.lev 14
    mh2], gs 4, [.ink 1 ih30], gs 5, [.ink 2 ih3, .go [] 0]]), bs 101 0x1feabffebffebfafebfbffffbf, bs 111 0x3e0fffffe0f83e0f800f80fff800, o, x, v⟩
def hd10 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 89 0xbfaaaafefffaafebfafeab, (gs 5), bs 111 0x7fafeabfbfabbfffbfbfeaabbfeb, bs 121 0xfbe3fbffe03ff803f83ffbffe0f800, o, x, v⟩
def hd11 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 219 0x2feaabfaaaafffaafffafeaaabfbfaabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ih19], gs 4, [.ink 1 ih15], gs 12, [.ink 2 ih61, .go [] 0, .go [] 0, .ink
    1 ih8], gs 3, [.ink 1 ih3], gs 8, [.lev 5 mh0], gs 5, [.ink 2 ih3, .go [] 0]]), bs 75 0x7fafeabfbffffafeabf, bs 85 0xfbffe0fbfbe3fbffe0000, o, x, v⟩
def hd12 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 87 0x2afffafffaafffbfaafeab, (gs 3), bs 101 0x1feabffebffeabffefebfbffeb, bs 111 0x3ef8fe0ffff80fff800f80fff800, o, x, v⟩
def hd13 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 247 0x2afffaaabfaabfaabfafebfaaabfafebfaaafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ih19], gs 6, [.ink 1 ih20], gs 5, [.ink 1 ih14], gs 10, [.ink 2
    ih12], gs 6, [.lev 4 mh0], gs 8, [.ink 2 ih7], gs 6, [.ink 2 ih2], gs 3, [.ink 1 ih8], gs 3, [.ink 1 ih6], gs 6, [.ink 2 ih6], gs 10, [.lev 6 mh0, .go [] 0]]), bs 47
    0x7fafeabfbfbf, bs 57 0xf83ffbffe0f800, o, x, v⟩
def hd14 (o : Bool) (x : B) (v : Turn) : MoreC :=
  ⟨bs 197 0xabffebffebfaaafeabffebfaafffafeaabfbfbffeffaafeab, (List.flatten [gs 6, [.ink 2 ih6], gs 28, [.lev 15 mh38], gs 5]), bs 179
    0x7faafffafffafefeafffbffefffaaabaeaebfffbfbfeb, bs 189 0xfbe03ffbf80fe000fff800ffff80ffffe0f800f80fff800, o, x, v⟩

/-! The strings.  even, odd: the numbers of words of the blocks, the first run first.  Runs without a word here can have any length. -/

/-- Gap 1225: even, even. -/
def more0 : MoreC := hd0 false bt1
  ⟨[1, 1, 1, 1, 1], 0, bs 318 0x2abfebbfbfebaeabfefeffaebbfabbfebaeaabbfebaefeabbfbffeffaaabaafebfefeffaaaeffaeb, (List.flatten [[.ink 2 ih9, .go [] 0, .go [1] 0], gs 14,
    [.lev 9 mh1], gs 7, [.ink 1 ih10], gs 22, [.lev 12 mh2, .go [] 0, .go [1, 1] 0, .go [] 0, .ink 1 ih3], gs 10, [.lev 6 mh0], gs 9, [.go [1, 1, 1, 0] 2], gs 28, [.lev
    20 mh3], gs 4, [.lev 3 mh4], gs 4, [.lev 3 mh0, .lev 1 mh0, .go [1] 2, .go [1] 2, .go [] 0]]), [1], bs 50 0x3ffffaaffaaff, bs 44 0x7c7ffc7ffc0, 2, bs 60
    0xfebbfeabfeabfeb⟩
/-- Gap 1225: odd, even. -/
def more1 : MoreC := hd0 true bt1
  ⟨[1, 1, 1, 1, 1], 0, bs 316 0xaaffaefeffaebaaffbfbfebaefeaeffaebaaaeffaebaaabbfbffeffaaabaafebfefeffaaaeffaeb, (List.flatten [[.ink 2 ih9], gs 16, [.lev 9 mh1], gs 7,
    [.ink 1 ih10], gs 9, [.ink 2 ih12], gs 6, [.ink 2 ih6], gs 6, [.go [1] 0, .go [1] 0, .go [] 0, .go [] 0, .go [1, 1, 1, 0] 2], gs 4, [.ink 2 ih13, .go [1] 2, .ink 1
    ih8], gs 3]), [1], bs 60 0xfffaaabfebbffeb, bs 54 0x1f7c07f7f07c1f, 1, bs 62 0x2febfaaffaeffaeb⟩
/-- Gap 1225: even, odd. -/
def more2 : MoreC := hd0 false bt2
  ⟨[1, 1, 1, 1, 1], 0, bs 320 0xaaffaefeffaebaaffbfbfebaefeaeffaebbfabbfebaefeabbfbffeffaaabaafebfefeffaaaeffaeb, (List.flatten [[.ink 2 ih9, .go [] 0, .go [1] 0], gs 14,
    [.lev 9 mh1], gs 4, [.go [1, 1, 1, 1, 1, 0] 2, .go [] 0, .go [] 0, .ink 1 ih10], gs 16, [.lev 9 mh0, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .ink 1 ih8], gs 4, [.ink
    1 ih5, .go [] 0, .go [] 0, .ink 1 ih8], gs 3, [.ink 1 ih8], gs 4, [.ink 1 ih8], gs 5]), [1], bs 152 0xffffeaababbffefeaffaffffeabbfafeabfaeb, bs 146
    0x1f7df7ffc1f7f07c0001f1ffffc07f7f7ffc0, 2, bs 162 0x3faeffaaaffaeffabfaaafebbfaaefeabaaaebaeb⟩
/-- Gap 1225: odd, odd. -/
def more3 : MoreC := hd0 true bt2
  ⟨[1, 1, 1, 1, 1], 0, bs 318 0x2abfebbfbfebaeabfefeffaebbfabbfebaefeaeffaebaaabbfbffeffaaabaafebfefeffaaaeffaeb, (List.flatten [[.ink 2 ih9], gs 16, [.lev 9 mh1], gs 7,
    [.ink 1 ih10], gs 9, [.ink 2 ih12], gs 5, [.go [1] 0, .ink 2 ih6], gs 3, [.go [1] 0, .go [] 0, .ink 2 ih3], gs 16, [.lev 9 mh8], gs 3, [.ink 1 ih3], gs 3, [.go [1, 1,
    1, 0] 2, .lev 3 mh0, .go [] 0, .go [] 0, .ink 1 ih8], gs 30, [.lev 16 mh11, .go [] 0, .go [1, 3] 2, .go [] 0]]), [1], bs 74 0x3ffffafffaaaeaeaeff, bs 68
    0x7c7f7f7f7ffc007c0, 4, bs 100 0xbfaabfebabfbfeaabababbfeb⟩
/-- Gap 1229: even. -/
def more4 : MoreC := hd1 false bt3
  ⟨[1, 1, 1, 1, 1], 0, bs 366 0x2feffaaffaefeffaebaaaeffaaffbfbfebaeaabbfebaefebfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 ih19], gs 5, [.go
    [1] 0, .ink 1 ih20], gs 3, [.ink 1 ih8], gs 10, [.lev 6 mh0], gs 7, [.go [1] 0], gs 16, [.lev 13 mh12], gs 4, [.ink 1 ih21], gs 5, [.go [1] 0], gs 3, [.ink 1 ih22],
    gs 7, [.go [1, 1, 1, 2] 2], gs 8, [.lev 9 mh1], gs 9, [.ink 2 ih23], gs 9]), [1], bs 90 0x3ffebfbffeffbfabfaebaeb, bs 84 0x7df7df7dffffc07fffc1f, 1, bs 92
    0xbfaaeabfbfeaaaaebaebaeb⟩
/-- Gap 1229: odd. -/
def more5 : MoreC := hd1 true bt3
  ⟨[1, 1, 1, 1, 1], 0, bs 364 0xbfbfeabfebbfbfebaeaabbfeabfefeffaebaaaeffaebaabfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 ih19], gs 5, [.go
    [1, 1] 0, .ink 1 ih20], gs 3, [.ink 1 ih8], gs 10, [.lev 6 mh0], gs 5, [.go [1] 0, .lev 4 mh13], gs 10, [.ink 1 ih25], gs 5, [.go [1] 0], gs 38, [.lev 23 mh14], gs 3,
    [.go [1, 1, 1, 2] 2], gs 3, [.ink 1 ih26, .go [] 0, .go [] 0, .ink 1 ih5], gs 22, [.lev 12 mh15, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .go [] 1, .go [1] 2, .go [1]
    3], gs 6, [.go [] 1, .ink 2 ih27], gs 3, [.go [1] 2, .ink 1 ih10, .go [] 0, .go [] 0, .go [] 1], gs 4, [.ink 1 ih7, .go [] 0, .go [] 0, .go [] 1, .ink 1 ih6, .go []
    0, .go [1] 2, .go [] 0, .go [] 1, .ink 1 ih2], gs 3]), [1], bs 36 0xffffefeff, bs 30 0x1f01ffc0, 2, bs 46 0x3faeffbfbfeb⟩
/-- Gap 1324 and 359: even, even, even. -/
def more6 : MoreC := hd2 false bt6
  ⟨[1, 1, 1, 1, 1], 0, bs 278 0x2fefebfebaafeabbfebaeabfefeffaaaeffaebfffafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 6, [.ink 2
    ih18], gs 3, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 ih7], gs 8, [.ink 2 ih7], gs 3, [.go [1, 1] 0, .ink 1 ih10], gs 23, [.go [1, 1, 2] 2], gs 27, [.go [1] 3, .lev
    27 mh16], gs 3, [.ink 1 ih8], gs 6, [.ink 2 ih6, .go [] 0, .go [] 0, .lev 2 mh0], gs 3]), [1], bs 46 0x3ffeabfaafeb, bs 40 0x7df7ffdfff, 0, bs 40 0xaaaeaabaeb⟩
/-- Gap 1324 and 359: odd, even, even. -/
def more7 : MoreC := hd2 true bt6
  ⟨[1, 1, 1, 1, 1], 0, bs 276 0xbfbfaffaeabfaaeffaebaaffbfbfeafebfeabfeaafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 6, [.ink 2 ih18],
    gs 6, [.ink 2 ih7], gs 8, [.lev 5 mh5], gs 4, [.ink 1 ih15], gs 4, [.ink 2 ih3, .go [1] 0, .go [] 0, .go [1, 1] 0, .ink 1 ih2], gs 6, [.go [2] 2, .ink 2 ih25], gs 7,
    [.go [1] 3, .go [] 0, .go [] 0, .ink 2 ih31, .go [] 0]]), [1], bs 64 0xfffaafebfafffaff, bs 58 0x1f01f001f07dfff, 1, bs 66 0x3faeabffeffaabfeb⟩
/-- Gap 1324 and 359: even, odd, even. -/
def more8 : MoreC := hd2 false bt7
  ⟨[1, 1, 1, 1, 1], 0, bs 198 0x2abfefeffaaaeffaebfffafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 6, [.ink 2 ih18], gs 3, [.go [1, 1]
    0, .go [] 0, .go [] 0, .ink 2 ih7], gs 8, [.ink 2 ih7], gs 3]), [0, 3], bs 84 0xafffafebfaafefeffaaff, bs 80 0x7c7ffc07ff7ffc1f7fff, 0, bs 80 0xaabfaaeaabbfbfeabfeb⟩
/-- Gap 1324 and 359: odd, odd, even. -/
def more9 : MoreC := hd2 true bt7
  ⟨[1, 1, 1, 1, 1], 0, bs 196 0xaaffbfbfeafebfeabfeaafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 6, [.ink 2 ih18], gs 6, [.ink 2 ih7],
    gs 8, [.lev 5 mh5], gs 4, [.ink 1 ih15], gs 4, [.ink 2 ih3, .go [1] 2, .go [] 0, .go [1] 3, .ink 1 ih2], gs 3, [.ink 1 ih8], gs 5, [.go [] 1, .lev 4 mh0, .go [] 0,
    .go [1] 2, .go [] 0, .go [] 1, .ink 1 ih2], gs 3]), [1], bs 36 0xffffefeff, bs 30 0x1f01ffc0, 2, bs 46 0x3faeffbfbfeb⟩
/-- Gap 1324 and 359: even, even, odd. -/
def more10 : MoreC := hd2 false bt9
  ⟨[1, 1, 1, 1, 1], 0, bs 278 0x2fefebfebaafeabbfebaeabfefeffaaaeffaebfffafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 6, [.ink 2
    ih18], gs 3, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 ih7], gs 8, [.ink 2 ih7], gs 3, [.go [1, 1] 0, .ink 1 ih10], gs 23, [.go [1, 1, 2] 2], gs 27, [.go [1] 3, .lev
    27 mh16], gs 3, [.ink 1 ih8], gs 6, [.ink 2 ih6, .go [] 0, .go [] 0, .lev 2 mh0], gs 3]), [1], bs 46 0x3ffeabfaafeb, bs 40 0x7df7ffdfff, 0, bs 40 0xaaaeaabaeb⟩
/-- Gap 1324 and 359: odd, even, odd. -/
def more11 : MoreC := hd2 true bt9
  ⟨[1, 1, 1, 1, 1], 0, bs 276 0xbfbfaffaeabfaaeffaebaaffbfbfeafebfeabfeaafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 6, [.ink 2 ih18],
    gs 6, [.ink 2 ih7], gs 8, [.lev 5 mh5], gs 4, [.ink 1 ih15], gs 4, [.ink 2 ih3, .go [1] 0, .go [] 0, .go [1, 1] 0, .ink 1 ih2], gs 6, [.go [2] 2, .ink 2 ih25], gs 7,
    [.go [1] 3, .go [] 0, .go [] 0, .ink 2 ih31, .go [] 0]]), [1], bs 64 0xfffaafebfafffaff, bs 58 0x1f01f001f07dfff, 1, bs 66 0x3faeabffeffaabfeb⟩
/-- Gap 1324 and 359: even, odd, odd. -/
def more12 : MoreC := hd2 false bt10
  ⟨[1, 1, 1, 1, 1], 0, bs 198 0x2abfefeffaaaeffaebfffafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 6, [.ink 2 ih18], gs 3, [.go [1, 1]
    0, .go [] 0, .go [] 0, .ink 2 ih7], gs 8, [.ink 2 ih7], gs 3]), [0, 3], bs 84 0xafffafebfaafefeffaaff, bs 80 0x7c7ffc07ff7ffc1f7fff, 0, bs 80 0xaabfaaeaabbfbfeabfeb⟩
/-- Gap 1324 and 359: odd, odd, odd. -/
def more13 : MoreC := hd2 true bt10
  ⟨[1, 1, 1, 1, 1], 0, bs 196 0xaaffbfbfeafebfeabfeaafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 6, [.ink 2 ih18], gs 6, [.ink 2 ih7],
    gs 8, [.lev 5 mh5], gs 4, [.ink 1 ih15], gs 4, [.ink 2 ih3, .go [1] 2, .go [] 0, .go [1] 3, .ink 1 ih2], gs 3, [.ink 1 ih8], gs 5, [.go [] 1, .lev 4 mh0, .go [] 0,
    .go [1] 2, .go [] 0, .go [] 1, .ink 1 ih2], gs 3]), [1], bs 36 0xffffefeff, bs 30 0x1f01ffc0, 2, bs 46 0x3faeffbfbfeb⟩
/-- Gap 206: even, even. -/
def more14 : MoreC := hd3 false bt12
  ⟨[1, 1, 1, 1, 1], 0, bs 194 0x2feaeffaebaaaeffaebbfafebfaaeaafeabaabfabafeffaeb, (List.flatten [gs 4, [.ink 2 ih7], gs 4, [.ink 2 ih6], gs 6, [.ink 2 ih6], gs 3, [.go [1]
    0], gs 12, [.lev 9 mh8], gs 24, [.lev 13 mh8, .go [] 0, .go [1] 0, .ink 1 ih8], gs 19, [.go [1] 0, .lev 11 mh20], gs 3, [.go [0] 2, .go [] 1, .go [] 0, .go [] 1, .ink
    1 ih12], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩
/-- Gap 206: odd, even. -/
def more15 : MoreC := hd3 true bt12
  ⟨[1, 1, 1, 1, 1], 0, bs 192 0xbfabbfebaeaabbfebaeaafebfaaeaafeabaabfabafeffaeb, (List.flatten [gs 4, [.ink 2 ih7], gs 4, [.ink 2 ih6], gs 6, [.ink 2 ih6], gs 15, [.go [1]
    0, .lev 9 mh8], gs 3, [.go [1] 0, .go [1] 0, .go [] 0, .go [] 0, .go [2, 3] 2, .ink 2 ih0, .go [] 0, .go [] 0, .ink 1 ih5, .go [] 0]]), [1], bs 64 0xffffeabfffafeabf,
    bs 58 0x1f7ffc1f007ffc0, 5, bs 98 0x3faeaaaaffaeaaaefeabaaaeb⟩
/-- Gap 206: even, odd. -/
def more16 : MoreC := hd3 false bt13
  ⟨[1, 1, 1, 1, 1], 0, bs 196 0xbfabbfebaefeaeffaebbfafebfaaeaafeabaabfabafeffaeb, (List.flatten [gs 4, [.ink 2 ih7], gs 4, [.ink 2 ih6], gs 6, [.ink 2 ih6], gs 3, [.go [1]
    0], gs 12, [.lev 9 mh8], gs 5, [.go [1] 0], gs 18, [.lev 13 mh8, .go [] 0, .go [] 0, .ink 1 ih8], gs 3, [.go [1] 0], gs 3, [.go [1, 2, 3] 2], gs 3, [.go [] 1], gs 23,
    [.go [1] 2], gs 7]), [1], bs 266 0x3faffbffebfeabfeabfefeaefebfeabfaafebaebaebaebaebaebaebaebaebaebaeb, bs 260
    0x7df7df7df7df7df7df7df7df7df7df7df7ffdfff01f7f07ff1fff1fff01f1fc1f, 1, bs 268 0xbfbfaeaaffaaffaaffbfabbfaffaaaeaabaebaebaebaebaebaebaebaebaebaebaeb⟩
/-- Gap 206: odd, odd. -/
def more17 : MoreC := hd3 true bt13
  ⟨[1, 1, 1, 1, 1], 0, bs 194 0x2feaeffaebbfabbfebaeaafebfaaeaafeabaabfabafeffaeb, (List.flatten [gs 4, [.ink 2 ih7], gs 4, [.ink 2 ih6], gs 6, [.ink 2 ih6], gs 15, [.go
    [1] 0, .lev 9 mh8], gs 3, [.go [1, 1] 0, .go [] 0, .go [2, 3] 2], gs 6, [.ink 2 ih32], gs 9]), [1], bs 96 0xffffebfaafebfbfabfaebaeb, bs 90 0x1f7df7df7ffff07dfff07c0,
    4, bs 122 0x2feaaffaeaaaeabfaaeaaaaebaebaeb⟩
/-- Gap 23: even, even. -/
def more18 : MoreC := hd4 false bt15
  ⟨[1, 1, 1, 1, 1, 1, 1], 0, bs 130 0x2feffbfbfebaeaabbfebaeafeffbfbfeb, (List.flatten [[.go [] 0, .go [1] 0, .ink 1 ih12], gs 4, [.go [1, 2] 2, .ink 2 ih8], gs 31, [.go []
    1], gs 16, [.lev 25 mh23, .go [] 0, .go [1] 2, .lev 2 mh13], gs 9]), [1], bs 62 0x3ffffbfabfaebaeb, bs 56 0x7df7df7dffffc0, 2, bs 72 0xfebbfeaaaaebaebaeb⟩
/-- Gap 23: odd, even. -/
def more19 : MoreC := hd4 true bt15
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 132 0xbfbfefeffaebaaaeffaebbffeffbfbfeb, (List.flatten [[.go [1] 0, .go [] 0, .go [1] 0, .ink 1 ih12], gs 3, [.go [1] 0, .go [] 0, .go [] 0,
    .go [1, 2] 2, .ink 2 ih2], gs 6, [.ink 2 ih2], gs 4, [.ink 1 ih33], gs 5, [.go [] 1, .lev 4 mh13], gs 3]), [1], bs 36 0xffffefeff, bs 30 0x1f01ffc0, 2, bs 46
    0x3faeffbfbfeb⟩
/-- Gap 23: even, odd. -/
def more20 : MoreC := hd4 false bt16
  ⟨[1, 1, 1, 1, 1, 1, 1], 0, bs 132 0xbfbfefeffaebbfabbfebaeafeffbfbfeb, (List.flatten [[.go [] 0, .go [1] 0, .ink 1 ih12, .go [] 0, .go [1, 2] 2], gs 3, [.ink 2 ih8], gs
    5, [.ink 2 ih6], gs 4, [.ink 2 ih6], gs 4, [.ink 2 ih6, .go [] 0]]), [1], bs 32 0xfffbfabf, bs 26 0x1f7ffff, 0, bs 26 0x2aaaaeb⟩
/-- Gap 23: odd, odd. -/
def more21 : MoreC := hd4 true bt16
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 134 0x2feffbfbfebaefeaeffaebbffeffbfbfeb, (List.flatten [[.go [1] 0, .go [] 0, .go [1] 0, .ink 1 ih12], gs 3, [.go [1, 1, 2] 2], gs 3, [.ink 2
    ih2], gs 6, [.ink 2 ih2], gs 3, [.ink 1 ih8], gs 4, [.ink 1 ih2], gs 4]), [1], bs 86 0x3faffbffefefffaefebfeb, bs 80 0x7df01f7f00007ff1fc1f, 2, bs 96
    0xfebbfabfffbfebabbfaffaeb⟩
/-- Gap 233: even, even. -/
def more22 : MoreC := hd1 false bt18
  ⟨[1, 1, 1, 1, 1], 0, bs 408 0xbfbfeabfefeaeaeffaafebfefeffaebbfbfaffbfbfebaeaabbfebaefebfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 ih19],
    gs 5, [.go [1] 0, .ink 1 ih20], gs 3, [.ink 1 ih8], gs 10, [.lev 6 mh0], gs 7, [.go [1] 0], gs 16, [.lev 13 mh12], gs 4, [.ink 1 ih21], gs 5, [.go [1, 1] 0], gs 5,
    [.ink 1 ih38], gs 4, [.lev 3 mh0, .go [] 0, .go [1, 1] 0, .ink 1 ih6, .go [] 0, .ink 1 ih5, .go [1] 0, .go [] 0, .go [1] 0, .ink 1 ih8, .go [] 0, .go [1, 2] 2], gs
    15, [.go [] 1, .lev 10 mh24], gs 7, [.go [] 1, .lev 5 mh0], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩
/-- Gap 233: odd, even. -/
def more23 : MoreC := hd1 true bt18
  ⟨[1, 1, 1, 1, 1], 0, bs 406 0x2feffaaffbfababbfeabfaffbfbfebaefefebfefeffaebaaaeffaebaabfaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 ih19],
    gs 5, [.go [1, 1] 0, .ink 1 ih20], gs 3, [.ink 1 ih8], gs 10, [.lev 6 mh0], gs 5, [.go [1] 0, .lev 4 mh13], gs 10, [.ink 1 ih25], gs 5, [.go [1, 1] 0], gs 38, [.lev
    23 mh14, .go [] 0, .go [] 0, .go [1, 1, 1] 0], gs 4, [.ink 1 ih39], gs 8, [.lev 5 mh13], gs 6, [.ink 2 ih14], gs 4, [.lev 3 mh4], gs 7, [.go [1, 2] 2], gs 8, [.lev 9
    mh8], gs 3]), [1], bs 44 0xffffebfaaff, bs 38 0x1f1fff07c0, 4, bs 70 0x2feaaffaeaaaeabfeb⟩
/-- Gap 261: even, even, even. -/
def more24 : MoreC := hd5 false bt21
  ⟨[1, 1, 1, 1, 1], 0, bs 270 0x2fefebfebbfabbfebaeabfefeffaaffbfbfebaefeaeffaebbfafeabaafeabaafeaeb, (List.flatten [gs 5, [.ink 2 ih36, .go [] 0, .go [1] 0], gs 4, [.go
    [1] 0, .go [] 0, .go [1] 0, .ink 2 ih44], gs 3, [.ink 1 ih8], gs 5, [.ink 2 ih3], gs 5, [.ink 2 ih3], gs 4, [.ink 2 ih3, .go [1] 0, .go [] 0]]), [1, 1, 1, 2, 3], bs
    102 0x2fefebfebbfabbfffafffefeff, bs 98 0x1f01ffdfc07f007f01fdf001f, 5, bs 138 0x3faeaabfaefeaebababbfffaeffabbfbfeb⟩
/-- Gap 261: odd, even, even. -/
def more25 : MoreC := hd5 true bt21
  ⟨[1, 1, 1, 1, 1], 0, bs 268 0xbfbfaffaefeaeffaebaaffbfbfeabfefeffaebbfabbfebaeaafeabaafeabaafeaeb, (List.flatten [gs 5, [.ink 2 ih36], gs 8, [.ink 2 ih46], gs 7, [.go [1,
    1] 0], gs 32, [.lev 21 mh27], gs 9, [.go [1] 0, .lev 6 mh0], gs 15, [.go [1] 0], gs 24, [.lev 21 mh28, .go [] 0, .ink 1 ih15]]), [1, 1, 1, 2, 3], bs 88
    0xbfbfaffaefeaefffefefff, bs 84 0x7c7f7f7f007f01fdf001f, 5, bs 124 0xfebaaafebbfabaeaeaeffabababbfeb⟩
/-- Gap 261: even, odd, even. -/
def more26 : MoreC := hd5 false bt22
  ⟨[1, 1, 1, 1, 1], 0, bs 270 0x2fefebfebbfabbfebaeabfefeffaaffbfbfebaefeaeffaebbfafeabaafeabaafeaeb, (List.flatten [gs 5, [.ink 2 ih36, .go [] 0, .go [1] 0], gs 4, [.go
    [1] 0, .go [] 0, .go [1] 0, .ink 2 ih44], gs 3, [.ink 1 ih8], gs 5, [.ink 2 ih3], gs 5, [.ink 2 ih3], gs 4, [.ink 2 ih3, .go [1] 0, .go [] 0]]), [1, 1, 1, 2, 3], bs
    102 0x2fefebfebbfabbfffafffefeff, bs 98 0x1f01ffdfc07f007f01fdf001f, 5, bs 138 0x3faeaabfaefeaebababbfffaeffabbfbfeb⟩
/-- Gap 261: odd, odd, even. -/
def more27 : MoreC := hd5 true bt22
  ⟨[1, 1, 1, 1, 1], 0, bs 268 0xbfbfaffaefeaeffaebaaffbfbfeabfefeffaebbfabbfebaeaafeabaafeabaafeaeb, (List.flatten [gs 5, [.ink 2 ih36], gs 8, [.ink 2 ih46], gs 7, [.go [1,
    1] 0], gs 32, [.lev 21 mh27], gs 9, [.go [1] 0, .lev 6 mh0], gs 15, [.go [1] 0], gs 24, [.lev 21 mh28, .go [] 0, .ink 1 ih15]]), [1, 1, 1, 2, 3], bs 88
    0xbfbfaffaefeaefffefefff, bs 84 0x7c7f7f7f007f01fdf001f, 5, bs 124 0xfebaaafebbfabaeaeaeffabababbfeb⟩
/-- Gap 261: even, even, odd. -/
def more28 : MoreC := hd5 false bt24
  ⟨[1, 1, 1, 1, 1], 0, bs 270 0x2fefebfebbfabbfebaeabfefeffaaffbfbfebaefeaeffaebbfafeabaafeabaafeaeb, (List.flatten [gs 5, [.ink 2 ih36, .go [] 0, .go [1] 0], gs 4, [.go
    [1] 0, .go [] 0, .go [1] 0, .ink 2 ih44], gs 3, [.ink 1 ih8], gs 5, [.ink 2 ih3], gs 5, [.ink 2 ih3], gs 4, [.ink 2 ih3, .go [1] 0, .go [] 0]]), [1, 1, 1, 2, 3], bs
    102 0x2fefebfebbfabbfffafffefeff, bs 98 0x1f01ffdfc07f007f01fdf001f, 5, bs 138 0x3faeaabfaefeaebababbfffaeffabbfbfeb⟩
/-- Gap 261: odd, even, odd. -/
def more29 : MoreC := hd5 true bt24
  ⟨[1, 1, 1, 1, 1], 0, bs 268 0xbfbfaffaefeaeffaebaaffbfbfeabfefeffaebbfabbfebaeaafeabaafeabaafeaeb, (List.flatten [gs 5, [.ink 2 ih36], gs 8, [.ink 2 ih46], gs 7, [.go [1,
    1] 0], gs 32, [.lev 21 mh27], gs 9, [.go [1] 0, .lev 6 mh0], gs 15, [.go [1] 0], gs 24, [.lev 21 mh28, .go [] 0, .ink 1 ih15]]), [1, 1, 1, 2, 3], bs 88
    0xbfbfaffaefeaefffefefff, bs 84 0x7c7f7f7f007f01fdf001f, 5, bs 124 0xfebaaafebbfabaeaeaeffabababbfeb⟩
/-- Gap 261: even, odd, odd. -/
def more30 : MoreC := hd5 false bt25
  ⟨[1, 1, 1, 1, 1], 0, bs 270 0x2fefebfebbfabbfebaeabfefeffaaffbfbfebaefeaeffaebbfafeabaafeabaafeaeb, (List.flatten [gs 5, [.ink 2 ih36, .go [] 0, .go [1] 0], gs 4, [.go
    [1] 0, .go [] 0, .go [1] 0, .ink 2 ih44], gs 3, [.ink 1 ih8], gs 5, [.ink 2 ih3], gs 5, [.ink 2 ih3], gs 4, [.ink 2 ih3, .go [1] 0, .go [] 0]]), [1, 1, 1, 2, 3], bs
    102 0x2fefebfebbfabbfffafffefeff, bs 98 0x1f01ffdfc07f007f01fdf001f, 5, bs 138 0x3faeaabfaefeaebababbfffaeffabbfbfeb⟩
/-- Gap 261: odd, odd, odd. -/
def more31 : MoreC := hd5 true bt25
  ⟨[1, 1, 1, 1, 1], 0, bs 268 0xbfbfaffaefeaeffaebaaffbfbfeabfefeffaebbfabbfebaeaafeabaafeabaafeaeb, (List.flatten [gs 5, [.ink 2 ih36], gs 8, [.ink 2 ih46], gs 7, [.go [1,
    1] 0], gs 32, [.lev 21 mh27], gs 9, [.go [1] 0, .lev 6 mh0], gs 15, [.go [1] 0], gs 24, [.lev 21 mh28, .go [] 0, .ink 1 ih15]]), [1, 1, 1, 2, 3], bs 88
    0xbfbfaffaefeaefffefefff, bs 84 0x7c7f7f7f007f01fdf001f, 5, bs 124 0xfebaaafebbfabaeaeaeffabababbfeb⟩
/-- Gap 312: even, even. -/
def more32 : MoreC := hd6 false bt27
  ⟨[1, 1, 1, 1, 1], 0, bs 518 0x2abfebbfbfeabfebbfbfebaefeffaaffbfababbfebaaffaefefebfefeffaeabfefeaeffaaffaefeffbfbfebaeaabbfebaefebfaaeaabbfffaaebfabbfefefebfeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 1 ih20, .go [] 0, .go [] 0, .go [1] 0], gs 3, [.ink 1 ih14], gs 5, [.go [1] 0, .ink 2 ih2], gs 3, [.ink 1 ih8], gs 6, [.ink 2
    ih6], gs 3, [.go [1, 1, 1, 1] 0], gs 24, [.lev 15 mh29, .go [] 0, .go [1, 1, 1, 1] 0], gs 8, [.lev 6 mh0], gs 6, [.ink 1 ih10], gs 6, [.ink 1 ih50], gs 4, [.ink 1
    ih15], gs 9, [.go [1, 1, 1] 0], gs 16, [.lev 14 mh30], gs 5, [.ink 2 ih3, .go [] 0, .go [1, 1, 1, 1, 1, 0] 2], gs 11, [.ink 2 ih51], gs 6, [.ink 2 ih10], gs 10, [.lev
    6 mh8, .lev 1 mh0], gs 5, [.ink 1 ih10, .go [] 0, .go [] 0, .go [] 1, .ink 1 ih8], gs 21]), [1], bs 122 0x3fffffefeffbfabfaebaebaebaebaeb, bs 116
    0x7df7df7df7df7df7dffffc07ff000, 4, bs 148 0xbffeabfebabbfbfeaaaaebaebaebaebaebaeb⟩
/-- Gap 312: odd, even. -/
def more33 : MoreC := hd6 true bt27
  ⟨[1, 1, 1, 1, 1], 0, bs 516 0xaaffaefeffaaffaefeffaebbfbfeabfefeaeaeffaeabfebbfbfaffbfbfebaaffbfabbfeabfebbfbfefeffaebaaaeffaebaabfaaeaabbfffaaebfabbfefefebfeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 1 ih20, .go [] 0, .go [] 0, .go [1] 0], gs 3, [.ink 1 ih14], gs 6, [.ink 2 ih2], gs 3, [.ink 1 ih8], gs 5, [.go [1, 1, 1] 0,
    .ink 2 ih6], gs 3, [.ink 1 ih15], gs 8, [.ink 2 ih12, .lev 1 mh0], gs 4, [.ink 1 ih2, .go [] 0, .go [] 0, .lev 2 mh0], gs 3, [.ink 1 ih8, .go [] 0, .go [1] 0], gs 3,
    [.ink 1 ih2], gs 7, [.ink 2 ih2], gs 6, [.ink 2 ih2, .go [] 0, .go [1, 1, 1] 0, .ink 1 ih3], gs 8, [.lev 6 mh0], gs 5, [.go [1, 1, 1] 0, .ink 2 ih7], gs 3, [.ink 1
    ih8], gs 5, [.go [1, 1, 1, 1, 0] 2], gs 36, [.lev 22 mh31], gs 6, [.ink 2 ih6], gs 6, [.ink 2 ih7], gs 5]), [1, 3], bs 86 0x3faaefffaafffefeffaaff, bs 88
    0x7c7ffc07ff7f07c7f01fff, 0, bs 88 0xfefeffaaababbfbfeabfeb⟩
/-- Gap 312: even, odd. -/
def more34 : MoreC := hd6 false bt28
  ⟨[1, 1, 1, 1, 1], 0, bs 520 0xaaffaefeffaaffaefeffaebbfbfeabfefeaeaeffaeabfebbfbfaffbfbfebaaffbfabbfeabfebbfbfefeffaebbfabbfebaefebfaaeaabbfffaaebfabbfefefebfeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 1 ih20, .go [] 0, .go [] 0, .go [1] 0], gs 3, [.ink 1 ih14], gs 5, [.go [1] 0, .ink 2 ih2], gs 3, [.ink 1 ih8], gs 5, [.go
    [1, 1, 1] 0, .ink 2 ih6], gs 24, [.lev 13 mh8], gs 8, [.lev 5 mh0], gs 5, [.go [1] 0], gs 11, [.go [1] 0], gs 12, [.lev 16 mh32], gs 5, [.go [1, 1, 1] 0], gs 9, [.ink
    2 ih54], gs 16, [.lev 9 mh0], gs 3, [.ink 1 ih15], gs 4, [.ink 1 ih5], gs 5, [.go [1, 1, 1, 1, 1, 1, 1, 1, 0] 2], gs 28, [.lev 18 mh33], gs 7, [.ink 1 ih7], gs 10,
    [.ink 2 ih12], gs 20, [.lev 11 mh1], gs 3]), [1, 3], bs 116 0xfeabbffeabfeabfaabffffeabfaff, bs 118 0x1f01f7ffc07f7fff07c7ffc7f01fff, 0, bs 118
    0x2bfbfeffafeaaaeabfaeffaafebfeb⟩
/-- Gap 312: odd, odd. -/
def more35 : MoreC := hd6 true bt28
  ⟨[1, 1, 1, 1, 1], 0, bs 518 0x2abfebbfbfeabfebbfbfebaefeffaaffbfababbfebaaffaefefebfefeffaeabfefeaeffaaffaefeffbfbfebaefeaeffaebaabfaaeaabbfffaaebfabbfefefebfeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 1 ih20, .go [] 0, .go [] 0, .go [1] 0], gs 3, [.ink 1 ih14], gs 5, [.go [1] 0, .ink 2 ih2], gs 3, [.ink 1 ih8], gs 6, [.ink 2
    ih6, .go [] 0, .go [] 0, .go [1] 0, .ink 1 ih15], gs 4, [.go [1, 1, 1] 0], gs 6, [.ink 2 ih55], gs 6, [.go [1] 0, .go [] 0, .go [] 0, .ink 1 ih17, .go [] 0, .go [1,
    1, 1, 1] 0], gs 5, [.go [1, 1, 1] 0], gs 4, [.ink 2 ih56], gs 4, [.ink 1 ih2], gs 8, [.ink 2 ih10], gs 15, [.go [1, 1, 1, 1, 1, 0] 2, .lev 9 mh8], gs 6, [.ink 2 ih2],
    gs 3, [.ink 1 ih8], gs 24, [.lev 13 mh8], gs 7, [.ink 3 ih14], gs 10, [.ink 2 ih1], gs 7, [.ink 1 ih7, .go [] 0, .go [1] 2], gs 5, [.ink 1 ih7], gs 3]), [1], bs 66
    0x3ffeabfaefeabffeb, bs 60 0x7df01fff7f01fff, 0, bs 60 0xafeffabafeffaeb⟩
/-- Gap 382: even. -/
def more36 : MoreC := hd7 false bt29
  ⟨[1, 1, 1, 1, 1], 0, bs 252 0xaaffaaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaefeabbfabafeffaeb, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih7], gs 3, [.go [1] 0, .go [1] 0,
    .go [] 0, .go [] 0, .ink 2 ih2], gs 8, [.ink 2 ih12, .lev 1 mh0], gs 15, [.go [1, 1, 1] 0, .lev 10 mh1], gs 16, [.lev 9 mh1], gs 3, [.ink 1 ih8], gs 3]), [1, 1, 0, 3,
    3], bs 110 0x2abfeabfebbffebafffffffefeff, bs 106 0x1f01ffc01fc7f7f07c07c7f07ff, 0, bs 106 0x2ffffeafeffaaaeaeffabbfbfeb⟩
/-- Gap 382: odd. -/
def more37 : MoreC := hd7 true bt29
  ⟨[1, 1, 1, 1, 1], 0, bs 250 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaabbfabafeffaeb, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih7], gs 3, [.go [1] 0, .go [] 0,
    .go [] 0, .go [1] 0, .ink 2 ih2], gs 4, [.go [1] 0], gs 4, [.ink 2 ih60, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 ih15], gs 8, [.ink 2 ih12, .go [] 0,
    .go [] 0, .go [1, 1] 0], gs 3, [.go [0, 3] 2, .ink 1 ih7], gs 8]), [1], bs 154 0x3ffeafefeaebaafffebfaaffffefeffaaaeaeff, bs 148
    0x7c7f7f7ffc07ff0007ffc1f7f07df7c7f07ff, 0, bs 148 0xbfabbfebfeabbfbffefebabbfbfeaababbfeb⟩
/-- Gap 405: even. -/
def more38 : MoreC := hd8 false bt14
  ⟨[1, 1, 1, 1, 1], 0, bs 158 0x2feffbfbfebaeaffbfabaafeffababbfefeffaeb, (List.flatten [gs 3, [.go [1, 2] 2, .ink 2 ih61], gs 4, [.ink 1 ih8], gs 3, [.ink 1 ih8], gs 4,
    [.ink 1 ih2], gs 3, [.ink 1 ih5], gs 5, [.go [] 1], gs 3, [.go [] 1, .ink 1 ih40], gs 4, [.go [1] 2, .ink 2 ih6, .go [] 0]]), [1], bs 26 0x3ffeabf, bs 20 0x7dfff, 0,
    bs 20 0xaaaeb⟩
/-- Gap 405: odd. -/
def more39 : MoreC := hd8 true bt14
  ⟨[1, 1, 1, 1], 0, bs 160 0xbfbfefeffaebbfffbfabaafeffababbfefeffaeb, (List.flatten [gs 3, [.go [1] 0, .ink 2 ih61], gs 4, [.ink 1 ih8, .go [] 0, .go [1, 2] 2, .ink 1
    ih8], gs 15]), [1], bs 136 0xfebfefffbfabbfeaabbfaafebaebaebaeb, bs 130 0x1f7df7df7df7dfff7f7ffc7f07ff1fc1f, 1, bs 138 0x2feabbfefeaeffaaaeaeaabaebaebaebaeb⟩
/-- Gap 41: even. -/
def more40 : MoreC := hd9 false bt30
  ⟨[1, 1, 1, 1, 1], 0, bs 458 0x2abfeabfebaebaefeffbfbfefeffbfbfeaabbfebaefeffaebaaffaefeaeffaebbfbfaffbfbfebaefeaeffaebfffafeaaaeaafebfaaeaaafeaeb, (List.flatten [gs 7,
    [.ink 2 ih12], gs 21, [.go [1, 1, 1] 0, .lev 12 mh8], gs 4, [.ink 2 ih6], gs 6, [.ink 2 ih36], gs 6, [.ink 2 ih2], gs 3, [.ink 1 ih8], gs 3, [.go [1] 0, .ink 1 ih2],
    gs 9, [.ink 1 ih63, .go [] 0, .go [1, 1, 1, 1] 0], gs 4, [.ink 1 ih64], gs 4, [.ink 1 ih2], gs 3, [.ink 1 ih5], gs 4, [.ink 1 ih2, .go [] 0, .go [] 0, .go [1] 0], gs
    7, [.go [1] 0, .ink 1 ih65], gs 34, [.lev 18 mh37], gs 28, [.lev 15 mh38], gs 6, [.lev 4 mh0], gs 6, [.go [1] 2, .ink 2 ih0], gs 4, [.ink 1 ih15, .go [] 0]]), [1], bs
    38 0x3ffebfbfbf, bs 32 0x7c1ffc1f, 1, bs 40 0xbfaaefeaeb⟩
/-- Gap 41: odd. -/
def more41 : MoreC := hd9 true bt30
  ⟨[1, 1, 1, 1, 1], 0, bs 456 0xaaffaaffaebaebbfbfefeffbfbfefeffaaaeffaebbfbfebaeabfebbfabbfebaefefebfefeffaebbffebfeabfeaafeaaaeaafebfaaeaaafeaeb, (List.flatten [gs 7,
    [.ink 2 ih12], gs 22, [.lev 12 mh8], gs 4, [.ink 2 ih6, .go [] 0, .go [1] 0], gs 11, [.ink 2 ih66, .go [] 0, .go [1, 1, 1, 1, 1, 1] 0], gs 6, [.ink 1 ih67], gs 24,
    [.lev 13 mh39], gs 4, [.lev 3 mh0], gs 4, [.ink 1 ih2], gs 4, [.ink 1 ih8], gs 7, [.ink 2 ih7], gs 4, [.ink 2 ih3], gs 8, [.lev 6 mh0], gs 5, [.go [1] 0], gs 14,
    [.lev 11 mh1], gs 5, [.ink 1 ih6, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 ih15], gs 8, [.ink 2 ih12], gs 3, [.ink 1 ih3], gs 12, [.lev 7 mh40], gs 9, [.go [1,
    0] 2, .lev 6 mh0], gs 13, [.go [1] 2], gs 7, [.go [] 1, .lev 12 mh41], gs 3]), [1], bs 36 0xffffefeff, bs 30 0x1f01ffc0, 2, bs 46 0x3faeffbfbfeb⟩
/-- Gap 498: even, even. -/
def more42 : MoreC := hd10 false bt32
  ⟨[1, 1, 1, 1, 1], 0, bs 248 0xaafebfefeffaebbfabbfebaeaabbfebaefefebabfaeffaeaefeffaaaeffaeb, (List.flatten [[.ink 2 ih60], gs 3, [.go [1] 0, .ink 1 ih8], gs 6, [.ink 1
    ih10], gs 3, [.ink 1 ih8], gs 14, [.lev 8 mh5], gs 4, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 ih2], gs 6, [.ink 2 ih2, .go [] 0, .go [] 0, .go [1, 0] 2, .ink 1 ih8],
    gs 11, [.ink 2 ih68, .go [] 0, .go [2] 2, .ink 1 ih3], gs 3, [.go [] 1], gs 7, [.ink 2 ih69], gs 3, [.go [] 1, .ink 2 ih3, .go [] 0, .go [1] 2, .go [] 0, .go [] 0,
    .go [] 1], gs 4, [.ink 2 ih7, .go [] 0, .go [] 0, .go [] 1, .ink 1 ih6, .go [] 0, .go [1] 2, .go [] 0, .go [] 1, .ink 1 ih2], gs 3]), [1], bs 36 0xffffefeff, bs 30
    0x1f01ffc0, 2, bs 46 0x3faeffbfbfeb⟩
/-- Gap 498: odd, even. -/
def more43 : MoreC := hd10 true bt32
  ⟨[1, 1, 1, 1, 1], 0, bs 246 0x2abfaffbfbfebaefeaeffaebaaaeffaebaafebabfaeffaeaefeffaaaeffaeb, (List.flatten [[.ink 2 ih60], gs 4, [.ink 1 ih8, .go [] 0, .go [1] 0], gs 3,
    [.go [1] 0, .ink 1 ih10], gs 5, [.ink 1 ih70], gs 7, [.go [1, 1] 0], gs 8, [.lev 9 mh1], gs 13, [.ink 2 ih17, .go [] 0, .go [] 0, .lev 2 mh0], gs 7, [.ink 2 ih2], gs
    4, [.ink 2 ih6, .go [] 0, .go [] 0, .go [1] 2], gs 3, [.ink 2 ih7, .go [] 0]]), [1], bs 28 0xfffafff, bs 22 0x1f001f, 1, bs 30 0x2fffbfeb⟩
/-- Gap 498: even, odd. -/
def more44 : MoreC := hd10 false bt33
  ⟨[1, 1, 1, 1, 1], 0, bs 250 0x2abfaffbfbfebaefeaeffaebbfabbfebaefefebabfaeffaeaefeffaaaeffaeb, (List.flatten [[.ink 2 ih60], gs 3, [.go [1] 0, .ink 1 ih8], gs 5, [.go [1,
    1] 0, .ink 1 ih10], gs 3, [.ink 1 ih8], gs 9, [.go [1, 0] 2], gs 12, [.lev 12 mh2], gs 3, [.ink 1 ih8], gs 5, [.ink 1 ih2], gs 8, [.ink 2 ih12], gs 6, [.ink 1 ih12,
    .go [] 0, .go [] 1, .go [] 0, .ink 1 ih3], gs 5]), [1], bs 80 0xffffeabffefffeabfaeb, bs 74 0x1f7df7ffc1fdfff07c0, 4, bs 106 0x2feaaffaeaaaeafebabaaaebaeb⟩
/-- Gap 498: odd, odd. -/
def more45 : MoreC := hd10 true bt33
  ⟨[1, 1, 1, 1, 1], 0, bs 248 0xaafebfefeffaebbfabbfebaefeaeffaebaafebabfaeffaeaefeffaaaeffaeb, (List.flatten [[.ink 2 ih60], gs 4, [.ink 1 ih8, .go [] 0, .go [1] 0], gs 3,
    [.go [1] 0, .ink 1 ih10], gs 4, [.go [1, 1] 0, .ink 1 ih70, .go [] 0, .go [1, 0] 2], gs 7, [.ink 2 ih64, .go [] 0, .go [] 0, .lev 2 mh0], gs 3]), [2], bs 78
    0x3fbfaefefffafffbffeb, bs 78 0x1f7c7f7ffdfdf7f07c1f, 1, bs 86 0x2febfaaeaebabaaaeffaeb⟩
/-- Gap 74: even. -/
def more46 : MoreC := hd11 false bt34
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 150 0x2feffbfbfeaabbfebaeffaaaeffaefeabaaaeb, (List.flatten [gs 3, [.go [1] 0], gs 27, [.go [2] 2, .lev 18 mh44], gs 4, [.ink 2 ih3], gs 26,
    [.lev 15 mh45, .go [] 0, .go [] 1], gs 8, [.lev 6 mh18, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7]), [1], bs 90 0x3ffffaaffbfabfaebaebaeb, bs 84
    0x7df7df7df7dffffc7ffc0, 2, bs 100 0xfebbfeabfeaaaaebaebaebaeb⟩
/-- Gap 74: odd. -/
def more47 : MoreC := hd11 true bt34
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 148 0xbfbfefeffaaaeffaebabaaaeffaefeabaaaeb, (List.flatten [gs 19, [.go [1, 1, 2] 2], gs 12, [.lev 18 mh44], gs 24, [.lev 13 mh8], gs 6, [.ink
    2 ih8], gs 5]), [1], bs 110 0x3ffffbfbfafebffeffaeaefebfeb, bs 104 0x7df01f7f7f07f7ffc007c1ffc0, 2, bs 120 0xfebbfefefffbfeafebababbfaffaeb⟩
/-- Gap 745: even, even, even, even. -/
def more48 : MoreC := hd12 false bt38
  ⟨[1, 1, 1, 1, 1], 0, bs 518 0x2feffbfbfebaaffbfbfebaaffbfbfebaefeaeffaebaaffaaffaaffaaffaaffaeabfebaaffaebbfbfefeffaaaeffaebaaaeffaebfffaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 9, [.go [1, 1] 0], gs 19, [.go [1] 0, .lev 16 mh47], gs 24, [.lev 13 mh8, .go [] 0, .go [1] 0], gs 4, [.ink 2
    ih8], gs 9, [.ink 2 ih10], gs 24, [.lev 13 mh8], gs 3, [.ink 1 ih6], gs 5, [.ink 1 ih36], gs 9, [.ink 2 ih7], gs 5, [.go [1] 0, .ink 2 ih2], gs 4, [.ink 1 ih15], gs
    4, [.ink 2 ih3], gs 10, [.lev 6 mh0], gs 8, [.lev 5 mh0], gs 3, [.go [1, 1] 0, .lev 3 mh0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 ih8], gs 3, [.go [1] 0, .ink 2 ih6,
    .go [] 0, .go [1] 0], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 12 mh48], gs 3, [.go [1] 0], gs 3, [.ink 1 ih12], gs 8, [.lev 5 mh0], gs 5, [.go [1] 0], gs 12, [.lev
    10 mh39, .go [] 0, .go [] 0, .lev 2 mh0, .go [1] 0, .go [] 0, .go [] 0, .go [1, 2] 2, .ink 1 ih2], gs 5]), [1], bs 86 0x3ffeaaaafefefffeabfaeb, bs 80
    0x7df7dfff07f7f7ffdfff, 0, bs 80 0xaaaeaabfebabaaaebaeb⟩
/-- Gap 745: odd, even, even, even. -/
def more49 : MoreC := hd12 true bt38
  ⟨[1, 1, 1, 1, 1], 0, bs 516 0xbfbfefeffaeabfefeffaeabfefeffaebbfabbfebaeabfeabfeabfeabfeabfebaaffaeabfebaefeffbfbfeaabbfebaeafebfeabfeaaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 30, [.lev 16 mh47], gs 3, [.go [1] 0, .ink 2 ih3], gs 9, [.go [1] 0, .lev 7 mh1, .go [] 0, .go [] 0, .ink 1 ih8],
    gs 41, [.go [1] 0, .lev 22 mh49], gs 5, [.go [1, 1, 1, 1] 0, .ink 2 ih2], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 ih15], gs 5, [.go [1] 0], gs 20, [.lev 14 mh2],
    gs 4, [.ink 2 ih6], gs 5, [.go [1, 1, 1] 0, .lev 4 mh0], gs 8, [.ink 2 ih10], gs 3, [.ink 1 ih78], gs 10, [.lev 6 mh0], gs 8, [.lev 5 mh0], gs 5, [.go [1] 0], gs 3,
    [.go [2] 2], gs 8, [.lev 10 mh39, .go [] 0, .go [] 0, .lev 2 mh0], gs 4, [.ink 1 ih2], gs 5]), [1], bs 54 0x3ffebfbfabfaeb, bs 48 0x7df7dffffc1f, 1, bs 56
    0xbfaaeaaaaebaeb⟩
/-- Gap 745: even, odd, even, even. -/
def more50 : MoreC := hd12 false bt39
  ⟨[1, 1, 1, 1, 1], 0, bs 520 0xbfbfefeffaeabfefeffaeabfefeffaebbfabbfebaeabfeabfeabfeabfeabfebaaffaeabfebaefeffbfbfeaabbfebaefeaeffaebfffaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 9, [.go [1, 1, 1] 0], gs 19, [.go [1] 0, .lev 16 mh47], gs 24, [.lev 13 mh8], gs 3, [.ink 1 ih5], gs 3, [.ink 1
    ih8], gs 8, [.ink 2 ih46], gs 4, [.ink 1 ih5], gs 8, [.lev 5 mh0], gs 10, [.lev 6 mh0], gs 3, [.go [1] 0], gs 12, [.lev 9 mh38, .go [] 0, .go [1] 0, .lev 2 mh0], gs
    5, [.go [1] 0, .ink 2 ih2], gs 3, [.ink 1 ih5], gs 3, [.go [1] 0, .ink 1 ih2], gs 3, [.ink 1 ih5], gs 3, [.go [1, 1] 0, .ink 1 ih2], gs 3, [.go [1] 0, .go [] 0, .go
    [] 0, .go [1, 1, 1] 0, .ink 1 ih10], gs 24, [.lev 13 mh8, .go [] 0, .go [1, 2] 2, .ink 1 ih8], gs 22, [.lev 12 mh8], gs 10, [.lev 6 mh0], gs 10, [.lev 6 mh13], gs 10,
    [.lev 6 mh0], gs 5]), [1], bs 98 0x3ffeaaaafefefffffbfabbfeb, bs 92 0x7df1fc1ffc007f7f7ffdfff, 0, bs 92 0xaaaefeabfebbfefeaeffaeb⟩
/-- Gap 745: odd, odd, even, even. -/
def more51 : MoreC := hd12 true bt39
  ⟨[1, 1, 1, 1, 1], 0, bs 518 0x2feffbfbfebaaffbfbfebaaffbfbfebaefeaeffaebaaffaaffaaffaaffaaffaeabfebaaffaebbfbfefeffaaaeffaebbffebfeabfeaaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 29, [.go [1, 1] 0, .lev 16 mh47], gs 4, [.ink 2 ih3], gs 8, [.lev 6 mh34], gs 8, [.ink 1 ih80], gs 5, [.ink 2 ih6,
    .go [] 0, .go [1, 1] 0], gs 3, [.ink 1 ih2], gs 7, [.ink 2 ih2], gs 6, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 ih12], gs 6, [.lev 4 mh0], gs 3, [.go [1] 0, .go []
    0, .go [1] 0, .ink 1 ih10], gs 4, [.go [1] 0, .go [] 0, .go [1, 1] 0, .ink 1 ih31], gs 10, [.lev 6 mh0], gs 4, [.ink 1 ih8], gs 4, [.ink 1 ih81], gs 7, [.go [1, 1]
    0], gs 3, [.go [1, 2] 2], gs 20, [.lev 17 mh51, .go [] 0]]), [1], bs 74 0x3ffeaaaafefeffaefff, bs 68 0x7c07f07f7f7ffdfff, 0, bs 68 0xaaaeaabfebfebbfeb⟩
/-- Gap 745: even, even, odd, even. -/
def more52 : MoreC := hd12 false bt41
  ⟨[1, 1, 1, 1, 1], 0, bs 632
    0xbfabbfefeffaaffbfbfebaeabfebbfabbfebaeabfaffaefeffbfbfefefebfebaaffaefeffaebaaffbfbfebaeabfeabfebaaffaebbfbfefeffaaaeffaebaaaeffaebfffaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 9, [.go [1, 1] 0], gs 19, [.go [1] 0, .lev 16 mh47], gs 24, [.lev 13 mh8, .go [] 0, .go [1] 0], gs 4, [.ink 2
    ih8], gs 9, [.ink 2 ih10], gs 24, [.lev 13 mh8], gs 3, [.ink 1 ih6], gs 5, [.ink 1 ih36], gs 9, [.ink 2 ih7], gs 5, [.go [1] 0, .ink 2 ih2], gs 4, [.ink 1 ih15], gs
    4, [.ink 2 ih3], gs 10, [.lev 6 mh0, .go [] 0, .go [1] 0, .lev 2 mh0], gs 3, [.go [1] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 ih2, .go [] 0, .go [1, 1, 1] 0], gs 4,
    [.ink 2 ih2, .go [] 0, .go [1, 1, 1, 1] 0, .ink 1 ih8], gs 6, [.ink 1 ih10], gs 7, [.ink 1 ih10, .go [] 0, .go [] 0, .lev 2 mh0], gs 27, [.lev 15 mh52, .go [] 0, .go
    [1] 0], gs 9, [.go [1, 1, 1] 0], gs 24, [.lev 19 mh53, .go [] 0, .go [] 0, .lev 2 mh0], gs 9, [.go [1] 0], gs 12, [.lev 12 mh48], gs 4, [.ink 2 ih6, .go [] 0, .go [2,
    3] 2], gs 8, [.lev 6 mh0, .go [] 0, .go [] 1], gs 5, [.go [1] 2, .ink 2 ih7, .go [] 0, .go [1] 2], gs 5, [.ink 1 ih10, .go [] 0, .go [] 0, .lev 2 mh0], gs 9]), [1],
    bs 78 0x3ffffafffbfabfaebaeb, bs 72 0x7df7df7dffffc007c0, 4, bs 104 0xbfaabfebabfbfeaaaaebaebaeb⟩
/-- Gap 745: odd, even, odd, even. -/
def more53 : MoreC := hd12 true bt41
  ⟨[1, 1, 1, 1, 1], 0, bs 630
    0x2feaeffbfbfeabfefeffaebaaffaefeaeffaebaafebfebbfbfefeffbfbfaffaeabfebbfbfebaeabfefeffaebaaffaaffaeabfebaefeffbfbfeaabbfebaeafebfeabfeaaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 30, [.lev 16 mh47], gs 3, [.go [1] 0, .ink 2 ih3], gs 9, [.go [1] 0, .lev 7 mh1, .go [] 0, .go [] 0, .ink 1 ih8],
    gs 41, [.go [1] 0, .lev 22 mh49], gs 5, [.go [1] 0, .ink 2 ih2], gs 3, [.ink 1 ih5, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 ih2, .go [] 0, .go [1, 1, 1, 1]
    0], gs 4, [.go [1, 1, 1, 1] 0, .ink 1 ih83], gs 7, [.ink 2 ih2], gs 5, [.ink 2 ih3], gs 4, [.lev 3 mh0], gs 4, [.ink 1 ih55], gs 9, [.go [1] 0, .lev 6 mh13], gs 5,
    [.go [1, 1, 1, 1] 0], gs 16, [.lev 12 mh2], gs 3, [.ink 1 ih8], gs 46, [.lev 24 mh54], gs 6, [.ink 2 ih6], gs 6, [.lev 4 mh0], gs 5, [.go [2, 3] 2, .go [] 0, .go []
    0, .ink 2 ih12, .go [] 0]]), [1], bs 56 0xffffeabfefefff, bs 50 0x1f001ffc7ffc0, 2, bs 66 0x3faeffafebfabbfeb⟩
/-- Gap 745: even, odd, odd, even. -/
def more54 : MoreC := hd12 false bt42
  ⟨[1, 1, 1, 1, 1], 0, bs 634
    0x2feaeffbfbfeabfefeffaebaaffaefeaeffaebaafebfebbfbfefeffbfbfaffaeabfebbfbfebaeabfefeffaebaaffaaffaeabfebaefeffbfbfeaabbfebaefeaeffaebfffaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 9, [.go [1, 1, 1] 0], gs 19, [.go [1] 0, .lev 16 mh47], gs 24, [.lev 13 mh8], gs 3, [.ink 1 ih5], gs 3, [.ink 1
    ih8], gs 8, [.ink 2 ih46], gs 4, [.ink 1 ih5], gs 8, [.lev 5 mh0], gs 10, [.lev 6 mh0], gs 3, [.go [1] 0], gs 12, [.lev 9 mh38, .go [] 0, .go [1] 0, .lev 2 mh0, .go
    [] 0, .go [1] 0], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 12 mh48, .go [] 0, .go [1, 1, 1] 0], gs 8, [.go [1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 ih84], gs 15,
    [.go [1, 1] 0, .ink 2 ih85], gs 9, [.ink 2 ih10], gs 4, [.go [1] 0, .ink 2 ih6], gs 3, [.go [1] 0], gs 3, [.go [1, 1] 0, .ink 1 ih86], gs 3, [.go [1] 0], gs 3, [.ink
    1 ih10], gs 7, [.ink 2 ih2], gs 8, [.ink 2 ih12], gs 8, [.lev 5 mh0], gs 6, [.go [1] 0, .ink 2 ih2], gs 5, [.ink 2 ih3], gs 3, [.go [2, 3] 2], gs 12, [.lev 9 mh1], gs
    11]), [1], bs 124 0xffffebffeaabbfebabbfaafebaebaeb, bs 118 0x1f7df7df7dfff7f7f007f7ffc007c0, 4, bs 150 0x2feaafffeaaaeaaaabaeaeaeaeaabaebaebaeb⟩
/-- Gap 745: odd, odd, odd, even. -/
def more55 : MoreC := hd12 true bt42
  ⟨[1, 1, 1, 1, 1], 0, bs 632
    0xbfabbfefeffaaffbfbfebaeabfebbfabbfebaeabfaffaefeffbfbfefefebfebaaffaefeffaebaaffbfbfebaeabfeabfebaaffaebbfbfefeffaaaeffaebbffebfeabfeaaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 29, [.go [1, 1] 0, .lev 16 mh47], gs 4, [.ink 2 ih3], gs 8, [.lev 6 mh34], gs 8, [.ink 1 ih80], gs 5, [.ink 2 ih6,
    .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 ih2], gs 7, [.ink 2 ih2], gs 7, [.ink 2 ih87, .go [] 0, .go [] 0, .lev 2 mh0, .go [1] 0, .go [] 0, .go
    [] 0, .go [1, 1, 1] 0, .ink 1 ih2], gs 3, [.go [1, 1, 1, 1] 0], gs 5, [.ink 2 ih7], gs 5, [.go [1] 0], gs 28, [.lev 18 mh56], gs 3, [.ink 1 ih8], gs 17, [.go [1] 0],
    gs 27, [.go [1, 1, 1] 0, .lev 24 mh57], gs 6, [.ink 2 ih2], gs 3, [.ink 1 ih5], gs 6, [.ink 1 ih12], gs 4, [.lev 3 mh0], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 1
    ih16], gs 4, [.ink 1 ih88], gs 4, [.go [1] 0], gs 3, [.go [] 1], gs 3, [.ink 2 ih0], gs 4, [.go [1] 2, .ink 2 ih3], gs 3]), [1], bs 44 0xfffabfbffeb, bs 38
    0x1f7c7f07ff, 0, bs 38 0x2feaeffaeb⟩
/-- Gap 745: even, even, even, odd. -/
def more56 : MoreC := hd12 false bt45
  ⟨[1, 1, 1, 1, 1], 0, bs 476 0xaaffbfbfebaaffbfbfebaefeaeffaebaaffaaffaaffaaffaaffaeabfebaaffaebbfbfefeffaaaeffaebaaaeffaebfffaaeafeffafeffaafeaeffaeb, (List.flatten [[.go
    [] 0, .go [] 0, .ink 2 ih6], gs 9, [.go [1, 1] 0], gs 19, [.go [1] 0, .lev 16 mh47], gs 24, [.lev 13 mh8, .go [] 0, .go [1] 0], gs 4, [.ink 2 ih8], gs 9, [.ink 2
    ih10], gs 24, [.lev 13 mh8], gs 3, [.ink 1 ih6], gs 5, [.ink 1 ih36], gs 9, [.ink 2 ih7], gs 5, [.go [1] 0, .ink 2 ih2], gs 4, [.ink 1 ih15], gs 4, [.ink 2 ih3], gs
    10, [.lev 6 mh0], gs 8, [.lev 5 mh0], gs 3, [.go [1, 1] 0, .lev 3 mh0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 ih8], gs 3, [.go [1] 0, .ink 2 ih6, .go [] 0, .go [1] 0],
    gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 12 mh48], gs 3, [.go [1] 0], gs 3, [.ink 1 ih12], gs 8, [.lev 5 mh0], gs 5, [.go [1] 0], gs 12, [.lev 10 mh39, .go [] 0,
    .go [] 0, .lev 2 mh0, .go [0] 2, .go [] 0, .go [] 0]]), [1], bs 40 0xfffafefeff, bs 34 0x1f01ffc1f, 1, bs 42 0x2feabbfbfeb⟩
/-- Gap 745: odd, even, even, odd. -/
def more57 : MoreC := hd12 true bt45
  ⟨[1, 1, 1, 1, 1], 0, bs 474 0x2abfefeffaeabfefeffaebbfabbfebaeabfeabfeabfeabfeabfebaaffaeabfebaefeffbfbfeaabbfebaeafebfeabfeaaaeafeffafeffaafeaeffaeb, (List.flatten [[.go
    [] 0, .go [] 0, .ink 2 ih6], gs 30, [.lev 16 mh47], gs 3, [.go [1] 0, .ink 2 ih3], gs 9, [.go [1] 0, .lev 7 mh1, .go [] 0, .go [] 0, .ink 1 ih8], gs 41, [.go [1] 0,
    .lev 22 mh49], gs 5, [.go [1, 1, 1, 1] 0, .ink 2 ih2], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .ink 2 ih15], gs 5, [.go [1] 0], gs 20, [.lev 14 mh2], gs 4, [.ink 2
    ih6], gs 5, [.go [1, 1, 1] 0, .lev 4 mh0], gs 8, [.ink 2 ih10], gs 3, [.ink 1 ih78], gs 10, [.lev 6 mh0], gs 8, [.lev 5 mh0], gs 5, [.go [0] 2], gs 3, [.go [] 1], gs
    7, [.go [] 1, .lev 10 mh39], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩
/-- Gap 745: even, odd, even, odd. -/
def more58 : MoreC := hd12 false bt46
  ⟨[1, 1, 1, 1, 1], 0, bs 478 0x2abfefeffaeabfefeffaebbfabbfebaeabfeabfeabfeabfeabfebaaffaeabfebaefeffbfbfeaabbfebaefeaeffaebfffaaeafeffafeffaafeaeffaeb, (List.flatten
    [[.go [] 0, .go [] 0, .ink 2 ih6], gs 9, [.go [1, 1, 1] 0], gs 19, [.go [1] 0, .lev 16 mh47], gs 24, [.lev 13 mh8], gs 3, [.ink 1 ih5], gs 3, [.ink 1 ih8], gs 8,
    [.ink 2 ih46], gs 4, [.ink 1 ih5], gs 8, [.lev 5 mh0], gs 10, [.lev 6 mh0], gs 3, [.go [1] 0], gs 12, [.lev 9 mh38, .go [] 0, .go [1] 0, .lev 2 mh0], gs 5, [.go [1]
    0, .ink 2 ih2], gs 3, [.ink 1 ih5], gs 3, [.go [1] 0, .ink 1 ih2], gs 3, [.ink 1 ih5], gs 3, [.go [1, 1] 0, .ink 1 ih2], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1,
    1, 0] 2, .ink 1 ih10], gs 24, [.lev 13 mh8, .go [] 0]]), [1], bs 104 0xfebffeffaeffafeabfeabfaaff, bs 98 0x1f1fff7ffc7ffc1f1fc1fdfff, 0, bs 98
    0x2afebfebaaabaaffaaaeabfeb⟩
/-- Gap 745: odd, odd, even, odd. -/
def more59 : MoreC := hd12 true bt46
  ⟨[1, 1, 1, 1, 1], 0, bs 476 0xaaffbfbfebaaffbfbfebaefeaeffaebaaffaaffaaffaaffaaffaeabfebaaffaebbfbfefeffaaaeffaebbffebfeabfeaaaeafeffafeffaafeaeffaeb, (List.flatten [[.go
    [] 0, .go [] 0, .ink 2 ih6], gs 29, [.go [1, 1] 0, .lev 16 mh47], gs 4, [.ink 2 ih3], gs 8, [.lev 6 mh34], gs 8, [.ink 1 ih80], gs 5, [.ink 2 ih6, .go [] 0, .go [1,
    1] 0], gs 3, [.ink 1 ih2], gs 7, [.ink 2 ih2], gs 6, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 ih12], gs 6, [.lev 4 mh0], gs 3, [.go [1] 0, .go [] 0, .go [1] 0, .ink
    1 ih10], gs 4, [.go [1] 0, .go [] 0, .go [1, 1] 0, .ink 1 ih31], gs 10, [.lev 6 mh0], gs 4, [.ink 1 ih8], gs 4, [.ink 1 ih81], gs 7, [.go [1, 0] 2], gs 3]), [1], bs
    98 0x3fafffbfebbfefeafebaebaeb, bs 92 0x7df7df7df7ffff1fc1fdfff, 0, bs 92 0xabfaeaeffaaaabaebaebaeb⟩
/-- Gap 745: even, even, odd, odd. -/
def more60 : MoreC := hd12 false bt48
  ⟨[1, 1, 1, 1, 1], 0, bs 740
    0xaafebfebbfbfebaeaababbfefeffaefeffaaaeffaebaaffbfbfebaaffbfbfebaeabfaffaefeffbfbfefefebfebaaffaefeffaebaaffbfbfebaeabfeabfebaaffaebbfbfefeffaaaeffaebaaaeffaebfffaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 9, [.go [1, 1] 0], gs 19, [.go [1] 0, .lev 16 mh47], gs 24, [.lev 13 mh8, .go [] 0, .go [1] 0], gs 4, [.ink 2
    ih8], gs 9, [.ink 2 ih10], gs 24, [.lev 13 mh8], gs 3, [.ink 1 ih6], gs 5, [.ink 1 ih36], gs 9, [.ink 2 ih7], gs 5, [.go [1] 0, .ink 2 ih2], gs 4, [.ink 1 ih15], gs
    4, [.ink 2 ih3], gs 10, [.lev 6 mh0, .go [] 0, .go [1] 0, .lev 2 mh0], gs 3, [.go [1] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 2 ih2, .go [] 0, .go [1, 1, 1] 0], gs 4,
    [.ink 2 ih2, .go [] 0, .go [1, 1, 1, 1] 0, .ink 1 ih8], gs 6, [.ink 1 ih10], gs 7, [.ink 1 ih10, .go [] 0, .go [] 0, .lev 2 mh0], gs 27, [.lev 15 mh52, .go [] 0, .go
    [1] 0], gs 25, [.go [1] 0], gs 4, [.lev 17 mh53], gs 4, [.ink 1 ih5], gs 3, [.go [1] 0, .go [1, 1] 0], gs 8, [.ink 2 ih90], gs 5, [.go [1, 1, 1] 0], gs 49, [.go [0]
    2], gs 3, [.go [2] 2], gs 20, [.lev 41 mh58], gs 6, [.lev 4 mh0, .go [] 0, .go [] 1], gs 5, [.ink 1 ih91], gs 5, [.go [1] 2, .ink 2 ih6], gs 3]), [1], bs 44
    0xfffabfbffeb, bs 38 0x1f7c7f07ff, 0, bs 38 0x2feaeffaeb⟩
/-- Gap 745: odd, even, odd, odd. -/
def more61 : MoreC := hd12 true bt48
  ⟨[1, 1, 1, 1, 1], 0, bs 738
    0x2abfaffaefeffaebaaaeaeffbfbfebbfbfeaabbfebaeabfefeffaeabfefeffaebaafebfebbfbfefeffbfbfaffaeabfebbfbfebaeabfefeffaebaaffaaffaeabfebaefeffbfbfeaabbfebaeafebfeabfeaaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 30, [.lev 16 mh47], gs 3, [.go [1] 0, .ink 2 ih3], gs 9, [.go [1] 0, .lev 7 mh1, .go [] 0, .go [] 0, .ink 1 ih8],
    gs 41, [.go [1] 0, .lev 22 mh49], gs 5, [.go [1] 0, .ink 2 ih2], gs 3, [.ink 1 ih5, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 ih2, .go [] 0, .go [1, 1, 1, 1]
    0], gs 4, [.go [1, 1, 1, 1] 0, .ink 1 ih83], gs 7, [.ink 2 ih2], gs 5, [.ink 2 ih3], gs 4, [.lev 3 mh0], gs 4, [.ink 1 ih55], gs 9, [.go [1] 0, .lev 6 mh13], gs 5,
    [.go [1, 1] 0], gs 16, [.lev 12 mh2], gs 3, [.ink 1 ih8], gs 20, [.lev 11 mh1, .go [] 0, .go [1, 1] 0], gs 4, [.go [1] 0, .ink 1 ih92], gs 7, [.ink 2 ih2], gs 4,
    [.ink 2 ih6, .go [] 0, .go [1, 1, 1] 0, .ink 1 ih8], gs 10, [.go [0] 2, .go [] 0, .go [] 0, .ink 1 ih93], gs 6, [.ink 1 ih14], gs 8, [.ink 2 ih72], gs 3, [.ink 1 ih8,
    .go [] 0, .go [] 1, .go [] 1, .ink 1 ih3], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩
/-- Gap 745: even, odd, odd, odd. -/
def more62 : MoreC := hd12 false bt49
  ⟨[1, 1, 1, 1, 1], 0, bs 742
    0x2abfaffaefeffaebaaaeaeffbfbfebbfbfeaabbfebaeabfefeffaeabfefeffaebaafebfebbfbfefeffbfbfaffaeabfebbfbfebaeabfefeffaebaaffaaffaeabfebaefeffbfbfeaabbfebaefeaeffaebfffaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 9, [.go [1, 1, 1] 0], gs 19, [.go [1] 0, .lev 16 mh47], gs 24, [.lev 13 mh8], gs 3, [.ink 1 ih5], gs 3, [.ink 1
    ih8], gs 8, [.ink 2 ih46], gs 4, [.ink 1 ih5], gs 8, [.lev 5 mh0], gs 10, [.lev 6 mh0], gs 3, [.go [1] 0], gs 12, [.lev 9 mh38, .go [] 0, .go [1] 0, .lev 2 mh0, .go
    [] 0, .go [1] 0], gs 3, [.go [1] 0], gs 15, [.go [1] 0, .lev 12 mh48, .go [] 0, .go [1, 1, 1] 0], gs 8, [.go [1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 ih84], gs 15,
    [.go [1, 1] 0, .ink 2 ih85], gs 9, [.ink 2 ih10], gs 4, [.go [1] 0, .ink 2 ih6], gs 3, [.go [1, 1, 1] 0], gs 4, [.ink 1 ih86], gs 8, [.ink 1 ih94, .go [] 0, .go [1]
    0], gs 3, [.ink 1 ih2, .go [] 0, .go [] 0, .lev 2 mh0], gs 6, [.go [1, 1, 1] 0, .ink 2 ih95], gs 4, [.ink 1 ih8], gs 22, [.lev 12 mh60], gs 5, [.ink 1 ih2], gs 8,
    [.lev 5 mh0], gs 7, [.go [0] 2, .lev 5 mh61, .go [] 0, .go [] 0, .ink 1 ih8, .go [] 0, .go [1] 2], gs 7]), [1], bs 70 0x3ffffaafeabfaebaeb, bs 64 0x7df7df7dfff7ffc0,
    2, bs 80 0xfebbfeaabaaaebaebaeb⟩
/-- Gap 745: odd, odd, odd, odd. -/
def more63 : MoreC := hd12 true bt49
  ⟨[1, 1, 1, 1, 1], 0, bs 740
    0xaafebfebbfbfebaeaababbfefeffaefeffaaaeffaebaaffbfbfebaaffbfbfebaeabfaffaefeffbfbfefefebfebaaffaefeffaebaaffbfbfebaeabfeabfebaaffaebbfbfefeffaaaeffaebbffebfeabfeaaaeafeffafeffaafeaeffaeb,
    (List.flatten [[.go [] 0, .go [] 0, .ink 2 ih6], gs 29, [.go [1, 1] 0, .lev 16 mh47], gs 4, [.ink 2 ih3], gs 8, [.lev 6 mh34], gs 8, [.ink 1 ih80], gs 5, [.ink 2 ih6,
    .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 ih2], gs 7, [.ink 2 ih2], gs 7, [.ink 2 ih87, .go [] 0, .go [] 0, .lev 2 mh0, .go [1] 0, .go [] 0, .go
    [] 0, .go [1, 1, 1] 0, .ink 1 ih2], gs 3, [.go [1, 1, 1, 1] 0], gs 5, [.ink 2 ih7], gs 5, [.go [1] 0], gs 28, [.lev 18 mh56], gs 3, [.ink 1 ih8], gs 17, [.go [1] 0],
    gs 28, [.lev 24 mh57], gs 6, [.ink 2 ih2], gs 3, [.ink 1 ih5], gs 6, [.ink 1 ih12], gs 4, [.lev 3 mh0, .go [] 0, .go [1] 0], gs 3, [.ink 1 ih0, .go [] 0, .go [] 0,
    .lev 2 mh0, .go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 ih2], gs 3, [.go [1] 0], gs 5, [.ink 2 ih7], gs 3, [.go [1, 1, 1] 0, .ink 2 ih6], gs 12, [.lev 7 mh62,
    .go [] 0, .go [] 0, .go [0] 2], gs 3, [.ink 1 ih14], gs 9, [.ink 2 ih12], gs 15, [.go [1] 2, .lev 9 mh0], gs 3, [.ink 1 ih15], gs 3, [.ink 1 ih8, .go [] 0, .go [1]
    3], gs 7, [.go [2] 2, .go [] 0]]), [1], bs 112 0xffffeaabbfefeffbfbfeabfefeff, bs 106 0x1f01ffc7ffc07ff01ffc7f7ffc0, 2, bs 122 0x3faeffaaaeffbfbfefeffaaffbfbfeb⟩
/-- Gap 757: even, even. -/
def more64 : MoreC := hd13 false bt51
  ⟨[1, 1, 1, 1, 1], 0, bs 254 0x2aabbfaaeaeffbfbfebaeabfefeffaebbfabbfebaeaabbfebaefeabaaaefeaeb, (List.flatten [gs 3, [.go [1] 0], gs 3, [.ink 2 ih7], gs 14, [.lev 8 mh1],
    gs 4, [.lev 3 mh0, .go [] 0, .go [1] 0], gs 4, [.go [1] 0, .ink 2 ih21], gs 8, [.lev 5 mh0], gs 9, [.go [1] 0, .lev 6 mh0], gs 3, [.ink 1 ih8], gs 14, [.go [1] 0], gs
    9, [.go [2, 3] 2, .ink 2 ih98], gs 11, [.go [] 1], gs 8, [.lev 11 mh28], gs 5]), [1], bs 44 0xfffbfabfaeb, bs 38 0x1f7df7ffff, 0, bs 38 0x2aaaaebaeb⟩
/-- Gap 757: odd, even. -/
def more65 : MoreC := hd13 true bt51
  ⟨[1, 1, 1, 1, 1], 0, bs 252 0xaaaefeababbfefeffaebaaffbfbfebaefeaeffaebaaaeffaebaaabaaaefeaeb, (List.flatten [gs 7, [.ink 2 ih7], gs 5, [.go [1] 0], gs 12, [.lev 10 mh8],
    gs 8, [.lev 5 mh0], gs 16, [.lev 9 mh1], gs 10, [.lev 6 mh0, .go [] 0, .go [1] 0, .lev 2 mh0], gs 5, [.ink 1 ih12, .go [] 0, .go [1] 0], gs 3, [.ink 1 ih0], gs 8,
    [.lev 5 mh0], gs 5, [.go [1] 0], gs 20, [.lev 14 mh63, .go [] 0, .go [1] 0, .lev 2 mh0, .go [] 0, .go [] 1, .go [] 0, .go [1] 2], gs 9]), [1], bs 74
    0x3ffffbfabfaebaebaeb, bs 68 0x7df7df7df7dffffc0, 2, bs 84 0xfebbfeaaaaebaebaebaeb⟩
/-- Gap 757: even, odd. -/
def more66 : MoreC := hd13 false bt52
  ⟨[1, 1, 1, 1, 1], 0, bs 256 0xaaaefeababbfefeffaebaaffbfbfebaefeaeffaebbfabbfebaefeabaaaefeaeb, (List.flatten [gs 3, [.go [1] 0], gs 3, [.ink 2 ih7], gs 14, [.lev 8 mh1],
    gs 3, [.go [1, 1] 0, .lev 3 mh0], gs 4, [.ink 1 ih8], gs 3, [.go [1, 1] 0, .lev 3 mh0, .go [] 0, .go [] 0, .ink 1 ih8, .go [] 0, .go [] 0, .ink 1 ih8], gs 4, [.ink 2
    ih6], gs 4, [.go [1] 0, .ink 2 ih2], gs 6, [.ink 2 ih21], gs 6, [.ink 1 ih7, .go [] 0, .go [1, 0] 2], gs 7, [.go [1] 2], gs 3, [.go [1] 2], gs 7]), [1], bs 138
    0x3ffffaaffaaffaafeabfaebaebaebaebaeb, bs 132 0x7df7df7df7df7df7dfff7ffc7ffc7ffc0, 2, bs 148 0xfebbfeabfeabfeaabaaaebaebaebaebaebaeb⟩
/-- Gap 757: odd, odd. -/
def more67 : MoreC := hd13 true bt52
  ⟨[1, 1, 1, 1, 1], 0, bs 254 0x2aabbfaaeaeffbfbfebaeabfefeffaebbfabbfebaefeaeffaebaaabaaaefeaeb, (List.flatten [gs 7, [.ink 2 ih7], gs 5, [.go [1] 0], gs 12, [.lev 10
    mh8], gs 8, [.lev 5 mh0, .go [] 0, .go [1, 1] 0], gs 11, [.go [1, 1] 0], gs 8, [.lev 12 mh39], gs 6, [.ink 1 ih99], gs 10, [.lev 6 mh0], gs 9, [.go [1] 0, .lev 6
    mh13], gs 5, [.ink 2 ih6, .go [] 0, .go [2] 2, .ink 1 ih8, .go [] 0, .go [1] 3, .ink 1 ih8], gs 3, [.ink 1 ih8], gs 5, [.go [] 1, .ink 2 ih2], gs 3, [.ink 1 ih8], gs
    5, [.ink 1 ih2, .go [] 0, .go [] 1], gs 8, [.lev 6 mh0], gs 5]), [1], bs 52 0xfffafffbfbfeb, bs 46 0x1f7c07ff001f, 1, bs 54 0x2fffbfefeffaeb⟩
/-- Gap 818: even, odd. -/
def more68 : MoreC := hd14 false bt54
  ⟨[1, 1, 1, 1, 1], 0, bs 338 0x2abfaffbfbfebaefefebfefeffaebbfabbfebafffebfaaabaabfaaabbfbfeafebaafebfebbfeaefeffaeb, (List.flatten [[.ink 2 ih2], gs 11, [.ink 2 ih100],
    gs 5, [.ink 2 ih59, .go [] 0, .go [] 0, .ink 1 ih8], gs 3, [.go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 ih8], gs 5, [.ink 1 ih14], gs 4, [.ink 2 ih3], gs 4, [.go [1]
    0, .ink 2 ih2], gs 4, [.ink 1 ih5], gs 10, [.ink 2 ih101], gs 9, [.go [1] 2, .lev 6 mh0, .go [] 0]]), [1], bs 26 0x3ffeabf, bs 20 0x7dfff, 0, bs 20 0xaaaeb⟩
/-- Gap 818: odd, odd. -/
def more69 : MoreC := hd14 true bt54
  ⟨[1, 1, 1, 1, 1], 0, bs 336 0xaafebfefeffaebbfbfaffbfbfebaefffaffaaffaabfaaabaabfaaabbfbfeafebaafebfebbfeaefeffaeb, (List.flatten [[.ink 2 ih2], gs 11, [.ink 2 ih100], gs
    5, [.ink 2 ih59, .go [] 0, .go [] 0, .ink 1 ih8], gs 6, [.ink 2 ih8], gs 5, [.ink 1 ih14], gs 6, [.ink 2 ih6], gs 9, [.go [1] 0, .lev 6 mh0], gs 4, [.ink 2 ih3], gs
    4, [.lev 3 mh0], gs 5, [.ink 1 ih2], gs 5, [.ink 2 ih6, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 1 ih2], gs 5, [.ink 2 ih8, .go [] 0, .go [1, 0] 3], gs 7,
    [.ink 2 ih12, .go [] 0]]), [1], bs 78 0x3ffebfaaffaafffbfabf, bs 72 0x7dffffc07ffc7ffc1f, 1, bs 80 0xbfaaeabfebfbfeaaaaeb⟩
def moreList : List (MoreC × Kind) := [(more0, kd0), (more1, kd1), (more2, kd2), (more3, kd3), (more4, kd4), (more5, kd5), (more6, kd6), (more7, kd7), (more8, kd8),
    (more9, kd5), (more10, kd6), (more11, kd7), (more12, kd8), (more13, kd5), (more14, kd9), (more15, kd10), (more16, kd11), (more17, kd12), (more18, kd13), (more19,
    kd5), (more20, kd14), (more21, kd15), (more22, kd9), (more23, kd16), (more24, kd17), (more25, kd18), (more26, kd17), (more27, kd18), (more28, kd17), (more29, kd18),
    (more30, kd17), (more31, kd18), (more32, kd19), (more33, kd20), (more34, kd21), (more35, kd22), (more36, kd23), (more37, kd24), (more38, kd25), (more39, kd26),
    (more40, kd27), (more41, kd5), (more42, kd5), (more43, kd28), (more44, kd29), (more45, kd30), (more46, kd31), (more47, kd32), (more48, kd33), (more49, kd34), (more50,
    kd35), (more51, kd36), (more52, kd37), (more53, kd38), (more54, kd39), (more55, kd40), (more56, kd41), (more57, kd9), (more58, kd42), (more59, kd43), (more60, kd40),
    (more61, kd9), (more62, kd44), (more63, kd45), (more64, kd46), (more65, kd47), (more66, kd48), (more67, kd49), (more68, kd25), (more69, kd50)]

end H60438
