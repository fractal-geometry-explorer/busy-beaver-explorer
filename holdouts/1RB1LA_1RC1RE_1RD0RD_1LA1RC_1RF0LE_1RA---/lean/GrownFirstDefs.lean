import GrownTwice

/-!
# Strings of the old row with a level before the next run, the data: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/

def nf0 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def nf1 : Mark := ⟨bs 72 0xbfbfeabfeaabababaa, bs 76 0xbfbfeabfeaababababf, bs 74 0x2feffaaffaaaeaefeaa, bs 78 0x2feffaaffaaaeaefeabf⟩

def nf2 : Mark := ⟨bs 48 0xbfbfeaababaa, bs 52 0xbfbfeaabababf, bs 50 0x2feffaaaefeaa, bs 54 0x2feffaaaefeabf⟩

def nf3 : Mark := ⟨bs 74 0x2abfefeffaafebfeaaa, bs 78 0x2abfefeffaafebfeaabf, bs 76 0xaaffbfbfeabfaffbfaa, bs 80 0xaaffbfbfeabfaffbfabf⟩

def nf4 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def nf5 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩

def nf6 : Mark := ⟨bs 50 0x2feffbfababaa, bs 54 0x2feffbfabababf, bs 52 0xbfbfefeaefeaa, bs 56 0xbfbfefeaefeabf⟩

def nf7 : Mark := ⟨bs 58 0x2fefebfeabfeaaa, bs 62 0x2fefebfeabfeaabf, bs 60 0xbfbfaffaaffbfaa, bs 64 0xbfbfaffaaffbfabf⟩

def nf8 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩

def nf9 : Mark := ⟨bs 40 0xbfbfeaabaa, bs 44 0xbfbfeaababf, bs 42 0x2feffaafeaa, bs 46 0x2feffaafeabf⟩

def nf10 : Mark := ⟨bs 42 0x2fefebfeaaa, bs 46 0x2fefebfeaabf, bs 44 0xbfbfaffbfaa, bs 48 0xbfbfaffbfabf⟩

def nf11 : Mark := ⟨bs 66 0x2abfefeaefebfeaaa, bs 70 0x2abfefeaefebfeaabf, bs 68 0xaaffbfabbfaffbfaa, bs 72 0xaaffbfabbfaffbfabf⟩

def jf0 : List Bool := bs 66 0x2abfefeaeffaaaeff

def jf1 : List Bool := bs 46 0x2fefebfefeff

def jf2 : List Bool := bs 50 0x2abfefeffaaff

def jf3 : List Bool := bs 32 0xaaaeaeff

def jf4 : List Bool := bs 18 0x2feff

def jf5 : List Bool := bs 26 0x2abfaff

def jf6 : List Bool := bs 52 0xbfbfeabfefeff

def jf7 : List Bool := bs 32 0xaaffaaff

def jf8 : List Bool := bs 26 0x2feaeff

def jf9 : List Bool := bs 36 0xbfbfefeff

def jf10 : List Bool := bs 16 0xaaff

def jf11 : List Bool := bs 52 0xbfbfefeaeaeff

def jf12 : List Bool := bs 58 0x2aabbfeabfefeff

def jf13 : List Bool := bs 34 0x2abfefeff

def jf14 : List Bool := bs 24 0xaaaeff

def jf15 : List Bool := bs 42 0x2abfaffaaff

def jf16 : List Bool := bs 34 0x2feffaaff

def jf17 : List Bool := bs 76 0xbfbfeabfefeffaaaeff

def jf18 : List Bool := bs 54 0x2feaeffbfbfaff

def jf19 : List Bool := bs 44 0xbfbfefeaeff

def jf20 : List Bool := bs 50 0x2feffaaffaaff

def jf21 : List Bool := bs 104 0xbfbfefefeababbfefeffaaaeff

def jf22 : List Bool := bs 52 0xbfbfefeffaaff

def jf23 : List Bool := bs 28 0xbfbfaff

/-! The tapes behind the erased runs -/

def cf0 : B :=
  .lev false (bs 84 0x55755fd7f55fff55fdfd5) (bs 95 0x2abaafebfaafffafeffffeab) 20 (List.flatten [gs 9, [.ink 2 jf9], gs 10]) 6 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa,
    bs 20 0xbfabf⟩ (bs 73 0xbfaffbfabbfebfaaab)

def cf1 : B :=
  .lev false (bs 78 0x15575557f555fff55555) (bs 89 0xaabaaabfaaafffbfaafeab) 20 (List.flatten [gs 6, [.ink 2 jf8], gs 26]) 14 ⟨bs 52 0xbfbfaffbfabaa, bs 56
    0xbfbfaffbfababf, bs 54 0x2fefebfefefeaa, bs 58 0x2fefebfefefeabf⟩ (bs 43 0x3fafeaafeab)

def cf2 : B :=
  .lev false (bs 190 0x1d757555d57f5fd57ffd57f7ffd55fd7f55fdfd7ffd7f555) (bs 201 0xebabaaaeabfafebfafeaabbfebabaafebfaaeaeffaabfafeab) 20 (List.flatten [gs 4, [.ink 2
    jf14], gs 28]) 15 ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩ (bs 155 0x3aeaeafebaafebfafeababfaeaaffaeaabfeaab)

def cf3 : B :=
  .lev false (bs 152 0xf5fd57f7f5fff5fff57f55fd57f57f557f5555) (bs 163 0x7afeabfbfafffafffabfaafeabfabffeaabaafeab) 20 (List.flatten [gs 8, [.ink 2 jf19], gs 9, [.ink 1
    jf20], gs 10]) 6 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 109 0x1ebfaafefebffffafeaaaaebfeab)

/-! How the new stocks are used -/

def lf0 : Kind :=
  .slow [.run [.go [] 0, .ink 1 jf2] 12 (bs 20 0xbffeb) 12, .far 0 (bs 13 0xf80) [2] (bs 28 0xfebbfeb), .run [.go [] 0] 12 (bs 56 0xfebaaaababbfeb) 9, .run [.go [] 0] 12
    (bs 60 0xfebafeaababbfeb) 12, .run [.go [] 0, .ink 1 jf3] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50
    0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb)
    12, .run [.go [] 0, .ink 2 jf4] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go []
    0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 jf5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44
    0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run
    [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 nf0, .lev 1 nf0] 12 (bs 12 0xfeb) 11, .run [.go
    [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def lf1 : Kind :=
  .slow [.run [.go [] 0, .ink 2 jf8] 12 (bs 62 0x2feabbfabaefefeb) 12, .run [.go [] 0] 12 (bs 66 0x2feabbffebaefeaeb) 12, .run [.go [] 0] 12 (bs 70 0x2feabbffebaefffaeb)
    12, .far 0 (bs 63 0x3ef80fe03e03f83e) [2] (bs 78 0x3faefeaebfeabfeffaeb), .run [.go [] 0] 12 (bs 82 0x3faefeaebfebfafeffaeb) 12, .run [.go [] 0] 12 (bs 86
    0x3faefeaebfebffefeffaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeffffffabfbfefeffaeb) 12, .run [.go [] 0] 12 (bs 94 0x3faeffffffbfbfbfefeffaeb) 12, .run [.go [] 0, .ink
    2 jf9] 12 (bs 66 0x2feaaffaeaaaabfab) 10, .run [.go [] 0] 12 (bs 70 0x2feaaffaeaaaabffeb) 12, .run [.go [] 0] 12 (bs 74 0x2feaaffaeaafebfbfeb) 12, .run [.go [] 0] 12
    (bs 78 0x2feaaffaeaafffbfbfeb) 12, .run [.go [] 0] 12 (bs 82 0x2feaaffaffafeffbfbfeb) 12, .run [.go [] 0] 12 (bs 86 0x2feaaffafffefeffbfbfeb) 12, .run [.go [] 0, .ink
    1 jf9] 12 (bs 48 0xbffffaaaabab) 12, .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12, .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12, .far 0 (bs 49 0xf8fffbffe000) [4]
    (bs 80 0xbffeabfebabaaaeabfeb), .run [.go [] 0, .ink 1 jf10] 12 (bs 62 0x2fffaaffaeaeafeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12, .run [.go [] 0] 12
    (bs 70 0x2fffaaffaefeabfaeb) 12, .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb), .run [.go [] 0] 12 (bs 106
    0x3faeaaaaffaeaaaeaeaeafebaeb) 12, .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaeaaaeaefeaaaebaeb) 12, .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaeaaaeaefeabfaebaeb) 12, .run
    [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12, .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 126
    0x3faeaaaaffaffaaaeaefeaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 130 0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 134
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
    0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 17 nf1] 12 (bs 56 0xbffeabfffafeab) 12]

def lf2 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 48 0xaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfaaaebaebaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaebaebaeb) 12, .run [.go [] 0, .lev 7
    nf0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def lf3 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 148 0xfebaaaabfebaaabbffeffaaaeaeafebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xfebaaaabfebaaabbffeffaaaefeaaaebaebaeb) 12, .run [.go [] 0] 12
    (bs 156 0xfebaaaabfebaaabbffeffaaaefeabfaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xfebaaaabfebaafebaafeffaaaeaeaabaebaebaeb) 12, .run [.go [] 0] 12 (bs 164
    0xfebaaaabfebaafebaafeffaaaeaeafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168 0xfebaaaabfebaafebaafeffaaaefeaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172
    0xfebaaaabfebaafebaafeffaaaefeabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 176 0xfebaaaabfebaafebafefeffaaaeaeaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 180
    0xfebaaaabfebaafebafefeffaaaeaeafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 184 0xfebaaaabfebaafebafefeffaaaefeaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xfebaaaabfebaafebafefeffaaaefeabfaebaebaebaebaeb) 12, .run [.go [] 0, .lev 11 nf2] 12 (bs 78 0x3faeabfaaffaeaabfeab) 12, .run [.go [] 0] 12 (bs 82
    0x3faeabfaaffaeaabfefeb) 12, .run [.go [] 0] 12 (bs 86 0x3faeabfaaffaeabfafeaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeabfaaffaeabfafffaeb) 12, .run [.go [] 0] 12 (bs
    110 0x2feaaffaeaabaaffaeabffeffaeb) 10, .run [.go [] 0] 12 (bs 114 0x2feaaffaeaabaaffaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 118 0x2feaaffaeaabaaffaebfafefeffaeb)
    12, .run [.go [] 0, .ink 2 jf4] 12 (bs 92 0xbfaabfebabfaeabfffafeab) 12, .run [.go [] 0] 12 (bs 96 0xbfaabfebabfaeabfffafefeb) 12, .run [.go [] 0] 12 (bs 100
    0xbfaabfebabfaeabffffefeaeb) 12, .run [.go [] 0] 12 (bs 104 0xbfaabfebabfaeabffffefffaeb) 12, .run [.go [] 0] 12 (bs 108 0xbfaabfebabfaebfabfaaaeffaeb) 12, .run [.go
    [] 0, .ink 2 jf14] 12 (bs 76 0xbfaabfebabfaffaaaab) 12, .run [.go [] 0] 12 (bs 80 0xbfaabfebabfaffaaafeb) 12, .run [.go [] 0] 12 (bs 84 0xbfaabfebabfaffbfaaaeb) 12,
    .run [.go [] 0] 12 (bs 88 0xbfaabfebabfaffbfabfaeb) 12, .run [.go [] 0] 12 (bs 92 0xbfaabfffaabfaffaaaabaeb) 12, .run [.go [] 0] 12 (bs 96 0xbfaabfffaabfaffaaafebaeb)
    12, .run [.go [] 0] 12 (bs 100 0xbfaabfffaabfaffbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbfaabfffaabfaffbfabfaebaeb) 12, .run [.go [] 0] 12 (bs 108
    0xbfaabffffeabfaffaaaabaebaeb) 12, .run [.go [] 0] 12 (bs 112 0xbfaabffffeabfaffaaafebaebaeb) 12, .run [.go [] 0] 12 (bs 116 0xbfaabffffeabfaffbfaaaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 120 0xbfaabffffeabfaffbfabfaebaebaeb) 12, .far 0 (bs 113 0xfbefbefbeffffe03efff80fe0f80) [4] (bs 144 0xbfaabfebaafebbfeabfaffaaaabaebaebaeb), .run
    [.go [] 0] 12 (bs 148 0xbfaabfebaafebbfeabfaffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 152 0xbfaabfebaafebbfeabfaffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 156
    0xbfaabfebaafebbfeabfaffbfabfaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 160 0xbffeabfebafeffbfeabfaffaaaabaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 164
    0xbffeabfebafeffbfeabfaffaaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 168 0xbffeabfebafeffbfeabfaffbfaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 172
    0xbffeabfebafeffbfeabfaffbfabfaebaebaebaebaeb) 12, .far 0 (bs 165 0xfbefbefbefbefbeffffe03efff80fff83ef8fff80) [2] (bs 180
    0xfebbfeabfffaaebfbfeabfaffaaaabaebaebaebaebaeb), .run [.go [] 0] 12 (bs 184 0xfebbfeabfffaaebfbfeabfaffaaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 188
    0xfebbfeabfffaaebfbfeabfaffbfaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 192 0xfebbfeabfffaaebfbfeabfaffbfabfaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 196
    0xfebbfeabfffaaffbfbfeabfaffaaaabaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 200 0xfebbfeabfffaaffbfbfeabfaffaaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    204 0xfebbfeabfffaaffbfbfeabfaffbfaaaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 208 0xfebbfeabfffaaffbfbfeabfaffbfabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0,
    .lev 15 nf3] 12 (bs 72 0xfebafeaabfebaaabab) 9, .run [.go [] 0] 12 (bs 76 0xfebafeaabfebaaabfeb) 12, .run [.go [] 0] 12 (bs 80 0xfebafeaabfebafeabfeb) 12, .run [.go
    [] 0, .ink 1 jf10] 12 (bs 62 0x3faebfbfaafffeab) 12, .run [.go [] 0] 12 (bs 66 0x3faebfbfaafffefeb) 12, .run [.go [] 0] 12 (bs 70 0x3faebfbfafeaafeaeb) 12, .run [.go
    [] 0] 12 (bs 74 0x3faebfbfafeaafffaeb) 12, .run [.go [] 0] 12 (bs 78 0x3faebfbfafffafeffaeb) 12, .run [.go [] 0] 12 (bs 82 0x3faebfbfaffffefeffaeb) 12, .run [.go []
    0, .ink 2 jf4] 12 (bs 72 0xbfabfabffefeaeffab) 10, .run [.go [] 0] 12 (bs 76 0xbfabfabffefeaefffeb) 12, .run [.go [] 0] 12 (bs 80 0xbfbffeafffaaeffaeaeb) 12, .run
    [.go [] 0] 12 (bs 84 0xbfbffeafffaaeffaffaeb) 12, .far 0 (bs 77 0xfbe03e3f83e03fffffe) [0] (bs 76 0xabfaaaeabfaeaaffaeb), .run [.go [] 0, .ink 2 jf15] 12 (bs 18
    0x3eaab) 13, .run [.go [] 0] 12 (bs 22 0x3eafeb) 12, .run [.go [] 0] 12 (bs 34 0x2feaaaaeb) 11, .run [.go [] 0] 12 (bs 38 0x2feaabfaeb) 12, .run [.go [] 0] 12 (bs 42
    0x2fefeaabaeb) 12, .run [.go [] 0] 12 (bs 46 0x2fefeafebaeb) 12, .far 0 (bs 39 0x3efbeffffe) [0] (bs 38 0x2aaaaebaeb), .run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12,
    .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafebaebaeb) 12, .run [.go [] 0, .lev 6 nf0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs
    32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def lf4 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 48 0xbfaaffbfbfeb) 12, .far 0 (bs 41 0xf80ffe3ffe) [0] (bs 40 0xaaffbfbfeb), .run [.go [] 0, .ink 1 jf13] 12 (bs 12 0xfeb) 11, .run [.go []
    0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def lf5 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12, .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafebaebaeb) 12, .run [.go [] 0, .lev 6
    nf0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def lf6 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 92 0xaaaeaabfebbfaaeffabfaeb) 12, .run [.go [] 0] 12 (bs 96 0xaaaeaabfebbfbfaeaaaabaeb) 12, .run [.go [] 0] 12 (bs 100
    0xaaaeaabfebbfbfaeaaafebaeb) 12, .run [.go [] 0] 12 (bs 104 0xaaaeaabfebbfbfaebfaaaebaeb) 12, .run [.go [] 0] 12 (bs 108 0xaaaeaabfebbfbfaebfabfaebaeb) 12, .run [.go
    [] 0, .lev 5 nf10] 12 (bs 40 0xaaaeaabfeb) 12, .run [.go [] 0] 12 (bs 44 0xaaaefeabfeb) 12, .run [.go [] 0, .ink 1 jf10] 12 (bs 34 0x3faeaabab) 11, .run [.go [] 0] 12
    (bs 38 0x3faeaabfeb) 12, .run [.go [] 0] 12 (bs 42 0x3faefeabfeb) 12, .run [.go [] 0, .ink 1 jf10] 12 (bs 48 0xfebaaaababab) 9, .run [.go [] 0] 12 (bs 52
    0xfebaaaababfeb) 12, .run [.go [] 0] 12 (bs 56 0xfebaaabfaabfeb) 12, .run [.go [] 0] 12 (bs 60 0xfebaaabffeabfeb) 12, .run [.go [] 0] 12 (bs 64 0xfebafebfbfeabfeb)
    12, .run [.go [] 0] 12 (bs 68 0xfebafffbfbfeabfeb) 12, .run [.go [] 0] 12 (bs 88 0xbfaabffffeffbfbfeabfeb) 10, .run [.go [] 0] 12 (bs 92 0xbfabfaaaafeffbfbfeabfeb)
    12, .run [.go [] 0] 12 (bs 96 0xbfabfaaafefeffbfbfeabfeb) 12, .run [.go [] 0, .ink 1 jf22] 12 (bs 42 0x2feafefeaab) 12, .run [.go [] 0] 12 (bs 46 0x2feafefeafeb) 12,
    .run [.go [] 0, .lev 2 nf0, .lev 1 nf0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def lf7 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 186 0x2abfabaaabaaaebfabbfaffaaafebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 190 0x2abfabaaabaaaebfabbfaffbfaaaebaebaebaebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 194 0x2abfabaaabaaaebfabbfaffbfabfaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198
    0x2abfabaaabaaaffbfabbfaffaaaabaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 202 0x2abfabaaabaaaffbfabbfaffaaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    206 0x2abfabaaabaaaffbfabbfaffbfaaaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 210 0x2abfabaaabaaaffbfabbfaffbfabfaebaebaebaebaebaebaebaeb) 12, .run [.go []
    0] 12 (bs 214 0x2abfabaaabbfaaffbfabbfaffaaaabaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 218 0x2abfabaaabbfaaffbfabbfaffaaafebaebaebaebaebaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 222 0x2abfabaaabbfaaffbfabbfaffbfaaaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226
    0x2abfabaaabbfaaffbfabbfaffbfabfaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 19 nf11] 12 (bs 50 0x2abfabfeaabab) 12, .run [.go [] 0] 12 (bs 54
    0x2abfabfeaabfeb) 12, .run [.go [] 0] 12 (bs 58 0x2abfabfefeabfeb) 12, .run [.go [] 0, .ink 1 jf10] 12 (bs 40 0xaafefebfab) 12, .run [.go [] 0] 12 (bs 44
    0xaafefebffeb) 12, .run [.go [] 0] 12 (bs 48 0xafefefffbfeb) 12, .run [.go [] 0] 12 (bs 52 0xfefeaeabfbfeb) 12, .run [.go [] 0] 12 (bs 56 0xfefeaebfbfbfeb) 12, .run
    [.go [] 0, .ink 1 jf4] 12 (bs 36 0xfeffffeab) 12, .run [.go [] 0] 12 (bs 40 0xfeffffefeb) 12, .run [.go [] 0] 12 (bs 60 0xbfaabfeaaafeaeb) 10, .run [.go [] 0] 12 (bs
    64 0xbfaabfeaaafffaeb) 12, .run [.go [] 0] 12 (bs 68 0xbfaabfebfafeffaeb) 12, .run [.go [] 0] 12 (bs 72 0xbfaabfebffefeffaeb) 12, .run [.go [] 0] 12 (bs 76
    0xbffebfabfbfefeffaeb) 12, .run [.go [] 0] 12 (bs 80 0xbffebfbfbfbfefeffaeb) 12, .run [.go [] 0, .ink 2 jf9] 12 (bs 36 0xbffffbfab) 12, .run [.go [] 0] 12 (bs 40
    0xbffffbffeb) 12, .run [.go [] 0] 12 (bs 52 0xfebafeaabbfeb) 11, .run [.go [] 0, .ink 1 jf14] 12 (bs 42 0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb)
    12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12
    (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 jf4] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52
    0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 jf5] 12 (bs 36 0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb)
    12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs
    56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 nf0, .lev 1 nf0] 12
    (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

/-! The strings.  even, odd: the numbers of words of the blocks, the first run first.  F, p, S, R: the string in front of the first run, and the packet that erases it. -/

/-- Gap 341: even. -/
def first0 : MoreC :=
  ⟨bs 155 0x2feaaafeaafeabfaafebfabfaaaefefebfafeab, (List.flatten [gs 8, [.ink 2 jf0], gs 5, [.ink 1 jf1], gs 9]), bs 115 0x7fafebffefefffefeffaaffbfbfeb, bs 125
    0xfbe03ff8fff80ffe000ffe003e0f800, false, cf0,
  ⟨[1, 1, 1, 1, 1, 1, 2], 2, bs 180 0xfebfeaebfabaabfefffbfebffebabbfbfeabfefeffaeb, (List.flatten [[.ink 2 jf6], gs 5, [.ink 1 jf7], gs 6, [.ink 2 jf8], gs 4, [.lev 3
    nf0], gs 4]), [1], bs 78 0x3ffefefeabfefeffaaff, bs 72 0x7c7ffc07ff1fff07ff, 0, bs 72 0xbfabaaffbfbfeabfeb⟩⟩

/-- Gap 341: odd. -/
def first1 : MoreC :=
  ⟨bs 155 0x2feaaafeaafeabfaafebfabfaaaefefebfafeab, (List.flatten [gs 8, [.ink 2 jf0], gs 5, [.ink 1 jf1], gs 9]), bs 115 0x7fafebffefefffefeffaaffbfbfeb, bs 125
    0xfbe03ff8fff80ffe000ffe003e0f800, true, cf0,
  ⟨[1, 1, 1, 1, 1], 0, bs 168 0xbfbfefeffaebfebfbfebffebabbfbfeabfefeffaeb, (List.flatten [[.ink 2 jf6], gs 5, [.ink 1 jf7], gs 4, [.go [2] 2], gs 8, [.ink 2 jf11], gs 3]),
    [1], bs 94 0x3faffabfeffffebfabfbffeb, bs 88 0x7df1fc1ffc1f7f7c1ffc1f, 1, bs 96 0xbfaaefeaebbfaaefeaeffaeb⟩⟩

/-- Gap 363: even. -/
def first2 : MoreC :=
  ⟨bs 107 0x2afffafffafeabffebfbfaafeab, (gs 3), bs 121 0x1feabffebffebfaafffafefebfbffeb, bs 131 0x3ef8fe0ffff83e03ffe0f800f80fff800, false, cf1,
  ⟨[1, 1, 1, 1, 1], 0, bs 166 0x2feaeffaebfffafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 jf8], gs 6, [.ink 2 jf12], gs 3, [.go [1, 1, 2, 3] 2,
    .go [] 0, .go [] 0, .ink 2 jf13, .go [] 0, .go [] 1], gs 10, [.ink 2 jf6, .go [] 0, .go [] 0, .lev 2 nf0, .go [] 0, .go [] 0, .ink 1 jf8, .go [] 1], gs 7, [.go [] 1,
    .lev 6 nf0], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩⟩

/-- Gap 363: odd. -/
def first3 : MoreC :=
  ⟨bs 107 0x2afffafffafeabffebfbfaafeab, (gs 3), bs 121 0x1feabffebffebfaafffafefebfbffeb, bs 131 0x3ef8fe0ffff83e03ffe0f800f80fff800, true, cf1,
  ⟨[1, 1, 1, 1, 1], 0, bs 164 0xbffebfeabfeaafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 jf8], gs 6, [.ink 2 jf12], gs 5, [.go [2, 3] 2, .ink 2
    jf13], gs 7]), [1], bs 110 0x3ffffaafffebffeaabbfaafebaeb, bs 104 0x7df7df7ffdfdfff001f007ffc0, 5, bs 144 0xfebaaaabfebaaabbffeffaaaeaeaabaebaeb⟩⟩

/-- Gap 576: even. -/
def first4 : MoreC :=
  ⟨bs 201 0xabffeaabfaafeabfbfafffabfaabfafeafefeabffeffaafeab, (List.flatten [gs 6, [.ink 2 jf8], gs 8, [.lev 5 nf4], gs 7, [.ink 1 jf16], gs 4, [.lev 3 nf0, .go [] 0, .go
    [] 0, .lev 2 nf0, .go [] 0, .go [] 0, .ink 1 jf8], gs 5]), bs 111 0x7faafffbfaafeffffeabfaffaaff, bs 121 0xf8fff80fbffefef800ffff80fff800, false, cf2,
  ⟨[1, 1, 1, 1, 1], 0, bs 154 0x2aabbfebaeaffbfbfeaabbfebabaafebfeabfeb, (List.flatten [[.ink 1 jf15], gs 6, [.ink 1 jf15], gs 13, [.go [1] 1, .lev 8 nf5], gs 15, [.go [1]
    2], gs 11, [.go [] 1, .lev 15 nf5], gs 5, [.ink 2 jf8, .go [] 0, .go [] 1], gs 7, [.go [] 1, .lev 6 nf0], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0,
    bs 44 0xaaaabaebaeb⟩⟩

/-- Gap 576: odd. -/
def first5 : MoreC :=
  ⟨bs 201 0xabffeaabfaafeabfbfafffabfaabfafeafefeabffeffaafeab, (List.flatten [gs 6, [.ink 2 jf8], gs 8, [.lev 5 nf4], gs 7, [.ink 1 jf16], gs 4, [.lev 3 nf0, .go [] 0, .go
    [] 0, .lev 2 nf0, .go [] 0, .go [] 0, .ink 1 jf8], gs 5]), bs 111 0x7faafffbfaafeffffeabfaffaaff, bs 121 0xf8fff80fbffefef800ffff80fff800, true, cf2,
  ⟨[1, 1, 1, 1], 0, bs 156 0xaaaeffaebbfffbfbfeaabbfebabaafebfeabfeb, (List.flatten [[.ink 1 jf15, .go [] 0, .go [1] 1], gs 4, [.ink 1 jf15], gs 14, [.lev 8 nf6, .go []
    0]]), [1], bs 42 0x3ffebfaafff, bs 36 0x7c07ffc1f, 1, bs 44 0xbfaaebfbfeb⟩⟩

/-- Gap 728: even. -/
def first6 : MoreC :=
  ⟨bs 141 0xabffeabfafeabffeabfbffffaafebfafeab, (gs 7), bs 171 0x7faafffaafebfafebfaaaefffffaaffbfbfeaabbfeb, bs 181 0xfbe3fbffe03ff8fff8000fefff83e0f83efff80fff800,
    false, cf3,
  ⟨[1, 1, 1, 1, 1], 0, bs 290 0x2feffaaffaaffaefeffbfabbfebaeaebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jf17], gs 6, [.ink 1 jf18], gs 5,
    [.ink 1 jf7], gs 6, [.ink 2 jf8], gs 6, [.lev 4 nf0], gs 6, [.ink 1 jf9], gs 5, [.go [1, 1] 0], gs 16, [.lev 12 nf7, .lev 1 nf0, .go [1, 2] 2], gs 15, [.go [] 1, .lev
    10 nf8], gs 7, [.go [] 1, .lev 5 nf0], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩⟩

/-- Gap 728: odd. -/
def first7 : MoreC :=
  ⟨bs 141 0xabffeabfafeabffeabfbffffaafebfafeab, (gs 7), bs 171 0x7faafffaafebfafebfaaaefffffaaffbfbfeaabbfeb, bs 181 0xfbe3fbffe03ff8fff8000fefff83e0f83efff80fff800, true,
    cf3,
  ⟨[1, 1, 1, 1], 0, bs 292 0xbfbfeabfeabfebbfbfefeaeffaebbfebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jf17], gs 3, [.go [1, 1, 1] 0, .go []
    0, .go [] 0, .ink 1 jf18], gs 5, [.ink 1 jf7], gs 6, [.ink 2 jf8], gs 6, [.ink 2 jf4], gs 4, [.go [1, 2] 2], gs 7, [.go [1] 3, .ink 1 jf21], gs 4, [.ink 2 jf8], gs
    17, [.lev 10 nf9], gs 4, [.lev 3 nf0], gs 5]), [1], bs 44 0xfffbfabfaeb, bs 38 0x1f7df7ffff, 0, bs 38 0x2aaaaebaeb⟩⟩

/-- Gap 1243: even. -/
def first8 : MoreC :=
  ⟨bs 149 0xabffeaaafebfabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jf17, .go [] 0]]), bs 115 0x7faafffaaabffefeffffefffbfaff, bs 125
    0xf80f83fffe00fe0fff83e0f80fff800, false, cf0,
  ⟨[1, 1, 1, 1, 1], 0, bs 170 0x2feffbfbfebafffeabaabfbffffbfebabaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 jf23], gs 6, [.ink 2 jf4], gs 5, [.ink 1 jf10], gs
    3, [.ink 1 jf23], gs 11, [.go [1, 1, 2] 2, .lev 7 nf4, .go [] 0]]), [1], bs 94 0x3ffeaaaafefefffeabbfeabf, bs 88 0x7dfff1fc1f07f7f7ffdfff, 0, bs 88
    0xaaaeaabfebbfaaeffaaaeb⟩⟩

/-- Gap 1243: odd. -/
def first9 : MoreC :=
  ⟨bs 149 0xabffeaaafebfabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jf17, .go [] 0]]), bs 115 0x7faafffaaabffefeffffefffbfaff, bs 125
    0xf80f83fffe00fe0fff83e0f80fff800, true, cf0,
  ⟨[1, 1, 1, 1, 1, 2], 2, bs 182 0x3faffabafeaffaaffaaabaabfbffffbfebabaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 jf23], gs 6, [.ink 2 jf4], gs 5, [.ink 1
    jf10], gs 3, [.ink 1 jf23], gs 12, [.lev 7 nf4], gs 23]), [1], bs 188 0xfffbfafeffafeabfbfeaefebfefeafebaebaebaebaebaeb, bs 182
    0x1f7df7df7df7df7df7dffffc07dfc1fff7ffdfffc1ffff, 0, bs 182 0x2abfabaaabaaaebfabbfaffaaaabaebaebaebaebaebaeb⟩⟩

def firstMore : List (MoreC × Kind) := [(first0, lf0), (first1, lf1), (first2, lf2), (first3, lf3), (first4, lf2), (first5, lf4), (first6, lf2), (first7, lf5), (first8,
    lf6), (first9, lf7)]

end H60438
