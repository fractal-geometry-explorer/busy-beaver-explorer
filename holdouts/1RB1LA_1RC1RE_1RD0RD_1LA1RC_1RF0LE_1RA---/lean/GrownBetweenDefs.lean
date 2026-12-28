import GrownTwice

/-!
# The strings of the old row with a string between two erased runs, the data: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/

def nb0 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def nb1 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def nb2 : Mark := ⟨bs 120 0xaaffbfbfeabfaffbfbfaffbfbfeaaa, bs 124 0xaaffbfbfeabfaffbfbfaffbfbfeaabf, bs 122 0x2abfefeffaafebfefefebfefeffbfaa, bs 126
    0x2abfefeffaafebfefefebfefeffbfabf⟩

def nb3 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def nb4 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩

def nb5 : Mark := ⟨bs 66 0x2feffaaffbfbfeaaa, bs 70 0x2feffaaffbfbfeaabf, bs 68 0xbfbfeabfefeffbfaa, bs 72 0xbfbfeabfefeffbfabf⟩

def nb6 : Mark := ⟨bs 46 0x2aababbfeaaa, bs 50 0x2aababbfeaabf, bs 48 0xaaaeaeffbfaa, bs 52 0xaaaeaeffbfabf⟩

def nb7 : Mark := ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩

def nb8 : Mark := ⟨bs 40 0xbfbfeaabaa, bs 44 0xbfbfeaababf, bs 42 0x2feffaafeaa, bs 46 0x2feffaafeabf⟩

def nb9 : Mark := ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩

def nb10 : Mark := ⟨bs 78 0x2feffbfbfaaefeababaa, bs 82 0x2feffbfbfaaefeabababf, bs 80 0xbfbfefefeabbfaaefeaa, bs 84 0xbfbfefefeabbfaaefeabf⟩

def nb11 : Mark := ⟨bs 56 0xaaffbfbfeaabaa, bs 60 0xaaffbfbfeaababf, bs 58 0x2abfefeffaafeaa, bs 62 0x2abfefeffaafeabf⟩

def nb12 : Mark := ⟨bs 160 0xbfbfaffaaffaaffaaffbfabbfaffaaaefeababaa, bs 164 0xbfbfaffaaffaaffaaffbfabbfaffaaaefeabababf, bs 162
    0x2fefebfeabfeabfeabfefeaefebfeaabbfaaefeaa, bs 166 0x2fefebfeabfeabfeabfefeaefebfeaabbfaaefeabf⟩

def jb0 : List Bool := bs 102 0x2feffbfabbfeabfefeffaaaeff

def jb1 : List Bool := bs 16 0xaaff

def jb2 : List Bool := bs 18 0x2feff

def jb3 : List Bool := bs 26 0x2abfaff

def jb4 : List Bool := bs 46 0x2feffbfbfaff

def jb5 : List Bool := bs 70 0x2feffbfabbfefeaeff

def jb6 : List Bool := bs 32 0xaaffaaff

def jb7 : List Bool := bs 52 0xbfbfeabfefeff

def jb8 : List Bool := bs 26 0x2feaeff

def jb9 : List Bool := bs 44 0xbfbfefeaeff

def jb10 : List Bool := bs 58 0x2abfefeffaaaeff

def jb11 : List Bool := bs 24 0xaaaeff

def jb12 : List Bool := bs 52 0xaaaefebfefeff

def jb13 : List Bool := bs 28 0xbfbfaff

def jb14 : List Bool := bs 32 0xaaaeaeff

def jb15 : List Bool := bs 76 0xbfbfeabfefeffaaaeff

def jb16 : List Bool := bs 36 0xbfbfefeff

def jb17 : List Bool := bs 52 0xaaffbfbfaaeff

def jb18 : List Bool := bs 76 0xaafebfeabfeabfefeff

def jb19 : List Bool := bs 42 0x2abfefeaeff

def jb20 : List Bool := bs 46 0x2fefebfefeff

def jb21 : List Bool := bs 50 0x2abfefeffaaff

def jb22 : List Bool := bs 70 0x2abfefeaeffbfbfaff

def jb23 : List Bool := bs 34 0x2feffaaff

def jb24 : List Bool := bs 42 0x2abfaffaaff

def jb25 : List Bool := bs 240 0xbfbfefeffbfbfefeffbfbfefeffbfbfefeffbfbfefeffbfbfefeffaaaeff

def jb26 : List Bool := bs 106 0x2feffbfabbfefeffbfbfefeaeff

def jb27 : List Bool := bs 94 0x2feffaaffaaffbfbfefeaeff

def jb28 : List Bool := bs 104 0xbfbfefeffaafeabbfeabfefeff

def jb29 : List Bool := bs 34 0x2abfefeff

def jb30 : List Bool := bs 70 0x2abfaffbfbfefeaeff

def jb31 : List Bool := bs 84 0xbfbfeabfefeaeffaaaeff

def jb32 : List Bool := bs 42 0x2feffaaaeff

def jb33 : List Bool := bs 54 0x2feffbfbfefeff

def jb34 : List Bool := bs 44 0xbfbfaffaaff

def jb35 : List Bool := bs 88 0xbfbfefefeababbfefeaeff

def jb36 : List Bool := bs 86 0x2feffbfbfefeffaaffaaff

def jb37 : List Bool := bs 78 0x2feffaaaeaefebfefeff

def jb38 : List Bool := bs 170 0x2fefebfeabfeabfeabfefeaefebfeaababbfefeaeff

def jb39 : List Bool := bs 48 0xaaaeaeffaaff

/-! The tapes behind the erased runs -/

def cb0 : B :=
  .lev false (bs 278 0x175d5d55755fd7f55fff55fdfff557f5fd57f7f5fff55fdfd7ffd7f555fd555fd7f555) (bs 289
    0xbaeaeaabaafebfaafffaafefffaabfafeabfbfafffaafefebffebfaaafebfaafebfafeab) 20 (List.flatten [gs 6, [.ink 2 jb10], gs 4]) 3 ⟨bs 24 0xbfabaa, bs 28 0xbfababf, bs 26
    0x2fefeaa, bs 30 0x2fefeabf⟩ (bs 217 0xbaeaeafebaafebfafeababfaeaaffaeabfaaeabfebabaaaeaeffab)

def cb1 : B :=
  .sep false (bs 36 0x5fd57f555) 20 0 (bs 57 0x3f83e0fbffe0f8) false cb0
  ⟨[1, 1, 1], 0, bs 122 0x2abfefeffaaaeffaebbfaaeabfafeab, (List.flatten [gs 4, [.ink 2 jb11, .go [] 0, .go [1] 0], gs 6, [.ink 2 jb12, .go [] 0, .go [] 0, .go [0] 2, .ink
    1 jb13], gs 4]), (.lev 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 30 0x3fafefeb))⟩

def cb2 : B :=
  .sep false (bs 36 0x5fd57f555) 20 0 (bs 57 0x3f83e0fbffe0f8) true cb0
  ⟨[1, 1, 1], 0, bs 120 0xaaffbfbfeaabbfebaeaaaeabfafeab, (List.flatten [gs 4, [.ink 2 jb11], gs 3, [.go [1] 0, .go [] 0, .go [1] 0], gs 4, [.ink 2 jb18], gs 5, [.go [0]
    2], gs 3, [.go [] 1], gs 7, [.go [] 1]]), (.lev 10 ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩ (bs 28 0xfeaaaab))⟩

def cb3 : B :=
  .lev false (bs 206 0x3ffffffff57f55557ffffffffffffffffffffffffffd5fd7f555) (bs 217 0x1ffffffffabfaaabfaaaaaaaaaaaaaaaaaaaaaaaaaaaaafebfafeab) 20 (List.flatten [gs 28,
    [.ink 2 jb25], gs 4]) 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 61 0x1ffffffffbfaaaab)

def cb4 : B :=
  .run false (bs 102 0x157ffd7ffd57f7f5fff57f5555) (bs 113 0xabffebffeabfbffeaaaaabaafeab) 20 (gs 9) (bs 151 0x7faafffafffaafeffffffbfbfefeffbfabbfeb) (bs 161
    0xfbe3f83ff80ffe03ff8fef8fefff83e000fff800) false cb3
  ⟨[1, 1, 1, 1, 1], 0, bs 410 0x2feffbfbfefeffbfbfefeffbfbfefeffbfbfefeffbfbfefeffbfbfeaabbfebafffefebbfaaeaabbfebbfefeffbfbfefeaeffaeb, (List.flatten [gs 8, [.ink 2 jb26],
    gs 9, [.go [1, 2] 2, .go [] 0, .go [] 0, .ink 2 jb27], gs 26]), (.lev 14 ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩ (bs
    254 0x3faffabafeaebfabafeaebfabafeaebfabafeaebfabafeaebfabfeaafeaafeab))⟩

def cb5 : B :=
  .sep false (bs 20 0x55fd5) 20 0 (bs 41 0x3ffefff8) false cb4
  ⟨[1, 1, 1], 0, bs 260 0xbfbfeabfeabfefeffbfabbfebaefeffbfabbfefeffbfbfefeaeffaebababffeab, (List.flatten [gs 3, [.go [1] 0], gs 12, [.ink 2 jb28, .go [] 0, .go [] 0, .ink
    1 jb11], gs 4]), (.lev 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 166 0x2feffaaffaaffbfbfefeaeffaebbfbfeffffeaaaab))⟩

def cb6 : B :=
  .sep false (bs 20 0x55fd5) 20 0 (bs 41 0x3ffefff8) true cb4
  ⟨[1, 1], 0, bs 262 0x2feffaaffaaffbfbfefeaeffaebbfbfefeaeffbfbfefeffbfabbfebaeffabffeab, (List.flatten [gs 3, [.go [1] 0], gs 3, [.go [1] 0, .ink 2 jb29, .go [] 0, .go
    [1, 1] 0], gs 18]), (.lev 11 ⟨bs 58 0x2fefebfeabfeaaa, bs 62 0x2fefebfeabfeaabf, bs 60 0xbfbfaffaaffbfaa, bs 64 0xbfbfaffaaffbfabf⟩ (bs 188
    0xbfbfeabfebfaffffefffaabffebfbfefeabaafffafebfab))⟩

def cb7 : B :=
  .run false (bs 102 0x157ffd7ffd57f7f5fff57f5555) (bs 113 0xabffebffeabfbffeaaaaabaafeab) 20 (gs 9) (bs 151 0x7faafffafffaafeffffffbfbfefeffbfabbfeb) (bs 161
    0xfbe3f83ff80ffe03ff8fef8fefff83e000fff800) true cb3
  ⟨[1, 1, 1, 1, 1], 0, bs 408 0xbfbfefeffbfbfefeffbfbfefeffbfbfefeffbfbfefeffbfbfefeffabfaffaaffaafebbfaaeaabbfebbfefeffbfbfefeaeffaeb, (List.flatten [gs 4, [.go [2] 2], gs
    3, [.ink 2 jb26], gs 10, [.ink 2 jb30], gs 10, [.ink 2 jb16], gs 6]), (.lev 4 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 272
    0xfebfeaebfabafeaebfabafeaebfabafeaebfabafeaebfabafeaebfbffeabfafeabab))⟩

def cb8 : B :=
  .sep false (bs 20 0x55fd5) 20 0 (bs 41 0x3ffefff8) false cb7
  ⟨[1, 1, 1], 0, bs 284 0xbfbfefeffaebaafebfefeffbfabbfebaefeffbfabbfefeffbfbfefeaeffaebababffeab, (List.flatten [gs 3, [.go [1] 0], gs 12, [.ink 2 jb28, .go [] 0, .go []
    0, .ink 1 jb11], gs 4]), (.lev 3 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 190 0x2feffbfbfebaeabfaffbfbfefeaeffaebbfbfeffffeaaaab))⟩

def cb9 : B :=
  .sep false (bs 20 0x55fd5) 20 0 (bs 41 0x3ffefff8) true cb7
  ⟨[1, 1], 0, bs 286 0x2feffbfbfebaeabfaffbfbfefeaeffaebbfbfefeaeffbfbfefeffbfabbfebaeffabffeab, (List.flatten [gs 3, [.go [1] 0], gs 3, [.go [1] 0, .ink 2 jb29, .go [] 0,
    .go [1, 1] 0], gs 18]), (.lev 11 ⟨bs 58 0x2fefebfeabfeaaa, bs 62 0x2fefebfeabfeaabf, bs 60 0xbfbfaffaaffbfaa, bs 64 0xbfbfaffaaffbfabf⟩ (bs 212
    0xbfbfefeffaebaafffaffffefffaabffebfbfefeabaafffafebfab))⟩

def cb10 : B :=
  .lev false (bs 160 0xdff555d5557f5fdfd7ffd57f7f5fff5fd5557f55) (bs 171 0x6ffaaaeaaabfafefebffeabfbfaffffeaaafeabaaab) 20 (gs 44) 23 ⟨bs 78 0x2abfeabfeabfeabfeaaa, bs 82
    0x2abfeabfeabfeabfeaabf, bs 80 0xaaffaaffaaffaaffbfaa, bs 84 0xaaffaaffaaffaaffbfabf⟩ (bs 131 0x6ffaafffaafebfaaeffaeaefebfbfbfab)

def cb11 : B :=
  .sep false (bs 52 0x5fd57ffd57f55) 20 0 (bs 73 0x3f83e03ffe03ffe0f8) false cb10
  ⟨[1, 1, 1], 0, bs 68 0xbfafebfabaaabaaab, (List.flatten [gs 7, [.go [2] 2], gs 7]), (.conv [1] (bs 136 0xfebfefebffefffeabfefeafebaebaebaeb) (bs 130
    0x1f7df7df7df7dffffc7ffc1fdfff1fc1f) 1 (bs 138 0x2feabbfeafebabaaffaaaabaebaebaebaeb) 30 [] 9 ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36
    0xaaffbfabf⟩ (bs 294 0x2aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefeabbfeafebab))⟩

def cb12 : B :=
  .sep false (bs 52 0x5fd57ffd57f55) 20 0 (bs 73 0x3f83e03ffe03ffe0f8) true cb10
  ⟨[1, 1, 1], 0, bs 66 0x2aafebfabaaabaaab, (List.flatten [gs 15, [.go [1] 2]]), (.lev 9 ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩ (bs 54
    0x3ffeaaaeafebab))⟩

def cb13 : B :=
  .lev false (bs 116 0xd57f5555fff5fff55fdfff5fff555) (bs 127 0x6abfaaaafffaffffeffffeaaaeaafeab) 20 (List.flatten [gs 4, [.ink 2 jb8], gs 29]) 16 ⟨bs 42 0x2feffbfabaa, bs
    46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩ (bs 83 0x6bffeaabafeabfeaafeab)

def cb14 : B :=
  .sep false (bs 50 0x157f7f5fff555) 20 0 (bs 71 0xfe0fbfff800ffe0f8) false cb13
  ⟨[1, 1, 1, 1], 0, bs 100 0xbffebaabfefeababbfeaafeab, (List.flatten [gs 7, [.go [1] 0, .ink 2 jb35], gs 3, [.go [0] 2, .go [] 1, .go [] 0, .go [] 1, .ink 1 jb16], gs 7]),
    (.conv [1] (bs 50 0x3ffefeafebaeb) (bs 44 0x7df7df7ffff) 0 (bs 44 0xaaaabaebaeb) 30 [.ink 2 jb35, .ink 1 jb16] 5 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20
    0xbfabf⟩ (bs 240 0xabababababababababababababababababababababababababababababab))⟩

def cb15 : B :=
  .sep false (bs 50 0x157f7f5fff555) 20 0 (bs 71 0xfe0fbfff800ffe0f8) true cb13
  ⟨[1, 1, 1], 0, bs 102 0x2feaeffaebfeaababbfeaafeab, (List.flatten [gs 3, [.go [1] 0, .go [1, 2, 3] 2, .go [] 1], gs 5, [.go [1] 2, .go [] 0]]), (.over [1] (bs 176
    0xfebfefffaffaaffaaffbfabbfaffaaaeaeffbfabbfeb) (bs 170 0x1f7c7f07ff1fdfdfff01f7f07ff1fff1fff01f1fc1f) 1 (bs 178 0x2fefebaabfeabfeabfefeaefebfeaababbfefeaeffaeb)
    [.run [.go [] 0, .ink 2 jb38] 12 ([]) 12, .run [.go [] 0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12,
    .far 0 (bs 29 0xf8fff80) [2] (bs 44 0xfebbfeabfeb)] (bs 44 0xfebbfeabfeb) 30 (List.flatten [[.ink 2 jb38], gs 3, [.ink 1 jb39], gs 6, [.ink 2 jb2], gs 4, [.ink 1
    jb3], gs 8]) 5 ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩ (bs 208 0xababababababababababababababababababababababfebaaaab))⟩

/-! How the new stocks are used -/

def lb0 : Kind :=
  .fast [.run [.go [] 0, .ink 1 jb2] 12 (bs 60 0xbfaabfebaaabfeb) 12] [.run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 jb1] 12 (bs 46
    0x2fffaafffeab) 12, .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12, .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12,
    .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12, .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90
    0x2feaafffeabfaeaefeffaeb), .run [.go [] 0, .ink 2 jb2] 12 (bs 64 0xbfaabfffaafebfeb) 12, .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb), .run
    [.go [] 0, .ink 1 jb3] 12 (bs 60 0xbfaabfebaaabfeb) 12] (bs 60 0xbfaabfebaaabfeb) 0 6 2

def lb1 : Kind :=
  .fast [.run [.go [] 0] 12 (bs 120 0xbffeffaeaebaafffabfaaaeaeffaeb) 12, .run [.go [] 0, .ink 2 jb14] 12 (bs 80 0xbffeffaeaebafeaaaaab) 12, .run [.go [] 0] 12 (bs 84
    0xbffeffaeaebafeaaaafeb) 12, .run [.go [] 0] 12 (bs 88 0xbffeffaeaebafeabfaaaeb) 12, .run [.go [] 0] 12 (bs 92 0xbffeffaeaebafeabfabfaeb) 12, .run [.go [] 0] 12 (bs
    96 0xbffeffaeaebafebfaaaabaeb) 12, .run [.go [] 0] 12 (bs 100 0xbffeffaeaebafebfaaafebaeb) 12, .run [.go [] 0] 12 (bs 104 0xbffeffaeaebafebfbfaaaebaeb) 12, .run [.go
    [] 0] 12 (bs 108 0xbffeffaeaebafebfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 nb0] 12 (bs 68 0xbffeffaffaffafeab) 12, .run [.go [] 0] 12 (bs 72 0xbffeffaffaffafefeb) 12,
    .run [.go [] 0] 12 (bs 76 0xbffeffaffafffefeaeb) 12, .run [.go [] 0] 12 (bs 80 0xbffeffaffafffefffaeb) 12, .run [.go [] 0] 12 (bs 84 0xbffeffafffffaaaeffaeb) 12, .run
    [.go [] 0] 12 (bs 112 0xbfaabfebaafeabfaeffaaaeffaeb) 9, .run [.go [] 0] 12 (bs 116 0xbffeabfebaaaebfbfeffaaaeffaeb) 12, .run [.go [] 0] 12 (bs 120
    0xbffeabfebabffeabafeffaaaeffaeb) 12, .run [.go [] 0] 12 (bs 124 0xbffeabfebabffeabfefeffaaaeffaeb) 12, .run [.go [] 0] 12 (bs 128 0xbffeabfffabfbfeabfefeffaaaeffaeb)
    12, .run [.go [] 0] 12 (bs 132 0xbffeabfffbfbfbfeabfefeffaaaeffaeb) 12, .run [.go [] 0, .ink 2 jb15] 12 (bs 48 0xbffebfaabfab) 12, .run [.go [] 0] 12 (bs 52
    0xbffebfaabffeb) 12, .run [.go [] 0] 12 (bs 56 0xbffebffebfbfeb) 12, .run [.go [] 0] 12 (bs 60 0xbffebffffbfbfeb) 12, .far 0 (bs 53 0xf80ffe0000f80) [4] (bs 84
    0xbfaabfffaafebabbfbfeb), .run [.go [] 0, .ink 1 jb2] 12 (bs 64 0xbfaabfffaafebfeb) 12] [.far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb), .run
    [.go [] 0, .ink 1 jb3] 12 (bs 60 0xbfaabfebaaabfeb) 12, .run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 jb1] 12 (bs 46 0x2fffaafffeab) 12,
    .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12, .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12, .run [.go [] 0] 12 (bs
    62 0x2fffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12, .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90 0x2feaafffeabfaeaefeffaeb), .run [.go [] 0,
    .ink 2 jb2] 12 (bs 64 0xbfaabfffaafebfeb) 12] (bs 64 0xbfaabfffaafebfeb) 1 6 2

def lb2 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [.run [.go [] 0, .ink 2 jb17] 12 (bs 10 0x3eb) 13, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, .run [.go [] 0] 12
    (bs 34 0x2feabfaeb) 12, .far 0 (bs 27 0x3efbffe) [0] (bs 26 0x2aabaeb)] 1

def lb3 : Kind :=
  .fast [.run [.go [] 0, .ink 2 jb2] 12 (bs 60 0xbfaabfebaaabfeb) 12] [.run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12, .run [.go [] 0, .ink 1 jb1] 12 (bs 46
    0x2fffaafffeab) 12, .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12, .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12,
    .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12, .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90
    0x2feaafffeabfaeaefeffaeb), .run [.go [] 0, .ink 2 jb2] 12 (bs 64 0xbfaabfffaafebfeb) 12, .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb), .run
    [.go [] 0, .ink 1 jb3] 12 (bs 60 0xbfaabfebaaabfeb) 12] (bs 60 0xbfaabfebaaabfeb) 0 6 2

def lb4 : Kind :=
  .fast [.run [.go [] 0] 12 (bs 182 0x2fefffbfaefebfefeffaaafebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 186 0x2fefffbfaefebfefeffbfaaaebaebaebaebaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 190 0x2fefffbfaefebfefeffbfabfaebaebaebaebaebaebaebaeb) 12, .far 0 (bs 183 0x3efbefbefbefbefbefbefbefbffff80ffe03efe003fffe) [1] (bs 190
    0x3faeaabbfefebfefeffaaaabaebaebaebaebaebaebaebaeb), .run [.go [] 0] 12 (bs 194 0x3faeaabbfefebfefeffaaafebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 198
    0x3faeaabbfefebfefeffbfaaaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 202 0x3faeaabbfefebfefeffbfabfaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs
    206 0x3faeafebafefebfefeffaaaabaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 210 0x3faeafebafefebfefeffaaafebaebaebaebaebaebaebaebaebaeb) 12, .run [.go []
    0] 12 (bs 214 0x3faeafebafefebfefeffbfaaaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 218 0x3faeafebafefebfefeffbfabfaebaebaebaebaebaebaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 222 0x3faeafebfefefebfefeffaaaabaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 226
    0x3faeafebfefefebfefeffaaafebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 230 0x3faeafebfefefebfefeffbfaaaebaebaebaebaebaebaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 234 0x3faeafebfefefebfefeffbfabfaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 238
    0x3ffeaafebfefefebfefeffaaaabaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 242 0x3ffeaafebfefefebfefeffaaafebaebaebaebaebaebaebaebaebaebaebaeb) 12,
    .run [.go [] 0] 12 (bs 246 0x3ffeaafebfefefebfefeffbfaaaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 250
    0x3ffeaafebfefefebfefeffbfabfaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 254 0x3ffffaafebfefefebfefeffaaaabaebaebaebaebaebaebaebaebaebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 258 0x3ffffaafebfefefebfefeffaaafebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 262
    0x3ffffaafebfefefebfefeffbfaaaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 266
    0x3ffffaafebfefefebfefeffbfabfaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 294
    0x3faeaabfaeffaafebfefefebfefeffaaaabaebaebaebaebaebaebaebaebaebaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 298
    0x3faeaabfaeffaafebfefefebfefeffaaafebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 302
    0x3faeaabfaeffaafebfefefebfefeffbfaaaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 306
    0x3faeaabfaeffaafebfefefebfefeffbfabfaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 310
    0x3faefebfbfeffaafebfefefebfefeffaaaabaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 314
    0x3faefebfbfeffaafebfefefebfefeffaaafebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 318
    0x3faefebfbfeffaafebfefefebfefeffbfaaaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 322
    0x3faefebfbfeffaafebfefefebfefeffbfabfaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 350
    0x3faeaaaaeaefeabafeffaafebfefefebfefeffaaaabaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 354
    0x3faeaaaaeaefeabafeffaafebfefefebfefeffaaafebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 358
    0x3faeaaaaeaefeabafeffaafebfefefebfefeffbfaaaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 362
    0x3faeaaaaeaefeabafeffaafebfefefebfefeffbfabfaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 366
    0x3faeaaaaeaefeabfefeffaafebfefefebfefeffaaaabaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 370
    0x3faeaaaaeaefeabfefeffaafebfefefebfefeffaaafebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 374
    0x3faeaaaaeaefeabfefeffaafebfefefebfefeffbfaaaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 378
    0x3faeaaaaeaefeabfefeffaafebfefefebfefeffbfabfaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 35 nb2] 12 (bs 52 0xfebafeaababab) 12,
    .run [.go [] 0] 12 (bs 56 0xfebafeaababfeb) 12, .run [.go [] 0] 12 (bs 60 0xfebafeabfaabfeb) 12, .run [.go [] 0] 12 (bs 64 0xfebafeabffeabfeb) 12, .run [.go [] 0] 12
    (bs 84 0xbfaabfffaaebfbfeabfeb) 10, .run [.go [] 0] 12 (bs 88 0xbfaabfffaaffbfbfeabfeb) 12, .far 0 (bs 81 0xf8fff80ffe3ffefe0f80) [4] (bs 112
    0xbfaabfebaaababaaffbfbfeabfeb), .run [.go [] 0, .ink 1 jb21] 12 (bs 60 0xbfaabfebaaabfeb) 12] [.run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12, .run [.go [] 0, .ink
    1 jb1] 12 (bs 46 0x2fffaafffeab) 12, .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12, .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12, .run [.go [] 0] 12 (bs 58
    0x2fffafeaafffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12, .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12, .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs
    90 0x2feaafffeabfaeaefeffaeb), .run [.go [] 0, .ink 2 jb2] 12 (bs 64 0xbfaabfffaafebfeb) 12, .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb),
    .run [.go [] 0, .ink 1 jb3] 12 (bs 60 0xbfaabfebaaabfeb) 12] (bs 60 0xbfaabfebaaabfeb) 1 6 2

def lb5 : Kind :=
  .fast [.run [.go [] 0] 12 (bs 174 0x2feaafffaaaaaabfebabbfbfeaabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 178 0x2feaafffaaaaaabfebabbfbfefeaabaebaebaebaebaeb) 12, .run
    [.go [] 0] 12 (bs 182 0x2feaafffaaaaaabfebabbfbfefeafebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 12 nb3] 12 (bs 82 0x2feaafffaaaaaabfebfeb) 12, .run [.go [] 0] 12 (bs
    86 0x2feaafffaaaafebfaabfeb) 12, .run [.go [] 0] 12 (bs 90 0x2feaafffaaaafebffeabfeb) 12, .run [.go [] 0] 12 (bs 94 0x2feaafffabfaafffbfeabfeb) 12, .run [.go [] 0] 12
    (bs 98 0x2feaafffabfafeabfbfeabfeb) 12, .run [.go [] 0] 12 (bs 102 0x2feaafffabfafebfbfbfeabfeb) 12, .run [.go [] 0, .ink 1 jb23] 12 (bs 66 0x2feafeaaaabfafeab) 12,
    .run [.go [] 0] 12 (bs 70 0x2feafeaaaabfafefeb) 12, .run [.go [] 0] 12 (bs 74 0x2feafeaaaabffefeaeb) 12, .run [.go [] 0] 12 (bs 78 0x2feafeaaaabffefffaeb) 12, .run
    [.go [] 0, .ink 2 jb11] 12 (bs 46 0x2feafeafeaab) 12, .run [.go [] 0] 12 (bs 50 0x2feafeafeafeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafefeaaaaeb) 12, .run [.go [] 0]
    12 (bs 58 0x2feafefeaabfaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feafefefeaabaeb) 12, .run [.go [] 0] 12 (bs 66 0x2feafefefeafebaeb) 12, .run [.go [] 0, .lev 4 nb0] 12
    (bs 32 0xbfbfbfab) 12, .run [.go [] 0] 12 (bs 36 0xbfbfbffeb) 12, .far 0 (bs 29 0xf800ffe) [0, 0] (bs 16 0xbfeb)] [.far 0 (bs 9 0xf8) [1] (bs 16 0xbfeb)] (bs 16
    0xbfeb) 2 0 1

def lb6 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [.run [.go [] 0, .ink 1 jb1] 12 (bs 74 0x2aafffbfeaabbfebfeb) 12, .run [.go [] 0] 12 (bs 70 0x3eabfbfeafebaabfeb)
    13, .run [.go [] 0] 12 (bs 74 0x3eabfbfeafebfeabfeb) 12, .run [.go [] 0] 12 (bs 94 0x2feaaaeaabaaaafebfeabfeb) 10, .run [.go [] 0] 12 (bs 98
    0x2feaaaeaababfaafebfeabfeb) 12, .run [.go [] 0, .ink 1 jb24] 12 (bs 54 0x2feaaaeabfaaab) 12, .run [.go [] 0] 12 (bs 58 0x2feaaaeabfaafeb) 12, .run [.go [] 0, .lev 2
    nb4] 12 (bs 28 0xbfaafeb) 12, .far 0 (bs 21 0xfbffe) [0] (bs 20 0xaaaeb)] 0

def lb7 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 82 0x3faeffaaafebaebaebaeb) 12, .run [.go [] 0] 12 (bs 86 0x3faeffbfaaaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 90 0x3faeffbfabfaebaebaebaeb)
    12, .run [.go [] 0] 12 (bs 118 0x3faeaaaaeaeffaaaabaebaebaebaeb) 9, .run [.go [] 0] 12 (bs 122 0x3faeaaaaeaeffaaafebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 126
    0x3faeaaaaeaeffbfaaaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 130 0x3faeaaaaeaeffbfabfaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 134
    0x3faebfaaaeaeffaaaabaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 138 0x3faebfaaaeaeffaaafebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 142
    0x3faebfaaaeaeffbfaaaebaebaebaebaebaeb) 12, .run [.go [] 0] 12 (bs 146 0x3faebfaaaeaeffbfabfaebaebaebaebaebaeb) 12, .run [.go [] 0, .lev 13 nb6] 12 (bs 42
    0x2feaafffeab) 10, .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12, .run
    [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12, .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12, .run [.go [] 0, .ink 2 jb2] 12 (bs 44 0xfebfeafebab) 11, .run [.go [] 0]
    12 (bs 48 0xfebfeafebfeb) 12, .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12, .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12, .run [.go [] 0, .ink 1 jb3] 12 (bs 36
    0xbfaaaaaab) 11, .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12, .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12, .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12, .run [.go []
    0] 12 (bs 52 0xbfabfaaaabaeb) 12, .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12, .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12, .run [.go [] 0] 12 (bs 64
    0xbfabfbfabfaebaeb) 12, .run [.go [] 0, .lev 5 nb0, .lev 1 nb0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb)
    12]

def lb8 : Kind :=
  .slow [.run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12, .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12, .run [.go [] 0] 12 (bs 50 0x2feafebaebaeb) 12, .run [.go [] 0, .lev 6
    nb0] 12 (bs 12 0xfeb) 11, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

def lb9 : Kind :=
  .fast [] [.far 0 (bs 51 0x3e3fbffe3f83e) [1] (bs 58 0x2feabbfeaabbfeb)] (bs 58 0x2feabbfeaabbfeb) 0 0 1

def lb10 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [] 0

/-! The strings.  even, odd: the numbers of words of the blocks, the first run first.  F, p, S, R: the string in front of the first run, and the packet that erases it. -/

/-- Gap 31: even, even. -/
def betw0 : MoreC :=
  ⟨bs 163 0x2feaaafefeabfaaefeaeaaabfbffffaafebfafeab, (List.flatten [gs 15, [.ink 2 jb0, .go [] 0, .go [] 0, .ink 1 jb1], gs 9]), bs 133
    0x1febfabfbffebaaabffffffbfabfaebaeb, bs 143 0x3efbefbeffffe000fe0f83ef8fe0ffe0f800, false, cb1,
  ⟨[1, 1, 1, 1, 1], 0, bs 274 0x2fefebfebaaaefebfefeffaebaaaeffaebbfaaefeaefffffbffebaeaeaaaaebaebaeb, (List.flatten [[.lev 6 nb0], gs 9, [.go [1] 0, .ink 1 jb4], gs 7,
    [.go [1] 0], gs 12, [.lev 11 nb1], gs 9, [.ink 2 jb5], gs 5, [.go [1, 1, 1, 2] 2, .go [] 0, .go [] 0, .ink 3 jb6], gs 10, [.ink 2 jb7], gs 8, [.lev 5 nb0], gs 6,
    [.ink 2 jb8], gs 11, [.go [] 1, .ink 2 jb9], gs 4, [.ink 2 jb8], gs 15, [.go [1] 2, .lev 9 nb1, .go [] 0, .go [1] 2, .go [] 0]]), [1], bs 54 0x3ffeaafffefeff, bs 48
    0x7c07ff7f07c0, 4, bs 80 0xbfaabfebaaababbfbfeb⟩⟩

/-- Gap 31: odd, even. -/
def betw1 : MoreC :=
  ⟨bs 163 0x2feaaafefeabfaaefeaeaaabfbffffaafebfafeab, (List.flatten [gs 15, [.ink 2 jb0, .go [] 0, .go [] 0, .ink 1 jb1], gs 9]), bs 133
    0x1febfabfbffebaaabffffffbfabfaebaeb, bs 143 0x3efbefbeffffe000fe0f83ef8fe0ffe0f800, true, cb1,
  ⟨[1, 1, 1, 1, 1], 0, bs 272 0xbfbfaffaeaabbfaffbfbfebaeaabbfebaeaaaefeaefffffbffebaeaeaaaaebaebaeb, (List.flatten [[.lev 6 nb0], gs 10, [.ink 1 jb4], gs 20, [.lev 11
    nb1], gs 4, [.ink 2 jb8], gs 9, [.ink 2 jb16], gs 4, [.ink 2 jb11], gs 9, [.lev 6 nb0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 jb3, .go [] 0, .go [1] 0, .go [] 0, .go
    [] 0]]), [1, 1, 2, 3], bs 108 0xbfbfafffeabfaebbffebfebbfeb, bs 108 0x7df1fc01fffc07dfff7dfdf001f, 1, bs 116 0xbffeffaeaebaafffaaaaaeaeffaeb⟩⟩

/-- Gap 31: even, odd. -/
def betw2 : MoreC :=
  ⟨bs 163 0x2feaaafefeabfaaefeaeaaabfbffffaafebfafeab, (List.flatten [gs 15, [.ink 2 jb0, .go [] 0, .go [] 0, .ink 1 jb1], gs 9]), bs 133
    0x1febfabfbffebaaabffffffbfabfaebaeb, bs 143 0x3efbefbeffffe000fe0f83ef8fe0ffe0f800, false, cb2,
  ⟨[1, 1, 1, 1, 1], 0, bs 264 0xaafebfeabfeabfefeffaebaaaeffaebbfaaefeaefffffbffebaeaeaaaaebaebaeb, (List.flatten [[.lev 6 nb0], gs 9, [.go [1] 0, .ink 1 jb4], gs 7, [.go
    [1] 0], gs 12, [.lev 11 nb1], gs 9, [.ink 2 jb5], gs 5, [.go [1] 0, .go [] 0, .go [] 0, .ink 3 jb6], gs 10, [.ink 2 jb7, .go [] 0, .go [] 0, .lev 2 nb0, .go [] 0, .go
    [1, 1] 0, .ink 1 jb11], gs 3, [.go [] 1, .go [1] 3], gs 3]), [1], bs 84 0xfffaafeabfefefeabbfeb, bs 78 0x1f7c7f07c1ffc7ffdfff, 0, bs 78 0x2aabaaffbfbfaaeffaeb⟩⟩

/-- Gap 31: odd, odd. -/
def betw3 : MoreC :=
  ⟨bs 163 0x2feaaafefeabfaaefeaeaaabfbffffaafebfafeab, (List.flatten [gs 15, [.ink 2 jb0, .go [] 0, .go [] 0, .ink 1 jb1], gs 9]), bs 133
    0x1febfabfbffebaaabffffffbfabfaebaeb, bs 143 0x3efbefbeffffe000fe0f83ef8fe0ffe0f800, true, cb2,
  ⟨[1, 1, 1, 1, 1], 0, bs 262 0x2abfaffaaffaaffbfbfebaeaabbfebaeaaaefeaefffffbffebaeaeaaaaebaebaeb, (List.flatten [[.lev 6 nb0], gs 10, [.ink 1 jb4], gs 20, [.lev 11 nb1],
    gs 4, [.ink 2 jb8], gs 9, [.ink 2 jb16], gs 4, [.ink 2 jb11], gs 9, [.lev 6 nb0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 jb3, .go [] 0, .go [1] 0], gs 3, [.go [1, 1]
    0], gs 3, [.ink 2 jb19, .go [] 0, .go [0] 2], gs 4, [.ink 2 jb20, .go [] 0, .go [1] 2, .go [] 0, .go [1] 2, .go [] 0]]), [1], bs 60 0xfffaabfffbfbfeb, bs 54
    0x1f7c07ff7f07c0, 4, bs 86 0x2feaaffaeaaaeaefeffaeb⟩⟩

/-- Gap 582: even, even, even. -/
def betw4 : MoreC :=
  ⟨bs 163 0x2afffaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 193 0x1feabffeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 203
    0x3ef8fefff80ffe3ffe0003fbffe0f83efffe03ffe0f80fff800, false, cb5,
  ⟨[1, 1, 1, 1, 1], 0, bs 346 0x2aabbfebbfbfefeffaafeabbfeabfefeffaebfffaaeaaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jb15], gs 5, [.go [1,
    1, 1] 0, .ink 1 jb22], gs 3, [.ink 1 jb1], gs 18, [.lev 10 nb3], gs 7, [.ink 1 jb23], gs 4, [.ink 2 jb11], gs 6, [.lev 4 nb0, .go [] 0, .go [1] 1, .ink 1 jb14], gs 6,
    [.ink 1 jb24], gs 4, [.lev 3 nb0], gs 11, [.go [1] 2], gs 15]), [1], bs 176 0xfffafeabffffaffbfbfefeafebaebaebaebaebaebaeb, bs 170
    0x1f7df7df7df7df7df7df7dffffc07ff01f0007ffc1f, 1, bs 178 0x2fefffbfaefebfefeffaaaabaebaebaebaebaebaebaeb⟩⟩

/-- Gap 582: odd, even, even. -/
def betw5 : MoreC :=
  ⟨bs 163 0x2afffaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 193 0x1feabffeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 203
    0x3ef8fefff80ffe3ffe0003fbffe0f83efffe03ffe0f80fff800, true, cb5,
  ⟨[1, 1, 1, 1, 1], 0, bs 344 0xaaaeffaefeffbfbfeabfaaeffafebfabfeabfeaaaeaaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jb15], gs 6, [.ink 1
    jb22], gs 3, [.ink 1 jb1], gs 18, [.lev 10 nb3], gs 3, [.go [1] 0, .ink 1 jb1], gs 6, [.ink 1 jb24, .go [] 0, .go [] 0, .lev 2 nb4], gs 4, [.go [1] 1, .lev 4 nb4], gs
    6, [.ink 1 jb24], gs 4, [.lev 3 nb0], gs 11, [.go [1] 2], gs 15]), [1], bs 176 0xfffafeabffffaffbfbfefeafebaebaebaebaebaebaeb, bs 170
    0x1f7df7df7df7df7df7df7dffffc07ff01f0007ffc1f, 1, bs 178 0x2fefffbfaefebfefeffaaaabaebaebaebaebaebaebaeb⟩⟩

/-- Gap 582: even, odd, even. -/
def betw6 : MoreC :=
  ⟨bs 163 0x2afffaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 193 0x1feabffeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 203
    0x3ef8fefff80ffe3ffe0003fbffe0f83efffe03ffe0f80fff800, false, cb6,
  ⟨[1, 1, 1, 1, 1], 0, bs 246 0x2abfefeffaebfffaaeaaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jb15], gs 5, [.go [1, 1, 0] 2, .ink 1 jb22], gs
    3, [.ink 1 jb1], gs 17]), [1], bs 168 0xfebffeffaefffebaffffefeffbfabfaebaebaebaeb, bs 162 0x1f7df7df7df7df7ffff01ffc0001f7c01fc1fdfff, 1, bs 170
    0x2feaafffaaaaaabfebabbfbfeaaaaebaebaebaebaeb⟩⟩

/-- Gap 582: odd, odd, even. -/
def betw7 : MoreC :=
  ⟨bs 163 0x2afffaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 193 0x1feabffeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 203
    0x3ef8fefff80ffe3ffe0003fbffe0f83efffe03ffe0f80fff800, true, cb6,
  ⟨[1, 1, 1, 1, 1], 0, bs 244 0xafebfabfeabfeaaaeaaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jb15], gs 6, [.ink 1 jb22], gs 3, [.ink 1 jb1],
    gs 18, [.lev 10 nb3], gs 3]), [0, 3], bs 96 0xafffafebfafeabfbffffaaff, bs 92 0x7c7ffdfdf1fdfff001f7fff, 0, bs 92 0xaabffeffaaaeffaeaeabfeb⟩⟩

/-- Gap 582: even, even, odd. -/
def betw8 : MoreC :=
  ⟨bs 163 0x2afffaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 193 0x1feabffeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 203
    0x3ef8fefff80ffe3ffe0003fbffe0f83efffe03ffe0f80fff800, false, cb8,
  ⟨[1, 1, 1, 1, 1], 0, bs 346 0x2aabbfebbfbfefeffaafeabbfeabfefeffaebfffaaeaaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jb15], gs 5, [.go [1,
    1, 1] 0, .ink 1 jb22], gs 3, [.ink 1 jb1], gs 18, [.lev 10 nb3], gs 7, [.ink 1 jb23], gs 4, [.ink 2 jb11], gs 6, [.lev 4 nb0, .go [] 0, .go [1] 1, .ink 1 jb14], gs 6,
    [.ink 1 jb24], gs 4, [.lev 3 nb0], gs 11, [.go [1] 2], gs 15]), [1], bs 176 0xfffafeabffffaffbfbfefeafebaebaebaebaebaebaeb, bs 170
    0x1f7df7df7df7df7df7df7dffffc07ff01f0007ffc1f, 1, bs 178 0x2fefffbfaefebfefeffaaaabaebaebaebaebaebaebaeb⟩⟩

/-- Gap 582: odd, even, odd. -/
def betw9 : MoreC :=
  ⟨bs 163 0x2afffaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 193 0x1feabffeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 203
    0x3ef8fefff80ffe3ffe0003fbffe0f83efffe03ffe0f80fff800, true, cb8,
  ⟨[1, 1, 1, 1, 1], 0, bs 344 0xaaaeffaefeffbfbfeabfaaeffafebfabfeabfeaaaeaaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jb15], gs 6, [.ink 1
    jb22], gs 3, [.ink 1 jb1], gs 18, [.lev 10 nb3], gs 3, [.go [1] 0, .ink 1 jb1], gs 6, [.ink 1 jb24, .go [] 0, .go [] 0, .lev 2 nb4], gs 4, [.go [1] 1, .lev 4 nb4], gs
    6, [.ink 1 jb24], gs 4, [.lev 3 nb0], gs 11, [.go [1] 2], gs 15]), [1], bs 176 0xfffafeabffffaffbfbfefeafebaebaebaebaebaebaeb, bs 170
    0x1f7df7df7df7df7df7df7dffffc07ff01f0007ffc1f, 1, bs 178 0x2fefffbfaefebfefeffaaaabaebaebaebaebaebaebaeb⟩⟩

/-- Gap 582: even, odd, odd. -/
def betw10 : MoreC :=
  ⟨bs 163 0x2afffaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 193 0x1feabffeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 203
    0x3ef8fefff80ffe3ffe0003fbffe0f83efffe03ffe0f80fff800, false, cb9,
  ⟨[1, 1, 1, 1, 1], 0, bs 246 0x2abfefeffaebfffaaeaaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jb15], gs 5, [.go [1, 1, 0] 2, .ink 1 jb22], gs
    3, [.ink 1 jb1], gs 17]), [1], bs 168 0xfebffeffaefffebaffffefeffbfabfaebaebaebaeb, bs 162 0x1f7df7df7df7df7ffff01ffc0001f7c01fc1fdfff, 1, bs 170
    0x2feaafffaaaaaabfebabbfbfeaaaaebaebaebaebaeb⟩⟩

/-- Gap 582: odd, odd, odd. -/
def betw11 : MoreC :=
  ⟨bs 163 0x2afffaaabfafffafeabffeabfbffffaafebfafeab, (gs 7), bs 193 0x1feabffeaaafebffebfafebfaaaefffffaaffbfbfeaabbfeb, bs 203
    0x3ef8fefff80ffe3ffe0003fbffe0f83efffe03ffe0f80fff800, true, cb9,
  ⟨[1, 1, 1, 1, 1], 0, bs 244 0xafebfabfeabfeaaaeaaaebfbfeaafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 jb15], gs 6, [.ink 1 jb22], gs 3, [.ink 1 jb1],
    gs 18, [.lev 10 nb3], gs 3]), [0, 3], bs 96 0xafffafebfafeabfbffffaaff, bs 92 0x7c7ffdfdf1fdfff001f7fff, 0, bs 92 0xaabffeffaaaeffaeaeabfeb⟩⟩

/-- Gap 800: even, even. -/
def betw12 : MoreC :=
  ⟨bs 155 0x2feaabfaaafeaaabfafebfbfbffefefebfafeab, (List.flatten [gs 11, [.ink 2 jb31], gs 42, [.lev 22 nb5], gs 7, [.ink 2 jb32, .go [] 0]]), bs 53 0x1fffbffffbfaff, bs
    63 0x3e03e0fffffe0000, false, cb11,
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 56 0xbfeaaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 jb13, .go [] 0, .go [1] 0], gs 7, [.go [] 1, .lev 6 nb0, .go [] 0, .go [1] 2],
    gs 9]), [1], bs 68 0xffffefeafebaebaeb, bs 62 0x1f7df7df7dffffc0, 2, bs 78 0x3faeffaaaabaebaebaeb⟩⟩

/-- Gap 800: odd, even. -/
def betw13 : MoreC :=
  ⟨bs 155 0x2feaabfaaafeaaabfafebfbfbffefefebfafeab, (List.flatten [gs 11, [.ink 2 jb31], gs 42, [.lev 22 nb5], gs 7, [.ink 2 jb32, .go [] 0]]), bs 53 0x1fffbffffbfaff, bs
    63 0x3e03e0fffffe0000, true, cb11,
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 54 0x2aeaaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 jb13], gs 9, [.go [2, 3] 2], gs 11, [.go [] 1], gs 8, [.lev 16 nb7], gs 5]),
    [1], bs 44 0xfffbfabfaeb, bs 38 0x1f7df7ffff, 0, bs 38 0x2aaaaebaeb⟩⟩

/-- Gap 800: even, odd. -/
def betw14 : MoreC :=
  ⟨bs 155 0x2feaabfaaafeaaabfafebfbfbffefefebfafeab, (List.flatten [gs 11, [.ink 2 jb31], gs 42, [.lev 22 nb5], gs 7, [.ink 2 jb32, .go [] 0]]), bs 53 0x1fffbffffbfaff, bs
    63 0x3e03e0fffffe0000, false, cb12,
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 56 0xbfeaaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 jb13, .go [] 0, .go [1] 0], gs 7, [.go [] 1, .lev 6 nb0, .go [] 0, .go [1] 2],
    gs 9]), [1], bs 68 0xffffefeafebaebaeb, bs 62 0x1f7df7df7dffffc0, 2, bs 78 0x3faeffaaaabaebaebaeb⟩⟩

/-- Gap 800: odd, odd. -/
def betw15 : MoreC :=
  ⟨bs 155 0x2feaabfaaafeaaabfafebfbfbffefefebfafeab, (List.flatten [gs 11, [.ink 2 jb31], gs 42, [.lev 22 nb5], gs 7, [.ink 2 jb32, .go [] 0]]), bs 53 0x1fffbffffbfaff, bs
    63 0x3e03e0fffffe0000, true, cb12,
  ⟨[1, 1, 1, 1, 1, 1], 0, bs 54 0x2aeaaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 jb13], gs 9, [.go [2, 3] 2], gs 11, [.go [] 1], gs 8, [.lev 16 nb7], gs 5]),
    [1], bs 44 0xfffbfabfaeb, bs 38 0x1f7df7ffff, 0, bs 38 0x2aaaaebaeb⟩⟩

/-- Gap 1210: even, even. -/
def betw16 : MoreC :=
  ⟨bs 295 0x2feaabfaafffafeabffebfaaabfafebfaafffaafffaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jb15], gs 7, [.ink 1 jb22], gs 5, [.ink 2 jb11], gs
    12, [.ink 2 jb33], gs 5, [.ink 2 jb34], gs 5, [.ink 1 jb29], gs 14, [.lev 8 nb0, .go [] 0, .ink 1 jb3], gs 9]), bs 121 0x1febfbfbfafebfafffaafeabfaebaeb, bs 131
    0x3efbefbefffbffe003e0f83e0ffe0f800, false, cb14,
  ⟨[1, 1, 1, 1, 1], 0, bs 270 0x2feffbfbfebbfbfefefeababbfefeaeffaebbfaaefefebfafffbfeaabaaaebaebaeb, (List.flatten [gs 11, [.go [1, 1] 0, .lev 12 nb8], gs 11, [.go [1] 0],
    gs 8, [.lev 11 nb1, .go [] 0, .go [1, 1, 1, 2] 2, .go [] 0, .go [] 0, .ink 1 jb6], gs 4, [.ink 1 jb1], gs 3, [.ink 1 jb1], gs 4, [.ink 1 jb2, .go [] 0, .go [] 0, .ink
    1 jb8], gs 4, [.ink 2 jb8], gs 20, [.lev 11 nb9, .go [] 0, .go [] 0]]), [1], bs 56 0xfebfefffaaaeff, bs 50 0x1f1fdfff1fc1f, 1, bs 58 0x2feabbfeaabbfeb⟩⟩

/-- Gap 1210: odd, even. -/
def betw17 : CalmC :=
  ⟨bs 295 0x2feaabfaafffafeabffebfaaabfafebfaafffaafffaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jb15], gs 7, [.ink 1 jb22], gs 5, [.ink 2 jb11], gs
    12, [.ink 2 jb33], gs 5, [.ink 2 jb34], gs 5, [.ink 1 jb29], gs 14, [.lev 8 nb0, .go [] 0, .ink 1 jb3], gs 9]), bs 121 0x1febfbfbfafebfafffaafeabfaebaeb, bs 131
    0x3efbefbefffbffe003e0f83e0ffe0f800, true, cb14,
  [1, 1, 1, 1, 1], 0, bs 268 0xbfbfefeffaefeffbfbfaaeaeffbfabbfebaeaaaefefebfafffbfeaabaaaebaebaeb, (List.flatten [gs 11, [.go [1] 0, .lev 12 nb8], gs 11, [.go [1] 0], gs
    8, [.lev 11 nb1], gs 3, [.go [1] 0, .ink 1 jb3], gs 14, [.go [1] 0, .ink 1 jb36], gs 5, [.go [1] 0, .lev 4 nb10, .ink 1 jb16]])⟩

/-- Gap 1210: even, odd. -/
def betw18 : MoreC :=
  ⟨bs 295 0x2feaabfaafffafeabffebfaaabfafebfaafffaafffaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jb15], gs 7, [.ink 1 jb22], gs 5, [.ink 2 jb11], gs
    12, [.ink 2 jb33], gs 5, [.ink 2 jb34], gs 5, [.ink 1 jb29], gs 14, [.lev 8 nb0, .go [] 0, .ink 1 jb3], gs 9]), bs 121 0x1febfbfbfafebfafffaafeabfaebaeb, bs 131
    0x3efbefbefffbffe003e0f83e0ffe0f800, false, cb15,
  ⟨[1, 1, 1, 1, 1], 0, bs 426 0x2abfaffaefeffaebaaaeaeffaaffaefefebfeabfeabfeabfefeaefebfeaababbfefeaeffaebbfaaefefebfafffbfeaabaaaebaebaeb, (List.flatten [gs 11, [.go [1,
    1] 0, .lev 12 nb8], gs 11, [.go [1] 0], gs 8, [.lev 11 nb1, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 jb6], gs 4, [.ink 1 jb1], gs 3, [.ink 1 jb1], gs 4,
    [.ink 1 jb2, .go [] 0, .go [] 0, .ink 1 jb8], gs 3, [.go [1, 1, 1, 1] 0], gs 6, [.ink 2 jb37], gs 4, [.ink 2 jb8], gs 18, [.lev 10 nb9], gs 3, [.ink 1 jb1], gs 7,
    [.go [1, 1, 1] 0], gs 24, [.lev 17 nb11], gs 3, [.go [1] 2, .ink 1 jb6], gs 4, [.go [] 1], gs 5, [.go [] 1, .ink 2 jb9], gs 3, [.ink 1 jb1], gs 3, [.go [] 1, .ink 2
    jb11], gs 4, [.go [1] 2, .ink 2 jb8, .go [] 0]]), [1], bs 26 0x3ffeabf, bs 20 0x7dfff, 0, bs 20 0xaaaeb⟩⟩

/-- Gap 1210: odd, odd. -/
def betw19 : CalmC :=
  ⟨bs 295 0x2feaabfaafffafeabffebfaaabfafebfaafffaafffaafffafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 jb15], gs 7, [.ink 1 jb22], gs 5, [.ink 2 jb11], gs
    12, [.ink 2 jb33], gs 5, [.ink 2 jb34], gs 5, [.ink 1 jb29], gs 14, [.lev 8 nb0, .go [] 0, .ink 1 jb3], gs 9]), bs 121 0x1febfbfbfafebfafffaafeabfaebaeb, bs 131
    0x3efbefbefffbffe003e0f83e0ffe0f800, true, cb15,
  [1, 1, 1, 1, 1], 0, bs 424 0xaafebfebbfbfebaeaababbfeabfebbfbfaffaaffaaffaaffbfabbfaffaaaeaeffbfabbfebaeaaaefefebfafffbfeaabaaaebaebaeb, (List.flatten [gs 11, [.go [1] 0,
    .lev 12 nb8], gs 11, [.go [1] 0], gs 8, [.lev 11 nb1], gs 4, [.ink 1 jb3], gs 11, [.go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 jb36], gs 5, [.go [1] 0, .lev 4
    nb12, .ink 1 jb39, .ink 2 jb2, .ink 1 jb3]])⟩

def betwMore : List (MoreC × Kind) := [(betw0, lb0), (betw1, lb1), (betw2, lb2), (betw3, lb3), (betw4, lb4), (betw5, lb4), (betw6, lb5), (betw7, lb6), (betw8, lb4),
    (betw9, lb4), (betw10, lb5), (betw11, lb6), (betw12, lb7), (betw13, lb8), (betw14, lb7), (betw15, lb8), (betw16, lb9), (betw18, lb10)]

def betwCalm : List (CalmC) := [betw17, betw19]

end H60438
