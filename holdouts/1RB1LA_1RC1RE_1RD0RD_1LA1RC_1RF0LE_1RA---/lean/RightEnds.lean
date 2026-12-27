import StockLife

/-!
# The right ends of new stocks: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by a script from the output of `startP` (StockLife.lean); Lean checks every program (`right_ends_ok`).

`rightEnds` has the 38 strings that were found right of a new stock: 36 in 139 random rows (`py/after/random_rows.py`), and those of the real run and of the string `litP`.  With each stands
the program that leads from there to one of the two kinds of rounds.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- The n lowest binary digits of x, lowest first. -/
def bs : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: bs n (x / 2)

/-- n carries that stay in the bottom. -/
def gs (n : Nat) : List Op := List.replicate n (.go [] 0)

/-! Markers and inert strings -/

def me0 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
def me1 : Mark := ⟨bs 80 0xaaaeaeffaaffaafeabaa, bs 84 0xaaaeaeffaaffaafeababf, bs 82 0x2aababbfeabfeabfafeaa, bs 86 0x2aababbfeabfeabfafeabf⟩
def me2 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩
def me3 : Mark := ⟨bs 64 0xbfbfeabfeaababaa, bs 68 0xbfbfeabfeaabababf, bs 66 0x2feffaaffaaaefeaa, bs 70 0x2feffaaffaaaefeabf⟩
def me4 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩
def me5 : Mark := ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩
def me6 : Mark := ⟨bs 46 0x2aababbfeaaa, bs 50 0x2aababbfeaabf, bs 48 0xaaaeaeffbfaa, bs 52 0xaaaeaeffbfabf⟩
def me7 : Mark := ⟨bs 48 0xbfbfeaababaa, bs 52 0xbfbfeaabababf, bs 50 0x2feffaaaefeaa, bs 54 0x2feffaaaefeabf⟩
def me8 : Mark := ⟨bs 56 0xbfabbfeabfeaaa, bs 60 0xbfabbfeabfeaabf, bs 58 0x2feaeffaaffbfaa, bs 62 0x2feaeffaaffbfabf⟩
def me9 : Mark := ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩
def me10 : Mark := ⟨bs 54 0x2aababbfeaabaa, bs 58 0x2aababbfeaababf, bs 56 0xaaaeaeffaafeaa, bs 60 0xaaaeaeffaafeabf⟩
def me11 : Mark := ⟨bs 56 0xaafebfeaababaa, bs 60 0xaafebfeaabababf, bs 58 0x2abfaffaaaefeaa, bs 62 0x2abfaffaaaefeabf⟩
def me12 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩
def me13 : Mark := ⟨bs 56 0xaaaeaeffbfabaa, bs 60 0xaaaeaeffbfababf, bs 58 0x2aababbfefefeaa, bs 62 0x2aababbfefefeabf⟩
def me14 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩
def me15 : Mark := ⟨bs 56 0xbfbfeabfeaabaa, bs 60 0xbfbfeabfeaababf, bs 58 0x2feffaaffaafeaa, bs 62 0x2feffaaffaafeabf⟩
def me16 : Mark := ⟨bs 72 0xbfbfeabfeaabababaa, bs 76 0xbfbfeabfeaababababf, bs 74 0x2feffaaffaaaeaefeaa, bs 78 0x2feffaaffaaaeaefeabf⟩
def me17 : Mark := ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩
def me18 : Mark := ⟨bs 66 0x2abfefefeabbfeaaa, bs 70 0x2abfefefeabbfeaabf, bs 68 0xaaffbfbfaaeffbfaa, bs 72 0xaaffbfbfaaeffbfabf⟩
def me19 : Mark := ⟨bs 92 0xbfbfeabfefeffaafebfeaaa, bs 96 0xbfbfeabfefeffaafebfeaabf, bs 94 0x2feffaaffbfbfeabfaffbfaa, bs 98 0x2feffaaffbfbfeabfaffbfabf⟩
def me20 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩
def me21 : Mark := ⟨bs 92 0xbfbfeabfefefeababbfeaaa, bs 96 0xbfbfeabfefefeababbfeaabf, bs 94 0x2feffaaffbfbfaaeaeffbfaa, bs 98 0x2feffaaffbfbfaaeaeffbfabf⟩
def me22 : Mark := ⟨bs 50 0x2aabbfafeabaa, bs 54 0x2aabbfafeababf, bs 52 0xaaaefebfafeaa, bs 56 0xaaaefebfafeabf⟩
def me23 : Mark := ⟨bs 58 0x2feffaaffbfabaa, bs 62 0x2feffaaffbfababf, bs 60 0xbfbfeabfefefeaa, bs 64 0xbfbfeabfefefeabf⟩
def me24 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩
def ie0 : List Bool := bs 18 0x2feff
def ie1 : List Bool := bs 26 0x2abfaff
def ie2 : List Bool := bs 16 0xaaff
def ie3 : List Bool := bs 24 0xaaaeff
def ie4 : List Bool := bs 50 0x2aababbfefeff
def ie5 : List Bool := bs 48 0xaaffaaffaaff
def ie6 : List Bool := bs 34 0x2abfefeff
def ie7 : List Bool := bs 42 0x2abfaaeaeff
def ie8 : List Bool := bs 52 0xbfbfefeaeaeff
def ie9 : List Bool := bs 28 0xbfbfaff
def ie10 : List Bool := bs 34 0x2feffaaff
def ie11 : List Bool := bs 52 0xbfbfeabfefeff
def ie12 : List Bool := bs 36 0xbfbfefeff
def ie13 : List Bool := bs 90 0x2feffbfbfaaefebfaaeaeff
def ie14 : List Bool := bs 82 0x2feffaaffaaffaaffaaff
def ie15 : List Bool := bs 32 0xaaffaaff
def ie16 : List Bool := bs 44 0xbfbfaffaaff
def ie17 : List Bool := bs 64 0xbfbfefeffbfbfaff
def ie18 : List Bool := bs 26 0x2feaeff
def ie19 : List Bool := bs 42 0x2abfaffaaff
def ie20 : List Bool := bs 68 0xbfbfeabfeabfaaeff
def ie21 : List Bool := bs 42 0x2feffaaaeff
def ie22 : List Bool := bs 40 0xaaffaaaeff
def ie23 : List Bool := bs 32 0xaaaeaeff
def ie24 : List Bool := bs 52 0xaaaefebfefeff
def ie25 : List Bool := bs 52 0xaaffbfbfefeff
def ie26 : List Bool := bs 68 0xaaffbfbfeabfefeff
def ie27 : List Bool := bs 78 0x2abfefeffbfbfaaeaeff
def ie28 : List Bool := bs 90 0x2feffaaffaaaeaeffaaaeff
def ie29 : List Bool := bs 52 0xbfbfefeffaaff

/-! Programs -/

def pr0 : List LOp := [
  .run (List.flatten [gs 4, [.lev 6 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 9]
def pr1 : List LOp := [
  .run (List.flatten [gs 4, [.lev 7 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 9]
def pr2 : List LOp := [
  .run (gs 15) 12 (bs 122 0x2fffaaffaafebfaafebaebaebaebaeb) 10,
  .far 0 (bs 115 0x3efbefbefbefbefff83efff8fff80) [2] (bs 130 0x3faeffaaffaafeabaaaebaebaebaebaeb),
  .run (List.flatten [gs 12, [.lev 16 me1], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb)
    2]
def pr3 : List LOp := [
  .run (List.flatten [gs 4, [.ink 2 ie0], gs 3, [.ink 1 ie2], gs 5, [.ink 1 ie0], gs 7, [.ink 2 ie0], gs 5, [.ink 2 ie3, .lev 1 me0], gs 3, [.lev 3 me0, .go []
    0]]) 12 (bs 36 0xbffeabfeb) 3]
def pr4 : List LOp := [
  .run (List.flatten [gs 3, [.ink 1 ie4], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 2]
def pr5 : List LOp := [
  .run ([.go [] 0]) 12 (bs 62 0x2feabfeabfeabfeb) 12,
  .far 0 (bs 55 0x3e3ffe3ffe3ffe) [0] (bs 54 0x2abfeabfeabfeb),
  .run ([.go [] 0, .ink 1 ie5, .go [] 0, .go [] 0]) 12 (bs 36 0xbffeabfeb) 9]
def pr6 : List LOp := [
  .run (List.flatten [[.go [] 0, .ink 1 ie6], gs 4, [.ink 2 ie7, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 6]
def pr7 : List LOp := [
  .run (List.flatten [gs 8, [.ink 2 ie8], gs 16, [.lev 9 me0], gs 4, [.ink 1 ie9], gs 10, [.lev 6 me0], gs 5]) 12 (bs 56 0xbfafefeafebaeb) 7,
  .far 0 (bs 49 0xfbefbffff83e) [1] (bs 56 0xbfaaeaaaaebaeb),
  .run (List.flatten [gs 4, [.lev 6 me0], gs 4, [.ink 2 ie7, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 6]
def pr8 : List LOp := [
  .run (List.flatten [gs 20, [.lev 12 me2], gs 6]) 12 (bs 96 0xbffeabfebafebfbfbfeabfeb) 7,
  .far 0 (bs 89 0xf8fff80ffe0f83ef8fff80) [2] (bs 104 0xfebbfeabfffafeabbfbfeabfeb),
  .run (List.flatten [[.go [] 0, .ink 1 ie10], gs 4, [.ink 2 ie3], gs 4, [.lev 3 me0], gs 7, [.ink 1 ie10], gs 9]) 12 (bs 96 0xbffeabfebafefeafebaebaeb) 7,
  .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb),
  .run (List.flatten [gs 4, [.lev 8 me0], gs 5, [.ink 2 ie0, .go [] 0, .go [] 0, .ink 1 ie1, .go [] 0, .go [] 0, .ink 1 ie2], gs 3]) 12 (bs 62
    0x2fffaafffeabfaeb) 7,
  .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb),
  .run (List.flatten [gs 28, [.lev 17 me3]]) 12 (bs 56 0xbffeabfffafeab) 10]
def pr9 : List LOp := [
  .run (List.flatten [gs 4, [.lev 6 me4], gs 5, [.ink 1 ie10], gs 10, [.lev 6 me5], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go
    [] 0, .go [] 0]]) 16 (bs 36 0xbffeabfeb) 3]
def pr10 : List LOp := [
  .run (List.flatten [gs 12, [.lev 12 me6], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb)
    2]
def pr11 : List LOp := [
  .run (List.flatten [gs 7, [.ink 1 ie11], gs 9, [.ink 1 ie11], gs 8, [.ink 2 ie12], gs 3]) 12 (bs 80 0xbfaabfebbffffaaffaeb) 4,
  .far 0 (bs 73 0xfbe3ffe000fefe0f80) [4] (bs 104 0xbffeabfffaaeabfebabaaffaeb),
  .run (List.flatten [[.go [] 0, .ink 2 ie2], gs 6, [.ink 1 ie10, .lev 1 me0], gs 9]) 12 (bs 80 0xbffffafefeafebaebaeb) 12,
  .far 0 (bs 73 0xfbefbefbffff83e000) [4] (bs 104 0xbffeabfebbfaaeaaaaebaebaeb),
  .run (List.flatten [gs 4, [.lev 8 me0]]) 12 (bs 58 0x2fffaaffaefefeb) 12,
  .far 0 (bs 51 0x3e0ffef8fff80) [2] (bs 66 0x3faeffaaffaefeaeb),
  .run (List.flatten [gs 11, [.ink 2 ie13], gs 4, [.ink 1 ie2, .go [] 0]]) 12 (bs 70 0x2feaafffefeafebfeb) 4,
  .far 0 (bs 63 0x3e03effffefe0f80) [4] (bs 94 0x2feaaffaeaaaeaeaaafebfeb),
  .run (List.flatten [[.go [] 0, .go [] 0, .ink 1 ie1], gs 6, [.ink 2 ie0, .go [] 0, .go [] 0, .ink 1 ie1], gs 3]) 12 (bs 52 0xbffffbfabfaeb) 12,
  .far 0 (bs 45 0xfbeffffe000) [4] (bs 76 0xbffeabfebabaaaabaeb),
  .run (List.flatten [gs 4, [.lev 5 me0]]) 12 (bs 48 0xbffeabfebfeb) 12,
  .far 0 (bs 41 0xf80f8fff80) [2] (bs 56 0xfebbfebfaabfeb),
  .run (List.flatten [gs 4, [.ink 1 ie10], gs 6]) 12 (bs 96 0xbffeabfebafebfbfbfeabfeb) 7,
  .far 0 (bs 89 0xf8fff80ffe0f83ef8fff80) [2] (bs 104 0xfebbfeabfffafeabbfbfeabfeb),
  .run (List.flatten [[.go [] 0, .ink 1 ie10], gs 4, [.ink 2 ie3], gs 4, [.lev 3 me0], gs 7, [.ink 1 ie10], gs 9]) 12 (bs 96 0xbffeabfebafefeafebaebaeb) 7,
  .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb),
  .run (List.flatten [gs 4, [.lev 8 me0], gs 5, [.ink 2 ie0, .go [] 0, .go [] 0, .ink 1 ie1, .go [] 0, .go [] 0, .ink 1 ie2], gs 3]) 12 (bs 62
    0x2fffaafffeabfaeb) 7,
  .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb),
  .run (List.flatten [gs 28, [.lev 17 me3]]) 12 (bs 56 0xbffeabfffafeab) 10]
def pr12 : List LOp := [
  .run (List.flatten [gs 9, [.ink 2 ie14]]) 12 (bs 56 0xbffeabfffafeab) 7]
def pr13 : List LOp := [
  .run ([.go [] 0]) 12 (bs 78 0x2bfabbfffaaffaaffaeb) 12,
  .far 1 (bs 79 0x3ef8fff8fffbfbe3f83e) [1] (bs 86 0x2feabbfebabaaffaaffaeb),
  .run ([.go [] 0, .ink 2 ie15]) 12 (bs 46 0x2feabbfebfeb) 12,
  .far 0 (bs 39 0x3e03e3f83e) [1] (bs 46 0x2fefebaabfeb),
  .run (List.flatten [[.go [] 0, .ink 1 ie16], gs 3]) 12 (bs 36 0xbffeabfeb) 9]
def pr14 : List LOp := [
  .run (List.flatten [gs 20, [.lev 12 me7], gs 7, [.ink 1 ie12, .go [] 0]]) 12 (bs 50 0x2fffafefeafeb) 9,
  .far 0 (bs 43 0x3effffe0f80) [4] (bs 74 0x2feaaffaeaaaeaaaaeb),
  .run (List.flatten [gs 4, [.lev 4 me0], gs 4]) 12 (bs 68 0xbffeabfffaafebaeb) 12,
  .far 0 (bs 61 0xfbefbffe00fff80) [5] (bs 100 0xfebaaaabfebaaababaaaebaeb),
  .run (List.flatten [gs 28, [.lev 18 me3]]) 12 (bs 56 0xbffeabfffafeab) 10]
def pr15 : List LOp := [
  .run (gs 13) 12 (bs 130 0x2fefeaeffaaffbfabfaebaebaebaebaeb) 12,
  .far 0 (bs 123 0x3efbefbefbefbefbffff8fff8fe0ffe) [0] (bs 122 0x2feaeffaaffaaaabaebaebaebaebaeb),
  .run (List.flatten [gs 4, [.lev 13 me8, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 9]
def pr16 : List LOp := [
  .run (List.flatten [gs 16, [.lev 14 me9], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb)
    4]
def pr17 : List LOp := [
  .run (gs 5) 12 (bs 106 0x2feaaafffefeffbfbfefefebfeb) 11,
  .far 0 (bs 99 0x3e03e0ffe03ff80ffefe0f83e) [1] (bs 106 0x2febfaaeaefeffbfbfefefebfeb),
  .run ([.go [] 0, .ink 1 ie17]) 12 (bs 40 0xbfafeabfeb) 12,
  .far 0 (bs 33 0xf8fff83e) [1] (bs 40 0xbfaaeabfeb),
  .run (List.flatten [[.go [] 0, .ink 1 ie2], gs 4, [.ink 2 ie7, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 6]
def pr18 : List LOp := [
  .run (List.flatten [gs 12, [.lev 12 me10], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb)
    2]
def pr19 : List LOp := [
  .run ([.go [] 0]) 12 (bs 78 0x2bfabbfffaaffaaffaeb) 13,
  .far 1 (bs 79 0x3ef8fff8fffbfbe3f83e) [1] (bs 86 0x2feabbfebabaaffaaffaeb),
  .run ([.go [] 0, .ink 2 ie15]) 12 (bs 46 0x2feabbfebfeb) 12,
  .far 0 (bs 39 0x3e03e3f83e) [1] (bs 46 0x2fefebaabfeb),
  .run (List.flatten [[.go [] 0, .ink 1 ie16], gs 3]) 12 (bs 36 0xbffeabfeb) 9]
def pr20 : List LOp := [
  .run (List.flatten [gs 8, [.lev 6 me0], gs 26, [.lev 14 me11], gs 10, [.lev 6 me0], gs 9]) 12 (bs 98 0x2feaafffebffefeafebaebaeb) 7,
  .far 0 (bs 91 0x3efbefbeffffe003efe0f80) [4] (bs 122 0x2feaaffaeaaaefffbfeaaaaebaebaeb),
  .run (List.flatten [gs 12, [.lev 12 me12], gs 3]) 12 (bs 78 0x2fffaaffaeabfafffaeb) 12,
  .far 0 (bs 71 0x3ef800fbffef8fff80) [2] (bs 86 0x3faeffaaffaeabffeffaeb),
  .run (List.flatten [gs 3, [.ink 2 ie0], gs 5, [.ink 2 ie3], gs 4, [.lev 3 me0], gs 7, [.ink 1 ie10], gs 6, [.lev 4 me0], gs 5, [.ink 1 ie0], gs 3]) 12 (bs 58
    0x2fefffafefffaeb) 7,
  .far 0 (bs 51 0x3ef8fe0fffffe) [0] (bs 50 0x2aaafeaeffaeb),
  .run (List.flatten [[.go [] 0, .go [] 0, .ink 2 ie18], gs 9]) 12 (bs 64 0xbffefeafebaebaeb) 11,
  .far 0 (bs 57 0xfbefbefbffff80) [2] (bs 72 0xfebbfeaaaaebaebaeb),
  .run (List.flatten [gs 12, [.lev 12 me6], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb)
    2]
def pr21 : List LOp := [
  .run (List.flatten [gs 12, [.lev 13 me13], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb)
    2]
def pr22 : List LOp := [
  .run (List.flatten [[.go [] 0, .ink 1 ie0], gs 6]) 12 (bs 92 0xbffeabfebafeffabfaebaeb) 12,
  .far 0 (bs 85 0xfbefbefffff83ef8fff80) [2] (bs 100 0xfebbfeabfffaaeaaaabaebaeb),
  .run (List.flatten [gs 8, [.lev 9 me14], gs 3, [.ink 1 ie2], gs 6, [.ink 2 ie0], gs 3]) 12 (bs 84 0xbfbffeafffaaeffaffaeb) 7,
  .far 0 (bs 77 0xfbe03e3f83e03fffffe) [0] (bs 76 0xabfaaaeabfaeaaffaeb),
  .run (List.flatten [[.go [] 0, .ink 2 ie19], gs 5]) 12 (bs 46 0x2fefeafebaeb) 12,
  .far 0 (bs 39 0x3efbeffffe) [0] (bs 38 0x2aaaaebaeb),
  .run (List.flatten [gs 4, [.lev 6 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 9]
def pr23 : List LOp := [
  .run (List.flatten [[.go [] 0, .ink 2 ie18], gs 8, [.ink 1 ie20]]) 12 (bs 56 0xbffeabfffafeab) 7]
def pr24 : List LOp := [
  .run (List.flatten [[.go [] 0, .ink 1 ie3], gs 14]) 12 (bs 122 0x2fffafffaaffaafeabfaebaebaebaeb) 12,
  .far 0 (bs 115 0x3efbefbefbefbffefff8fff800f80) [4] (bs 146 0x2feaaffaeafeffaaffaaaeaabaebaebaebaeb),
  .run (gs 7) 12 (bs 174 0x2feaaffaefefeffaaffaafeabfaebaebaebaebaebaeb) 12,
  .far 0 (bs 167 0x3efbefbefbefbefbefbffefff8fff80ffefefe0f80) [4] (bs 198 0x2feaaffaeaaaeaeaefeffaaffaaaeaabaebaebaebaebaebaeb),
  .run (List.flatten [gs 4, [.lev 15 me15], gs 5, [.ink 1 ie10, .go [] 0, .go [] 0]]) 12 (bs 56 0xbffffaafeabfeb) 12,
  .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb),
  .run ([.go [] 0, .ink 1 ie2, .go [] 0, .go [] 0]) 12 (bs 70 0x2fffaaffaefeabfaeb) 12,
  .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb),
  .run (List.flatten [gs 28, [.lev 17 me16]]) 12 (bs 56 0xbffeabfffafeab) 10]
def pr25 : List LOp := [
  .run (gs 13) 12 (bs 130 0x2fefeaeffaaffbfabfaebaebaebaebaeb) 14,
  .far 0 (bs 123 0x3efbefbefbefbefbffff8fff8fe0ffe) [0] (bs 122 0x2feaeffaaffaaaabaebaebaebaebaeb),
  .run (List.flatten [gs 4, [.lev 13 me8, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 9]
def pr26 : List LOp := [
  .run (List.flatten [[.go [] 0, .ink 2 ie18], gs 10, [.ink 1 ie14], gs 9]) 12 (bs 96 0xbffeabfebafefeafebaebaeb) 6,
  .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb),
  .run (List.flatten [gs 4, [.lev 8 me0], gs 5, [.ink 2 ie0, .go [] 0, .go [] 0, .ink 1 ie1, .go [] 0, .go [] 0, .ink 1 ie2], gs 3]) 12 (bs 62
    0x2fffaafffeabfaeb) 7,
  .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb),
  .run (List.flatten [gs 28, [.lev 17 me3]]) 12 (bs 56 0xbffeabfffafeab) 10]
def pr27 : List LOp := [
  .run (List.flatten [gs 4, [.ink 2 ie2], gs 6, [.ink 1 ie10], gs 5, [.ink 1 ie21], gs 3, [.ink 1 ie22], gs 5, [.ink 1 ie0], gs 7, [.ink 2 ie0], gs 5, [.ink 2
    ie3, .lev 1 me0], gs 3, [.lev 3 me0, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 1]
def pr28 : List LOp := [
  .run (List.flatten [gs 12, [.lev 14 me17], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb)
    2]
def pr29 : List LOp := [
  .run (List.flatten [gs 16, [.lev 14 me18], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb)
    4]
def pr30 : List LOp := [
  .run ([.go [] 0, .ink 1 ie0, .go [] 0, .go [] 0]) 12 (bs 94 0x2ffffefefeffbfaaffaffaeb) 12,
  .far 0 (bs 87 0x3ef80f8fff83ffe0ffe000) [4] (bs 118 0x2fffaaffaeaefeaebfabafeaaffaeb),
  .run (List.flatten [gs 5, [.ink 2 ie10], gs 6, [.lev 4 me0, .go [] 0, .go [] 0]]) 12 (bs 86 0x2fffaaffaffaefefffbfeb) 12,
  .far 0 (bs 79 0x3e03fffefe000f8fff80) [2] (bs 94 0x3faefffeaaaaeaeaeabfbfeb),
  .run (List.flatten [[.go [] 0, .go [] 0, .ink 1 ie0], gs 6, [.ink 2 ie0], gs 8, [.ink 1 ie10], gs 8, [.ink 2 ie12, .go [] 0]]) 12 (bs 92
    0xbfaabfffaaabaebfbfbffeb) 7,
  .far 0 (bs 85 0xf8fefe0f80fbffefe0f80) [4] (bs 116 0xbfaabfebaaababaafffaaababbfeb),
  .run (List.flatten [[.go [] 0, .go [] 0, .ink 1 ie23], gs 4, [.ink 1 ie9], gs 16, [.lev 9 me12, .go [] 0]]) 12 (bs 50 0x2fffafefeafeb) 12,
  .far 0 (bs 43 0x3effffe0f80) [4] (bs 74 0x2feaaffaeaaaeaaaaeb),
  .run (List.flatten [gs 4, [.lev 4 me0], gs 4]) 12 (bs 68 0xbffeabfffaafebaeb) 12,
  .far 0 (bs 61 0xfbefbffe00fff80) [5] (bs 100 0xfebaaaabfebaaababaaaebaeb),
  .run (List.flatten [gs 28, [.lev 18 me3]]) 12 (bs 56 0xbffeabfffafeab) 10]
def pr31 : List LOp := [
  .run (List.flatten [gs 4, [.lev 11 me9], gs 13, [.lev 8 me5], gs 6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 12
    (bs 36 0xbffeabfeb) 1]
def pr32 : List LOp := [
  .run (gs 25) 12 (bs 214 0x2fffaaffaffaffbfbfeabfaffbfabfaebaebaebaebaebaebaebaeb) 12,
  .far 0 (bs 207 0x3efbefbefbefbefbefbefbefbffff80fbffe03ff80f80f8fff80) [2] (bs 222 0x3faeffafeafeaaffbfbfeabfaffaaaabaebaebaebaebaebaebaebaeb),
  .run (List.flatten [gs 16, [.lev 25 me19], gs 8, [.lev 5 me0, .go [] 0]]) 12 (bs 52 0xbfaabfffaafeb) 10,
  .far 0 (bs 45 0xfbffefe0f80) [4] (bs 76 0xbfaabfebaaababaaaeb),
  .run (gs 15) 12 (bs 136 0xbffebffeabfeaabbfaafebaebaebaebaeb) 12,
  .far 0 (bs 129 0xfbefbefbefbefbffefefff8fff800f80) [4] (bs 160 0xbfaabfebabfbfeabfeaababaaaebaebaebaebaeb),
  .run (gs 7) 12 (bs 188 0xbfaabfebbfbfbfeabfeaabbfaafebaebaebaebaebaebaeb) 12,
  .far 0 (bs 181 0xfbefbefbefbefbefbefbffefefff8fff80ffefefe0f80) [4] (bs 212 0xbfaabfebaaabababbfbfeabfeaababaaaebaebaebaebaebaebaeb),
  .run (List.flatten [gs 4, [.lev 16 me3], gs 5, [.ink 1 ie10, .go [] 0, .go [] 0]]) 12 (bs 56 0xbffffaafeabfeb) 12,
  .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb),
  .run ([.go [] 0, .ink 1 ie2, .go [] 0, .go [] 0]) 12 (bs 70 0x2fffaaffaefeabfaeb) 12,
  .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb),
  .run (List.flatten [gs 28, [.lev 17 me16]]) 12 (bs 56 0xbffeabfffafeab) 10]
def pr33 : List LOp := [
  .run (List.flatten [gs 4, [.lev 8 me20], gs 7]) 12 (bs 82 0x2ffffffafeabfefeffaeb) 12,
  .far 0 (bs 75 0x3ef80ffe3ffe0f80000) [4, 5] (bs 134 0x3faeaaaaeaeffaaffaeaaaeabfefeffaeb),
  .run (List.flatten [[.go [] 0, .ink 2 ie6], gs 33, [.lev 18 me3], gs 28, [.lev 15 me12], gs 4, [.ink 2 ie18], gs 34, [.lev 18 me21], gs 10, [.lev 6 me5], gs
    6, [.ink 2 ie0], gs 4, [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 24 (bs 36 0xbffeabfeb) 5]
def pr34 : List LOp := [
  .run (List.flatten [[.go [] 0, .ink 1 ie24], gs 5, [.ink 1 ie10], gs 3, [.ink 1 ie2], gs 9, [.ink 1 ie25], gs 6, [.lev 4 me22], gs 6, [.ink 2 ie0], gs 4,
    [.ink 1 ie1], gs 8, [.lev 5 me0, .lev 1 me0, .go [] 0, .go [] 0]]) 16 (bs 36 0xbffeabfeb) 2]
def pr35 : List LOp := [
  .far 0 (bs 123 0x3e03e0ffe3f8ffffef8fff8fff80f80) [4] (bs 154 0x2feaaffaeaaffaaffaaffaeaaaffbfefefebfeb),
  .run (List.flatten [gs 5, [.ink 1 ie17], gs 3, [.ink 1 ie2], gs 7]) 12 (bs 122 0x2fffafffaaffafffaaaefeabfaebaeb) 12,
  .far 0 (bs 115 0x3efbefbffefefff800f8fff800f80) [4] (bs 146 0x2feaaffaeafeffafeafeffaaaeaeaabaebaeb),
  .run (List.flatten [gs 8, [.lev 9 me7], gs 3]) 12 (bs 88 0xbfaabfffafeabfeaabbfeb) 12,
  .far 0 (bs 81 0xf8fefff8fff83efe0f80) [4] (bs 112 0xbfaabfebaaabbfaaeabfeaabbfeb),
  .run (List.flatten [[.go [] 0, .ink 1 ie22], gs 7]) 12 (bs 98 0x2fffaafffffafeabfefeffaeb) 12,
  .far 0 (bs 91 0x3ef80ffe3ffe0f8000fff80) [5] (bs 130 0x3faeabfaaffaeaabaeaaaeabfefeffaeb),
  .run (List.flatten [[.go [] 0, .ink 2 ie6], gs 15, [.lev 9 me0, .go [] 0, .ink 1 ie1, .go [] 0]]) 12 (bs 72 0xbfaabfebbfaafffaeb) 10,
  .far 0 (bs 65 0xfbe03ffefefe0f80) [4] (bs 96 0xbfaabfebaaabababafeffaeb),
  .run (gs 8) 12 (bs 128 0xbfaabfffbfbfaaffbfbfeabfefeffaeb) 12,
  .far 0 (bs 121 0xfbe03ff8fff80ffe3ffe0ffefe0f80) [4] (bs 152 0xbfaabfebaaababbfabaaffbfbfeabfefeffaeb),
  .run (List.flatten [[.go [] 0, .ink 2 ie26], gs 3]) 12 (bs 88 0xbfaabffffefefeababbfeb) 12,
  .far 0 (bs 81 0xf8fefe0f83ff80fe0f80) [4] (bs 112 0xbfaabfebaafebbfefefeababbfeb),
  .run ([.go [] 0]) 12 (bs 116 0xbffeabfebafeffbfefefeababbfeb) 12,
  .far 0 (bs 109 0xf8fefe0f83ff80fff83ef8fff80) [2] (bs 124 0xfebbfeabfffaaebfbfefefeababbfeb),
  .run (List.flatten [[.go [] 0, .go [] 0, .ink 1 ie27], gs 3, [.ink 1 ie2], gs 6, [.ink 2 ie0], gs 3]) 12 (bs 84 0xbfbffeafffaaeffaffaeb) 7,
  .far 0 (bs 77 0xfbe03e3f83e03fffffe) [0] (bs 76 0xabfaaaeabfaeaaffaeb),
  .run (List.flatten [[.go [] 0, .ink 2 ie19], gs 5]) 12 (bs 46 0x2fefeafebaeb) 12,
  .far 0 (bs 39 0x3efbeffffe) [0] (bs 38 0x2aaaaebaeb),
  .run (List.flatten [gs 4, [.lev 6 me0, .go [] 0, .go [] 0]]) 12 (bs 36 0xbffeabfeb) 9]
def pr36 : List LOp := [
  .run (List.flatten [gs 16, [.lev 16 me23, .go [] 0, .go [] 0]]) 12 (bs 56 0xbfffffeaabbfeb) 12,
  .far 0 (bs 49 0xf8fefff80000) [4, 2] (bs 84 0xfebbfeabfebbfeaabbfeb),
  .run (List.flatten [gs 8, [.ink 1 ie28], gs 8, [.ink 2 ie12], gs 3]) 12 (bs 80 0xbfaabfebbffffaaffaeb) 4,
  .far 0 (bs 73 0xfbe3ffe000fefe0f80) [4] (bs 104 0xbffeabfffaaeabfebabaaffaeb),
  .run (List.flatten [[.go [] 0, .ink 2 ie2], gs 6, [.ink 1 ie10, .lev 1 me0], gs 9]) 12 (bs 80 0xbffffafefeafebaebaeb) 12,
  .far 0 (bs 73 0xfbefbefbffff83e000) [4] (bs 104 0xbffeabfebbfaaeaaaaebaebaeb),
  .run (List.flatten [gs 4, [.lev 8 me0]]) 12 (bs 58 0x2fffaaffaefefeb) 12,
  .far 0 (bs 51 0x3e0ffef8fff80) [2] (bs 66 0x3faeffaaffaefeaeb),
  .run (List.flatten [gs 11, [.ink 2 ie13], gs 4, [.ink 1 ie2, .go [] 0]]) 12 (bs 70 0x2feaafffefeafebfeb) 4,
  .far 0 (bs 63 0x3e03effffefe0f80) [4] (bs 94 0x2feaaffaeaaaeaeaaafebfeb),
  .run (List.flatten [[.go [] 0, .go [] 0, .ink 1 ie1], gs 6, [.ink 2 ie0, .go [] 0, .go [] 0, .ink 1 ie1], gs 3]) 12 (bs 52 0xbffffbfabfaeb) 12,
  .far 0 (bs 45 0xfbeffffe000) [4] (bs 76 0xbffeabfebabaaaabaeb),
  .run (List.flatten [gs 4, [.lev 5 me0]]) 12 (bs 48 0xbffeabfebfeb) 12,
  .far 0 (bs 41 0xf80f8fff80) [2] (bs 56 0xfebbfebfaabfeb),
  .run (List.flatten [gs 4, [.ink 1 ie10], gs 6]) 12 (bs 96 0xbffeabfebafebfbfbfeabfeb) 7,
  .far 0 (bs 89 0xf8fff80ffe0f83ef8fff80) [2] (bs 104 0xfebbfeabfffafeabbfbfeabfeb),
  .run (List.flatten [[.go [] 0, .ink 1 ie10], gs 4, [.ink 2 ie3], gs 4, [.lev 3 me0], gs 7, [.ink 1 ie10], gs 9]) 12 (bs 96 0xbffeabfebafefeafebaebaeb) 7,
  .far 0 (bs 89 0xfbefbefbffff83ef8fff80) [2] (bs 104 0xfebbfeabfffaaeaaaaebaebaeb),
  .run (List.flatten [gs 4, [.lev 8 me0], gs 5, [.ink 2 ie0, .go [] 0, .go [] 0, .ink 1 ie1, .go [] 0, .go [] 0, .ink 1 ie2], gs 3]) 12 (bs 62
    0x2fffaafffeabfaeb) 7,
  .far 0 (bs 55 0x3efbffe00fff80) [5] (bs 94 0x3faeaaaaffaeaaaeaeaabaeb),
  .run (List.flatten [gs 28, [.lev 17 me3]]) 12 (bs 56 0xbffeabfffafeab) 10]
def pr37 : List LOp := [
  .run (List.flatten [gs 4, [.lev 16 me24], gs 6, [.ink 1 ie10, .lev 1 me0], gs 9, [.ink 1 ie29, .go [] 0, .go [] 0, .lev 2 me0, .lev 1 me0, .go [] 0, .go []
    0]]) 12 (bs 36 0xbffeabfeb) 3]

/-- The strings right of a new stock, each with its way to the rounds. -/
def rightEnds : List (List Bool × List LOp) := [
  (bs 38 0x2aaaaebaeb, pr0),
  (bs 44 0xaaaabaebaeb, pr1),
  (bs 46 0x2aafeabaaaeb, pr2),
  (bs 46 0x2feaeaafeaeb, pr3),
  (bs 46 0x3faeffbfbfeb, pr4),
  (bs 58 0x2feabaabfeabfeb, pr5),
  (bs 58 0x2feabaaffbfbfeb, pr6),
  (bs 60 0xaaaeffaeaeffaeb, pr7),
  (bs 66 0x3faeffaaffabaaaeb, pr8),
  (bs 66 0x3faeaeaabaaaebaeb, pr9),
  (bs 72 0xfebbfeaaaaebaebaeb, pr10),
  (bs 72 0xfebfefffaeaeffbfeb, pr11),
  (bs 74 0x3faeffaeaaffaaffaeb, pr12),
  (bs 74 0x2bfabbfeaaffaaffaeb, pr13),
  (bs 76 0xbfabbfebfeababaaaeb, pr14),
  (bs 78 0x2aafeabafeffaaaebaeb, pr15),
  (bs 78 0x2feaebfabaaaebaebaeb, pr16),
  (bs 78 0x2afefeaebbfefefebfeb, pr17),
  (bs 80 0xfebbfeaabaaaebaebaeb, pr18),
  (bs 82 0x2aebfabbfeaaffaaffaeb, pr19),
  (bs 86 0x3faeffaaffaeffaaaaaaeb, pr20),
  (bs 88 0xfebbfefeaeaabaebaebaeb, pr21),
  (bs 88 0xbfaabfebaaabaaabbfbfeb, pr22),
  (bs 92 0xfebbfeabfefeaefeaeffaeb, pr23),
  (bs 92 0xbfaabfebaaabaaaeaabbfeb, pr24),
  (bs 94 0x2aeaeaafeabafeffaaaebaeb, pr25),
  (bs 94 0x2feaeffaffaaeaefeaeffaeb, pr26),
  (bs 96 0xaabfaaabfebbffffaffaeaeb, pr27),
  (bs 100 0xfebbfeabfeaaaaebaebaebaeb, pr28),
  (bs 104 0xbfabafefeabbfeaaaaebaebaeb, pr29),
  (bs 106 0x2ffffeafeffaaaeaeffabbfbfeb, pr30),
  (bs 110 0x2aaaeabfefeaeaabaebaebaebaeb, pr31),
  (bs 114 0x2fffaaffaeaeaabaaaeffaaaebaeb, pr32),
  (bs 124 0xbfabaaabbfaaeabfeaabaaaebaebaeb, pr33),
  (bs 126 0x2bfafeaafeaaffaeaeaabbfaffbfbfeb, pr34),
  (bs 130 0x2fffaffaaffaaffaefeaebbfefefebfeb, pr35),
  (bs 138 0x2fffaeaaffafeaaffbfabaaaebaebaebaeb, pr36),
  (bs 180 0xbfaaeabfebabbfbfeabfeaaaaebaebaebaebaebaebaeb, pr37)]

/-- The kind of round (0 or 1), the words left of 100 when it starts, the new levels, the crossings. -/
def endOf (x : List Bool × List LOp) : Option (Nat × Nat × Nat × Nat) := match lprog x.2 x.1 100 with
  | some (S, w, v, c) => if S = BL 0 then some (0, w, v, c) else if S = botB then some (1, w, v, c) else none
  | none => none

theorem pr0_ok : endOf (bs 38 0x2aaaaebaeb, pr0) = some (0, 97, 1, 0) := by decide +kernel
theorem pr1_ok : endOf (bs 44 0xaaaabaebaeb, pr1) = some (0, 97, 1, 0) := by decide +kernel
theorem pr2_ok : endOf (bs 46 0x2aafeabaaaeb, pr2) = some (0, 87, 3, 1) := by decide +kernel
theorem pr3_ok : endOf (bs 46 0x2feaeaafeaeb, pr3) = some (0, 91, 2, 0) := by decide +kernel
theorem pr4_ok : endOf (bs 46 0x3faeffbfbfeb, pr4) = some (0, 90, 2, 0) := by decide +kernel
theorem pr5_ok : endOf (bs 58 0x2feabaabfeabfeb, pr5) = some (0, 98, 0, 1) := by decide +kernel
theorem pr6_ok : endOf (bs 58 0x2feabaaffbfbfeb, pr6) = some (0, 94, 0, 0) := by decide +kernel
theorem pr7_ok : endOf (bs 60 0xaaaeffaeaeffaeb, pr7) = some (0, 89, 3, 1) := by decide +kernel
theorem pr8_ok : endOf (bs 66 0x3faeffaaffabaaaeb, pr8) = some (1, 77, 4, 3) := by decide +kernel
theorem pr9_ok : endOf (bs 66 0x3faeaeaabaaaebaeb, pr9) = some (0, 87, 4, 0) := by decide +kernel
theorem pr10_ok : endOf (bs 72 0xfebbfeaaaaebaebaeb, pr10) = some (0, 90, 3, 0) := by decide +kernel
theorem pr11_ok : endOf (bs 72 0xfebfefffaeaeffbfeb, pr11) = some (1, 47, 6, 9) := by decide +kernel
theorem pr12_ok : endOf (bs 74 0x3faeffaeaaffaaffaeb, pr12) = some (1, 95, 0, 0) := by decide +kernel
theorem pr13_ok : endOf (bs 74 0x2bfabbfeaaffaaffaeb, pr13) = some (0, 96, 0, 2) := by decide +kernel
theorem pr14_ok : endOf (bs 76 0xbfabbfebfeababaaaeb, pr14) = some (1, 88, 3, 2) := by decide +kernel
theorem pr15_ok : endOf (bs 78 0x2aafeabafeffaaaebaeb, pr15) = some (0, 98, 1, 1) := by decide +kernel
theorem pr16_ok : endOf (bs 78 0x2feaebfabaaaebaebaeb, pr16) = some (0, 92, 3, 0) := by decide +kernel
theorem pr17_ok : endOf (bs 78 0x2afefeaebbfefefebfeb, pr17) = some (0, 93, 0, 2) := by decide +kernel
theorem pr18_ok : endOf (bs 80 0xfebbfeaabaaaebaebaeb, pr18) = some (0, 90, 3, 0) := by decide +kernel
theorem pr19_ok : endOf (bs 82 0x2aebfabbfeaaffaaffaeb, pr19) = some (0, 97, 0, 2) := by decide +kernel
theorem pr20_ok : endOf (bs 86 0x3faeffaaffaeffaaaaaaeb, pr20) = some (0, 75, 9, 4) := by decide +kernel
theorem pr21_ok : endOf (bs 88 0xfebbfefeaeaabaebaebaeb, pr21) = some (0, 90, 3, 0) := by decide +kernel
theorem pr22_ok : endOf (bs 88 0xbfaabfebaaabaaabbfbfeb, pr22) = some (0, 93, 2, 3) := by decide +kernel
theorem pr23_ok : endOf (bs 92 0xfebbfeabfefeaefeaeffaeb, pr23) = some (1, 95, 0, 0) := by decide +kernel
theorem pr24_ok : endOf (bs 92 0xbfaabfebaaabaaaeaabbfeb, pr24) = some (1, 85, 2, 4) := by decide +kernel
theorem pr25_ok : endOf (bs 94 0x2aeaeaafeabafeffaaaebaeb, pr25) = some (0, 100, 1, 1) := by decide +kernel
theorem pr26_ok : endOf (bs 94 0x2feaeffaffaaeaefeaeffaeb, pr26) = some (1, 82, 2, 2) := by decide +kernel
theorem pr27_ok : endOf (bs 96 0xaabfaaabfebbffffaffaeaeb, pr27) = some (0, 89, 2, 0) := by decide +kernel
theorem pr28_ok : endOf (bs 100 0xfebbfeabfeaaaaebaebaebaeb, pr28) = some (0, 90, 3, 0) := by decide +kernel
theorem pr29_ok : endOf (bs 104 0xbfabafefeabbfeaaaaebaebaeb, pr29) = some (0, 92, 3, 0) := by decide +kernel
theorem pr30_ok : endOf (bs 106 0x2ffffeafeffaaaeaeffabbfbfeb, pr30) = some (1, 79, 4, 5) := by decide +kernel
theorem pr31_ok : endOf (bs 110 0x2aaaeabfefeaeaabaebaebaebaeb, pr31) = some (0, 89, 4, 0) := by decide +kernel
theorem pr32_ok : endOf (bs 114 0x2fffaaffaeaeaabaaaeffaaaebaeb, pr32) = some (1, 79, 4, 6) := by decide +kernel
theorem pr33_ok : endOf (bs 124 0xbfabaaabbfaaeabfeaabaaaebaebaeb, pr33) = some (0, 74, 7, 2) := by decide +kernel
theorem pr34_ok : endOf (bs 126 0x2bfafeaafeaaffaeaeaabbfaffbfbfeb, pr34) = some (0, 86, 3, 0) := by decide +kernel
theorem pr35_ok : endOf (bs 130 0x2fffaffaaffaaffaefeaebbfefefebfeb, pr35) = some (0, 69, 3, 10) := by decide +kernel
theorem pr36_ok : endOf (bs 138 0x2fffaeaaffafeaaffbfabaaaebaebaebaeb, pr36) = some (1, 43, 7, 11) := by decide +kernel
theorem pr37_ok : endOf (bs 180 0xbfaaeabfebabbfbfeabfeaaaaebaebaebaebaebaebaeb, pr37) = some (0, 91, 4, 0) := by decide +kernel

/-- **Every right end leads to one of the two kinds of rounds.** -/
theorem right_ends_ok : rightEnds.map endOf = [
    some (0, 97, 1, 0), some (0, 97, 1, 0), some (0, 87, 3, 1), some (0, 91, 2, 0), some (0, 90, 2, 0), some (0, 98, 0, 1), some (0, 94, 0, 0), some (0, 89, 3,
    1), some (1, 77, 4, 3), some (0, 87, 4, 0), some (0, 90, 3, 0), some (1, 47, 6, 9), some (1, 95, 0, 0), some (0, 96, 0, 2), some (1, 88, 3, 2), some (0, 98,
    1, 1), some (0, 92, 3, 0), some (0, 93, 0, 2), some (0, 90, 3, 0), some (0, 97, 0, 2), some (0, 75, 9, 4), some (0, 90, 3, 0), some (0, 93, 2, 3), some (1,
    95, 0, 0), some (1, 85, 2, 4), some (0, 100, 1, 1), some (1, 82, 2, 2), some (0, 89, 2, 0), some (0, 90, 3, 0), some (0, 92, 3, 0), some (1, 79, 4, 5), some
    (0, 89, 4, 0), some (1, 79, 4, 6), some (0, 74, 7, 2), some (0, 86, 3, 0), some (0, 69, 3, 10), some (1, 43, 7, 11), some (0, 91, 4, 0)] := by
  simp only [rightEnds, List.map_cons, List.map_nil, pr0_ok, pr1_ok, pr2_ok, pr3_ok, pr4_ok, pr5_ok, pr6_ok, pr7_ok, pr8_ok, pr9_ok, pr10_ok, pr11_ok, pr12_ok, pr13_ok, pr14_ok, pr15_ok, pr16_ok, pr17_ok,
    pr18_ok, pr19_ok, pr20_ok, pr21_ok, pr22_ok, pr23_ok, pr24_ok, pr25_ok, pr26_ok, pr27_ok, pr28_ok, pr29_ok, pr30_ok, pr31_ok, pr32_ok, pr33_ok, pr34_ok,
    pr35_ok, pr36_ok, pr37_ok]

/-- **What becomes of the newest stock.**  For each string of the list, with 100 words or more: the program is right, at most 57 words are used before the rounds start, and then
`lifeA` or `lifeB` holds for as many rounds as there are words. -/
theorem right_end_rounds {x : List Bool × List LOp} (hx : x ∈ rightEnds) :
    ∃ w v c, 43 ≤ w ∧ v ≤ 9 ∧ c ≤ 11 ∧ (lprog x.2 x.1 100 = some (BL 0, w, v, c) ∨ lprog x.2 x.1 100 = some (botB, w, v, c)) := by
  have k : (rightEnds.map endOf).all (fun o => match o with | some (_, w, v, c) => decide (43 ≤ w ∧ v ≤ 9 ∧ c ≤ 11) | none => false) = true := by
    rw [right_ends_ok]; decide +kernel
  have j := List.all_eq_true.mp k _ (List.mem_map_of_mem hx)
  unfold endOf at j
  split at j
  · rename_i o q w v c h
    obtain ⟨j1, j2, j3⟩ := of_decide_eq_true j
    split at h
    · rename_i S w' v' c' e
      split at h
      · rename_i hS; subst hS
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl, rfl⟩ := h
        exact ⟨_, _, _, j1, j2, j3, .inl e⟩
      · split at h
        · rename_i hS; subst hS
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl, rfl⟩ := h
          exact ⟨_, _, _, j1, j2, j3, .inr e⟩
        · cases h
    · cases h
  · cases j

end H60438

#print axioms H60438.right_ends_ok
#print axioms H60438.right_end_rounds
#print axioms H60438.lifeA
#print axioms H60438.lifeB
#print axioms H60438.life_gap
#print axioms H60438.any_stock2
