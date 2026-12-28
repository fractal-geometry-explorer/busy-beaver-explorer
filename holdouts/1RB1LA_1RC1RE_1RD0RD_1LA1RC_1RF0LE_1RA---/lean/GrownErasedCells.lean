import GrownCounter
import GrownTwice

/-!
# A real gap where a packet erases a run: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/gap_tape.py`, `py/after/long_strings.lean`, `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every step.  The theorems are in GrownErased.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Strings and programs -/

def mz0 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def mz1 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def mz2 : Mark := ⟨bs 62 0x2abfeabfeabfeaaa, bs 66 0x2abfeabfeabfeaabf, bs 64 0xaaffaaffaaffbfaa, bs 68 0xaaffaaffaaffbfabf⟩

def mz3 : Mark := ⟨bs 214 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfeaaa, bs 218 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfeaabf, bs 216
    0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefeffbfaa, bs 220 0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefeffbfabf⟩

def mz4 : Mark := ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩

def mz5 : Mark := ⟨bs 48 0xbfabbfeaabaa, bs 52 0xbfabbfeaababf, bs 50 0x2feaeffaafeaa, bs 54 0x2feaeffaafeabf⟩

def mz6 : Mark := ⟨bs 66 0x2feffaaffbfababaa, bs 70 0x2feffaaffbfabababf, bs 68 0xbfbfeabfefeaefeaa, bs 72 0xbfbfeabfefeaefeabf⟩

def mz7 : Mark := ⟨bs 54 0x2abfeabfeaabaa, bs 58 0x2abfeabfeaababf, bs 56 0xaaffaaffaafeaa, bs 60 0xaaffaaffaafeabf⟩

def mz8 : Mark := ⟨bs 58 0x2feffbfabbfeaaa, bs 62 0x2feffbfabbfeaabf, bs 60 0xbfbfefeaeffbfaa, bs 64 0xbfbfefeaeffbfabf⟩

def mz9 : Mark := ⟨bs 60 0xbfbfefefeababaa, bs 64 0xbfbfefefeabababf, bs 62 0x2feffbfbfaaefeaa, bs 66 0x2feffbfbfaaefeabf⟩

def mz10 : Mark := ⟨bs 46 0x2abfeaababaa, bs 50 0x2abfeaabababf, bs 48 0xaaffaaaefeaa, bs 52 0xaaffaaaefeabf⟩

def mz11 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩

def mz12 : Mark := ⟨bs 100 0xbfbfefeffaafeabbfeaababaa, bs 104 0xbfbfefeffaafeabbfeaabababf, bs 102 0x2feffbfbfeabfaaeffaaaefeaa, bs 106 0x2feffbfbfeabfaaeffaaaefeabf⟩

def mz13 : Mark := ⟨bs 100 0xbfabbfeabfafeababbfeaabaa, bs 104 0xbfabbfeabfafeababbfeaababf, bs 102 0x2feaeffaafebfaaeaeffaafeaa, bs 106 0x2feaeffaafebfaaeaeffaafeabf⟩

def mz14 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def mz15 : Mark := ⟨bs 116 0xbfbfeabfefeaeaeaeffaaffbfabaa, bs 120 0xbfbfeabfefeaeaeaeffaaffbfababf, bs 118 0x2feffaaffbfabababbfeabfefefeaa, bs 122
    0x2feffaaffbfabababbfeabfefefeabf⟩

def mz16 : Mark := ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩

def mz17 : Mark := ⟨bs 56 0xaaffbfbfeaabaa, bs 60 0xaaffbfbfeaababf, bs 58 0x2abfefeffaafeaa, bs 62 0x2abfefeffaafeabf⟩

def mz18 : Mark := ⟨bs 74 0x2feffaaffbfbfeaabaa, bs 78 0x2feffaaffbfbfeaababf, bs 76 0xbfbfeabfefeffaafeaa, bs 80 0xbfbfeabfefeffaafeabf⟩

def mz19 : Mark := ⟨bs 40 0xbfabbfeaaa, bs 44 0xbfabbfeaabf, bs 42 0x2feaeffbfaa, bs 46 0x2feaeffbfabf⟩

def mz20 : Mark := ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩

def mz21 : Mark := ⟨bs 56 0xaafebfeabfeaaa, bs 60 0xaafebfeabfeaabf, bs 58 0x2abfaffaaffbfaa, bs 62 0x2abfaffaaffbfabf⟩

def mz22 : Mark := ⟨bs 58 0x2abfaffbfbfeaaa, bs 62 0x2abfaffbfbfeaabf, bs 60 0xaafebfefeffbfaa, bs 64 0xaafebfefeffbfabf⟩

def mz23 : Mark := ⟨bs 154 0x2abfeabfeaabbfaffaaffaaffaaffaaffbfabaa, bs 158 0x2abfeabfeaabbfaffaaffaaffaaffaaffbfababf, bs 156 0xaaffaaffaaaefebfeabfeabfeabfeabfefefeaa,
    bs 160 0xaaffaaffaaaefebfeabfeabfeabfeabfefefeabf⟩

def mz24 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩

def mz25 : Mark := ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩

def mz26 : Mark := ⟨bs 56 0xaafeabbfeaabaa, bs 60 0xaafeabbfeaababf, bs 58 0x2abfaaeffaafeaa, bs 62 0x2abfaaeffaafeabf⟩

def mz27 : Mark := ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩

def mz28 : Mark := ⟨bs 48 0xaafeabbfeaaa, bs 52 0xaafeabbfeaabf, bs 50 0x2abfaaeffbfaa, bs 54 0x2abfaaeffbfabf⟩

def mz29 : Mark := ⟨bs 68 0xaaffbfbfefefeabaa, bs 72 0xaaffbfbfefefeababf, bs 70 0x2abfefeffbfbfafeaa, bs 74 0x2abfefeffbfbfafeabf⟩

def mz30 : Mark := ⟨bs 40 0xbfbfeaabaa, bs 44 0xbfbfeaababf, bs 42 0x2feffaafeaa, bs 46 0x2feffaafeabf⟩

def mz31 : Mark := ⟨bs 106 0x2feffaaaeffaafebfeabfeaabaa, bs 110 0x2feffaaaeffaafebfeabfeaababf, bs 108 0xbfbfeaabbfeabfaffaaffaafeaa, bs 112
    0xbfbfeaabbfeabfaffaaffaafeabf⟩

def mz32 : Mark := ⟨bs 80 0xaaffaaffbfbfeabfeaaa, bs 84 0xaaffaaffbfbfeabfeaabf, bs 82 0x2abfeabfefeffaaffbfaa, bs 86 0x2abfeabfefeffaaffbfabf⟩

def mz33 : Mark := ⟨bs 90 0x2abfaffaaffaaaefebfeaaa, bs 94 0x2abfaffaaffaaaefebfeaabf, bs 92 0xaafebfeabfeaabbfaffbfaa, bs 96 0xaafebfeabfeaabbfaffbfabf⟩

def mz34 : Mark := ⟨bs 66 0x2abfefeaefeababaa, bs 70 0x2abfefeaefeabababf, bs 68 0xaaffbfabbfaaefeaa, bs 72 0xaaffbfabbfaaefeabf⟩

def mz35 : Mark := ⟨bs 96 0xaaffaaaeaeaeaeaefebfeaaa, bs 100 0xaaffaaaeaeaeaeaefebfeaabf, bs 98 0x2abfeaabababababbfaffbfaa, bs 102 0x2abfeaabababababbfaffbfabf⟩

def iz0 : List Bool := bs 66 0x2abfeabfeabfefeff

def iz1 : List Bool := bs 16 0xaaff

def iz2 : List Bool := bs 18 0x2feff

def iz3 : List Bool := bs 76 0xaaffaaffbfbfefeaeff

def iz4 : List Bool := bs 34 0x2feffaaff

def iz5 : List Bool := bs 34 0x2abfefeff

def iz6 : List Bool := bs 68 0xbfbfefeffaaaeaeff

def iz7 : List Bool := bs 90 0x2abfefeffaaaeaeffaaaeff

def iz8 : List Bool := bs 24 0xaaaeff

def iz9 : List Bool := bs 44 0xaafebfefeff

def iz10 : List Bool := bs 26 0x2abfaff

def iz11 : List Bool := bs 68 0xbfbfeaabbfaaeaeff

def iz12 : List Bool := bs 52 0xbfbfefeaeaeff

def iz13 : List Bool := bs 26 0x2feaeff

def iz14 : List Bool := bs 44 0xbfbfaffaaff

def iz15 : List Bool := bs 52 0xaaffbfbfaaeff

def iz16 : List Bool := bs 60 0xbfbfaffaaffaaff

def iz17 : List Bool := bs 78 0x2fefebfeabfefeffaaff

def iz18 : List Bool := bs 50 0x2feffaaffaaff

def iz19 : List Bool := bs 78 0x2abfeabfefeffbfbfaff

def iz20 : List Bool := bs 32 0xaaffaaff

def iz21 : List Bool := bs 122 0x2feaeffaafebfaaeaeffbfbfaaeaeff

def iz22 : List Bool := bs 60 0xaaffbfbfaaeaeff

def iz23 : List Bool := bs 32 0xaaaeaeff

def iz24 : List Bool := bs 28 0xbfbfaff

def iz25 : List Bool := bs 86 0x2feffaaffbfbfefeffaaff

def iz26 : List Bool := bs 36 0xbfbfefeff

def iz27 : List Bool := bs 120 0xaafebfefeffaaffbfabbfaffaaaeff

def iz28 : List Bool := bs 64 0xbfbfefefebfefeff

def iz29 : List Bool := bs 62 0x2feffaafebfaaeff

def iz30 : List Bool := bs 70 0x2abfefeaeffbfbfaff

def iz31 : List Bool := bs 80 0xaaffaaaeaeaeffaaaeff

def iz32 : List Bool := bs 52 0xbfabbfefeaeff

def iz33 : List Bool := bs 42 0x2feffaaaeff

def iz34 : List Bool := bs 124 0xaaffbfbfeaabbfeabfeabfefeffaaff

def iz35 : List Bool := bs 50 0x2abfefeffaaff

def iz36 : List Bool := bs 68 0xaafeabbfeabfaaeff

def iz37 : List Bool := bs 34 0x2abfaaeff

def iz38 : List Bool := bs 62 0x2abfaffbfbfaaeff

def iz39 : List Bool := bs 50 0x2feffaaaeaeff

def iz40 : List Bool := bs 52 0xbfbfeabfefeff

def iz41 : List Bool := bs 76 0xaafebfeabfefeffaaff

def iz42 : List Bool := bs 62 0x2feffbfbfaaeaeff

def iz43 : List Bool := bs 60 0xaafeabbfefeaeff

def iz44 : List Bool := bs 68 0xaaffbfbfefeffaaff

def iz45 : List Bool := bs 154 0x2feaeffbfbfaaefeababbfeabfaaeffaaaeaeff

def iz46 : List Bool := bs 42 0x2abfaaeaeff

def iz47 : List Bool := bs 44 0xbfbfefeaeff

def iz48 : List Bool := bs 42 0x2abfefeaeff

def iz49 : List Bool := bs 68 0xbfbfeabfeabfefeff

def iz50 : List Bool := bs 68 0xbfbfeabfefeffaaff

def em0 : Mark :=
  ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def es0 : List Bool :=
  bs 468 0xaaffbfbfefeaeffaebabaaaeaaafebffeabffeaaafebfabfafebfaaafeaabfbfabaafeabffebfafeaaafeafeabffebaaabaaabfeffbfafeabbfab

def ey0 : Key :=
  ⟨em0, false, es0, 120⟩

def ep0 : List Op :=
  (List.flatten [gs 9, [.ink 1 iz0], gs 3, [.ink 1 iz1], gs 7, [.ink 2 iz2], gs 11, [.ink 2 iz3], gs 24, [.lev 13 mz0], gs 4, [.lev 3 mz1, .go [] 0, .go [] 0, .lev 2
    mz1], gs 5, [.ink 1 iz4, .go [] 0, .go [] 0, .ink 1 iz1], gs 9, [.ink 2 iz5], gs 32, [.lev 17 mz2], gs 13, [.ink 2 iz6], gs 4, [.go [1] 0], gs 3, [.ink 1 iz7], gs 5,
    [.ink 2 iz8], gs 8, [.ink 2 iz9], gs 3, [.go [1] 0], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 3, [.go [0, 3] 3], gs 23, [.go [] 1], gs 3, [.go [] 1], gs 11, [.go [1]
    2], gs 3, [.go [] 1], gs 27, [.go [] 1], gs 8, [.lev 51 mz3, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def es1 : List Bool :=
  bs 90 0x3ffffaaffbfabfaebaebaeb

def es2 : List Bool :=
  bs 84 0x7df7df7df7dffffc7ffc0

def es3 : List Bool :=
  bs 100 0xfebbfeabfeaaaaebaebaebaeb

def eo0 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebbfeabfeaabfaebaebaebaeb) 12

def eo1 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebbfeabfefeaabaebaebaebaeb) 12

def eo2 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebbfeabfefeafebaebaebaebaeb) 12

def eo3 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebaaaababbfeabfeaaaaebaebaebaebaeb) 9

def eo4 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebaaaababbfeabfeaabfaebaebaebaebaeb) 12

def eo5 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebaaaababbfeabfefeaabaebaebaebaebaeb) 12

def eo6 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaaaababbfeabfefeafebaebaebaebaebaeb) 12

def eo7 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebafeaababbfeabfeaaaaebaebaebaebaebaeb) 12

def eo8 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebafeaababbfeabfeaabfaebaebaebaebaebaeb) 12

def eo9 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebafeaababbfeabfefeaabaebaebaebaebaebaeb) 12

def eo10 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebafeaababbfeabfefeafebaebaebaebaebaebaeb) 12

def eo11 : LOp :=
  .run [.go [] 0, .lev 14 mz4] 12 (bs 42 0x2feaafffeab) 10

def eo12 : LOp :=
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12

def eo13 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12

def eo14 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12

def eo15 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12

def eo16 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12

def eo17 : LOp :=
  .run [.go [] 0, .ink 2 iz2] 12 (bs 44 0xfebfeafebab) 11

def eo18 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12

def eo19 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12

def eo20 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12

def eo21 : LOp :=
  .run [.go [] 0, .ink 1 iz10] 12 (bs 36 0xbfaaaaaab) 11

def eo22 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12

def eo23 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12

def eo24 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12

def eo25 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12

def eo26 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12

def eo27 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12

def eo28 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12

def eo29 : LOp :=
  .run [.go [] 0, .lev 5 mz1, .lev 1 mz1] 12 (bs 12 0xfeb) 11

def eo30 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12

def el0 : List LOp :=
  [eo0, eo1, eo2, eo3, eo4, eo5, eo6, eo7, eo8, eo9, eo10, eo11, eo12, eo13, eo14, eo15, eo16, eo17, eo18, eo19, eo20, eo21, eo22, eo23, eo24, eo25, eo26, eo27, eo28,
    eo29, .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10, eo30]

def ea0 : SlowC :=
  ⟨es0, ep0, [1], es1, es2, 2, es3, el0⟩

def ep1 : List Op :=
  (List.flatten [gs 9, [.ink 1 iz0], gs 3, [.ink 1 iz1], gs 7, [.ink 2 iz2], gs 11, [.ink 2 iz3], gs 24])

def em1 : Mark :=
  ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩

def es4 : List Bool :=
  bs 362 0x2abfefeffbfabbfebaeaeaabaaabfafffaafffaaabfafeafebfafeabfaafeaeffaeaefeaffaaaeaeaeaabfaaaab

def ey1 : Key :=
  ⟨em1, false, es4, 144⟩

def es5 : List Bool :=
  bs 266 0x2abfeabfefeffbfabbfebaefeffaebaaffaeabfeabfeabfefeffaeabfebfafeffab

def es6 : List Bool :=
  bs 242 0x2abfeabfefeffbfabbfebaefeffaebaaffaeabfeabfeabfefeffaebffeaab

def ep2 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 mz1], gs 17, [.go [1, 1] 0, .lev 10 mz5], gs 3, [.go [1] 0], gs 4, [.go [1, 1, 1, 1] 0, .ink 2 iz5], gs 12, [.lev 7 mz1], gs 3,
    [.go [1] 0, .ink 1 iz1], gs 4, [.ink 1 iz10], gs 5, [.go [1] 0], gs 32, [.lev 20 mz6], gs 9, [.go [1] 0, .lev 6 mz1], gs 17, [.go [1] 2, .lev 10 mz7, .go [] 0]])

def eo31 : LOp :=
  .far 0 (bs 27 0x3e3f83e) [1] (bs 34 0x2feabbfeb)

def el1 : List LOp :=
  [eo31]

def ek0 : Kind :=
  .fast [] el1 (bs 34 0x2feabbfeb) 0 0 1

def ec0 : Cell :=
  ⟨[], 0, es5, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) es6 ep2 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) ek0⟩

def es7 : List Bool :=
  bs 270 0x2abfeabfefeffbfabbfebaefeffaebaaffaeabfeabfeabfefeffaebfafefefebabab

def es8 : List Bool :=
  bs 236 0xaaffaaffbfbfefeaeffaebbfbfebaeabfebaafffeaaafeaebfababfeaab

def ep3 : List Op :=
  (List.flatten [gs 37, [.go [1, 1] 0, .lev 20 mz8, .go [] 0, .go [] 0, .go [1, 1, 1, 1] 0, .ink 1 iz1], gs 10, [.ink 2 iz11], gs 9, [.ink 1 iz12], gs 5, [.go [1] 0], gs
    18, [.lev 13 mz0], gs 23, [.go [1, 3] 2, .lev 13 mz9], gs 6])

def es9 : List Bool :=
  bs 88 0xffffeabfebfafefeffaaff

def es10 : List Bool :=
  bs 82 0x1f1fff01ffc1f07c7ffc0

def es11 : List Bool :=
  bs 98 0x3faeffafeaafeabbfbfeabfeb

def eo32 : LOp :=
  .run [.go [] 0, .ink 1 iz4] 12 (bs 62 0x3faeffafeaafefeb) 12

def eo33 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeffafeafefeaeb) 12

def eo34 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeffafeafefffaeb) 12

def eo35 : LOp :=
  .run [.go [] 0, .ink 2 iz13] 12 (bs 60 0xfebaaaabfebaaab) 9

def eo36 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebaaaabfebaafeb) 12

def eo37 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebaafeabfebaaaeb) 12

def eo38 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaafeabfebabfaeb) 12

def eo39 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaafeabfffaaabaeb) 12

def eo40 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebaafeabfffaafebaeb) 12

def eo41 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfebabffeababaaaebaeb) 10

def eo42 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebabffeabababfaebaeb) 12

def eo43 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebabffeabbfaaabaebaeb) 12

def eo44 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfebabffeabbfaafebaebaeb) 12

def eo45 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfabfaaaaaabaaababaaaebaebaeb) 12

def eo46 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfabfaaaaaabaaabababfaebaebaeb) 12

def eo47 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfabfaaaaaabaaabbfaaabaebaebaeb) 12

def eo48 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xbfabfaaaaaabaaabbfaafebaebaebaeb) 12

def eo49 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xbfabfaaaaaabfeaababaaaebaebaebaeb) 12

def eo50 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xbfabfaaaaaabfeaabababfaebaebaebaeb) 12

def eo51 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfabfaaaaaabfeaabbfaaabaebaebaebaeb) 12

def eo52 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfabfaaaaaabfeaabbfaafebaebaebaebaeb) 12

def eo53 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbfabfaaaafeabfeaababaaaebaebaebaebaeb) 12

def eo54 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xbfabfaaaafeabfeaabababfaebaebaebaebaeb) 12

def eo55 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbfabfaaaafeabfeaabbfaaabaebaebaebaebaeb) 12

def eo56 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbfabfaaaafeabfeaabbfaafebaebaebaebaebaeb) 12

def eo57 : LOp :=
  .run [.go [] 0, .lev 12 mz10] 12 (bs 46 0x2feafeafeaab) 12

def eo58 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2feafeafeafeb) 12

def eo59 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2feafefeaaaaeb) 12

def eo60 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2feafefeaabfaeb) 12

def eo61 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2feafefefeaabaeb) 12

def eo62 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2feafefefeafebaeb) 12

def eo63 : LOp :=
  .run [.go [] 0, .lev 4 mz1] 12 (bs 32 0xbfbfbfab) 12

def eo64 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xbfbfbffeb) 12

def eo65 : LOp :=
  .far 0 (bs 29 0xf800ffe) [0, 0] (bs 16 0xbfeb)

def el2 : List LOp :=
  [eo32, eo33, eo34, eo35, eo36, eo37, eo38, eo39, eo40, eo41, eo42, eo43, eo44, eo45, eo46, eo47, eo48, eo49, eo50, eo51, eo52, eo53, eo54, eo55, eo56, eo57, eo58, eo59,
    eo60, eo61, eo62, eo63, eo64, eo65]

def el3 : List LOp :=
  [.far 0 (bs 9 0xf8) [1] (bs 16 0xbfeb)]

def ek1 : Kind :=
  .fast el2 el3 (bs 16 0xbfeb) 2 0 1

def ec1 : Cell :=
  ⟨[], 0, es7, (List.flatten [[.go [1, 1] 0, .go [] 0, .go [] 0, .go [1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) es8 ep3 [1] es9 es10 2 es11 ek1⟩

def es12 : List Bool :=
  bs 268 0xaaffaaffbfbfefeaeffaebbfbfebaeabfebaaffaaffaaffbfbfebafebfabafeffab

def es13 : List Bool :=
  bs 236 0xaaffaaffbfbfefeaeffaebbfbfebaeabfebaaffafeaafffbfebaafeffab

def ep4 : List Op :=
  (List.flatten [gs 5, [.ink 2 iz14], gs 6, [.go [1, 1] 0, .lev 5 mz11], gs 3, [.go [1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iz9], gs 17, [.go
    [1] 0], gs 20, [.lev 20 mz12, .go [] 0, .go [] 0, .ink 1 iz8], gs 5, [.go [1] 2, .lev 4 mz11, .go [] 0]])

def ek2 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [] 0

def ec2 : Cell :=
  ⟨[], 0, es12, [.go [] 0, .go [] 0, .go [1, 1, 1] 0], .turn (bs 32 0xaaffbfab) es13 ep4 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es14 : List Bool :=
  bs 268 0xaaffaaffbfbfefeaeffaebbfbfebaeabfebaaffaaffaaffbfbfebaafffeafebabab

def es15 : List Bool :=
  bs 248 0xaaffaaffbfbfefeaeffaebbfbfebaeabfebaaffaaffaaffbfbfebafebfbfab

def ep5 : List Op :=
  (List.flatten [gs 3, [.go [1] 0, .ink 1 iz13], gs 17, [.go [1, 1] 0, .lev 10 mz5], gs 3, [.go [1] 0], gs 4, [.go [1, 1, 1, 1] 0, .ink 2 iz5], gs 12, [.lev 7 mz1], gs 3,
    [.go [1] 0, .ink 1 iz1], gs 4, [.ink 1 iz10], gs 5, [.go [1] 0], gs 32, [.lev 20 mz6], gs 9, [.go [1] 0, .lev 6 mz1], gs 17, [.go [1] 2, .lev 10 mz7, .go [] 0]])

def ec3 : Cell :=
  ⟨[1], 0, es14, (gs 5), .turn (bs 40 0xaaffbfabab) es15 ep5 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) ek0⟩

def es16 : List Bool :=
  bs 212 0xaaffaaffbfbfefeaeffaebbfbfebaeabfebaaffaaffaaffbfbfeb

def ep6 : List Op :=
  (List.flatten [gs 4, [.lev 3 mz1, .go [] 0, .go [] 0, .lev 2 mz1], gs 5, [.ink 1 iz4, .go [] 0, .go [] 0, .ink 1 iz1], gs 9, [.ink 2 iz5], gs 32, [.lev 17 mz2], gs 13,
    [.ink 2 iz6], gs 4, [.go [1] 0], gs 3, [.ink 1 iz7], gs 5, [.ink 2 iz8], gs 8, [.ink 2 iz9], gs 3, [.go [1] 0], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 3, [.go [0,
    3] 3], gs 23, [.go [] 1], gs 3, [.go [] 1], gs 11, [.go [1] 2], gs 3, [.go [] 1], gs 27, [.go [] 1], gs 8, [.lev 51 mz3, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs
    7])

def ea1 : SlowC :=
  ⟨es4, ep6, [1], es1, es2, 2, es3, el0⟩

def em2 : Mark :=
  ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def es17 : List Bool :=
  bs 346 0x2abfefeffbfabbfebaeaeaabaaabfafffaafffaaabfafeafebfafeabfaafeaeffaeaefeaffaaaeaeaefeaab

def ey2 : Key :=
  ⟨em2, false, es17, 134⟩

def es18 : List Bool :=
  bs 76 0xfebfefffbfabfaebaeb

def es19 : List Bool :=
  bs 70 0x1f7df7df7ffff1fc1f

def es20 : List Bool :=
  bs 78 0x2feabbfeaaaaebaebaeb

def ek3 : Kind :=
  .third ⟨bs 42 0x2feabbfeaaa, bs 68 0xabbfaaeffbfabfaeb, bs 67 0x3efbeffffe3f83efe⟩ [] 4

def ec4 : Cell :=
  ⟨[], 0, (bs 56 0xbfbfebfafeffab), [.go [1, 2] 2, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) (bs 46 0x3faffabfeaab) (gs 9) [1] es18 es19 1 es20 ek3⟩

def es21 : List Bool :=
  bs 74 0x3faffabafefefebabab

def es22 : List Bool :=
  bs 66 0x3fabfafebfbfefeab

def ep7 : List Op :=
  (List.flatten [gs 4, [.go [] 1, .go [] 0, .go [] 1, .go [] 0, .go [1] 2, .ink 2 iz15, .go [] 0, .go [1] 2, .go [] 0, .go [] 1], gs 3, [.ink 1 iz16], gs 5, [.go [1] 2,
    .lev 4 mz1, .go [] 0]])

def ec5 : Cell :=
  ⟨[2], 2, es21, (List.flatten [[.go [1] 3], gs 8]), .turn (bs 58 0x2feffaaffbfabab) es22 ep7 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es23 : List Bool :=
  bs 72 0xfebfeaebfabafeffab

def es24 : List Bool :=
  bs 66 0x3faabfabfaebfebab

def ep8 : List Op :=
  (List.flatten [gs 3, [.go [] 1], gs 6, [.go [] 1, .ink 1 iz17], gs 4, [.go [1] 2, .ink 2 iz13, .go [] 0]])

def ec6 : Cell :=
  ⟨[2], 2, es23, [.go [] 0, .go [] 0, .go [1] 3], .turn (bs 32 0xaaffbfab) es24 ep8 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def eo66 : LOp :=
  .far 0 (bs 53 0xf8fe0ffe3f83e) [1] (bs 60 0xbfaaeffbfabbfeb)

def el4 : List LOp :=
  [eo66]

def ek4 : Kind :=
  .fast [] el4 (bs 60 0xbfaaeffbfabbfeb) 0 0 1

def ec7 : Cell :=
  ⟨[1], 0, (bs 58 0x2fefffeafebabab), (List.flatten [[.go [2] 2], gs 4]), .turn (bs 40 0xaaffbfabab) (bs 52 0xfebfeaebfbfab) (gs 3) [1] (bs 58 0x3faffbffefeaeff) (bs 52
    0x7c7f07ff1fc1f) 1 (bs 60 0xbfaaeffbfabbfeb) ek4⟩

def ep9 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .lev 2 mz1], gs 5, [.ink 1 iz4, .go [] 0, .go [] 0, .ink 1 iz1], gs 9, [.ink 2 iz5], gs 32, [.lev 17 mz2], gs 13, [.ink 2 iz6], gs
    4, [.go [1] 0], gs 3, [.ink 1 iz7], gs 5, [.ink 2 iz8], gs 8, [.ink 2 iz9], gs 3, [.go [1] 0], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 3, [.go [0, 3] 3], gs 23, [.go
    [] 1], gs 3, [.go [] 1], gs 11, [.go [1] 2], gs 3, [.go [] 1], gs 27, [.go [] 1], gs 8, [.lev 51 mz3, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def ea2 : SlowC :=
  ⟨es17, ep9, [1], es1, es2, 2, es3, el0⟩

def es25 : List Bool :=
  bs 328 0xaaffbfbfefeaeffaebabaaaeaaafebffeabffeaaafebfabfafebfaafeabfabbfebabbfabfeaababfeb

def ey3 : Key :=
  ⟨em2, false, es25, 121⟩

def ec8 : Cell :=
  ⟨[], 0, (bs 38 0x2bfafeffab), [.go [0] 2, .go [] 0, .go [1] 2], .turn (bs 32 0xaaffbfab) (bs 28 0xfffaaab) [.go [] 0] [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20
    0xaaaeb) ek2⟩

def es26 : List Bool :=
  bs 76 0xfffaafefeffaaffaaff

def es27 : List Bool :=
  bs 70 0x1f1fff1fff01ffdfff

def es28 : List Bool :=
  bs 70 0x2aabbfbfeabfeabfeb

def eo67 : LOp :=
  .run [.go [] 0, .ink 1 iz18] 12 (bs 10 0x3eb) 13

def eo68 : LOp :=
  .run [.go [] 0] 12 (bs 34 0x2feabfaeb) 12

def eo69 : LOp :=
  .far 0 (bs 27 0x3efbffe) [0] (bs 26 0x2aabaeb)

def el5 : List LOp :=
  [eo67, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, eo68, eo69]

def ek5 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ el5 1

def ec9 : Cell :=
  ⟨[2], 2, (bs 56 0xfebfefefebabab), [.go [1] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0], .turn (bs 40 0xaaffbfabab) (bs 54 0x3faafeabffebab) (List.flatten
    [[.go [] 0, .go [1] 2], gs 3]) [1] es26 es27 0 es28 ek5⟩

def es29 : List Bool :=
  bs 92 0xfffaafeabfefeffaaffbfab

def es30 : List Bool :=
  bs 87 0x7f07ff1fff01ffc7ffdfff

def es31 : List Bool :=
  bs 80 0xaaaeabfefeffaaffbfab

def es32 : List Bool :=
  bs 66 0x2abfefeffaaffbfab

def el6 : List LOp :=
  [.run [.go [] 0] 12 (bs 10 0x3eb) 13, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, eo68, eo69]

def ek6 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ el6 1

def ec10 : Cell :=
  ⟨[2], 2, (bs 54 0x3faffabafeffab), (List.flatten [[.go [] 0, .go [] 0, .go [1] 3], gs 3]), .cross es29 [1] es30 (.go 0) es31 [] 1000 0 es32 (bs 14 0x2aab) ek6⟩

def ec11 : Cell :=
  ⟨[1], 0, (bs 40 0xfeafebabab), (List.flatten [[.go [] 1], gs 3, [.go [1] 2]]), .turn (bs 40 0xaaffbfabab) (bs 34 0x3faffbfab) [.go [] 0] [1] (bs 32 0xfebfefff) (bs 26
    0x1f1fc1f) 1 (bs 34 0x2feabbfeb) ek0⟩

def ep10 : List Op :=
  (List.flatten [gs 5, [.ink 1 iz4, .go [] 0, .go [] 0, .ink 1 iz1], gs 9, [.ink 2 iz5], gs 32, [.lev 17 mz2], gs 13, [.ink 2 iz6], gs 4, [.go [1] 0], gs 3, [.ink 1 iz7],
    gs 5, [.ink 2 iz8], gs 8, [.ink 2 iz9], gs 3, [.go [1] 0], gs 7, [.go [1] 0], gs 3, [.go [1] 0], gs 3, [.go [0, 3] 3], gs 23, [.go [] 1], gs 3, [.go [] 1], gs 11,
    [.go [1] 2], gs 3, [.go [] 1], gs 27, [.go [] 1], gs 8, [.lev 51 mz3, .go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def ea3 : SlowC :=
  ⟨es25, ep10, [1], es1, es2, 2, es3, el0⟩

def ep11 : List Op :=
  (List.flatten [gs 5, [.ink 1 iz4, .go [] 0, .go [] 0, .ink 1 iz1], gs 9, [.ink 2 iz5], gs 32])

def em3 : Mark :=
  ⟨bs 62 0x2abfeabfeabfeaaa, bs 66 0x2abfeabfeabfeaabf, bs 64 0xaaffaaffaaffbfaa, bs 68 0xaaffaaffaaffbfabf⟩

def es33 : List Bool :=
  bs 248 0xaaffbfbfefeaeffaebababffebfaaeaabaaabaabfaaeabffeffffeffaefeab

def ey4 : Key :=
  ⟨em3, false, es33, 120⟩

def es34 : List Bool :=
  bs 146 0x2abfefeffaebaaffaefeffaaffaebfafeffab

def es35 : List Bool :=
  bs 106 0x2abfefeffaffaaeaeaeaaaefeab

def ep12 : List Op :=
  (List.flatten [gs 9, [.ink 2 iz5], gs 5, [.go [1] 0], gs 10, [.lev 9 mz1], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 1 iz19, .go [] 0]])

def es36 : List Bool :=
  bs 72 0xbfaabfebaaabaabfeb

def eo70 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfaabfebaaabfeabfeb) 12

def eo71 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfaabfebafeabfeabfeb) 12

def eo72 : LOp :=
  .run [.go [] 0, .ink 1 iz20] 12 (bs 46 0x2fffaafffeab) 12

def el7 : List LOp :=
  [eo70, eo71, eo72]

def eo73 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12

def eo74 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12

def eo75 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12

def eo76 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12

def eo77 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12

def eo78 : LOp :=
  .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90 0x2feaafffeabfaeaefeffaeb)

def eo79 : LOp :=
  .run [.go [] 0, .ink 2 iz2] 12 (bs 64 0xbfaabfffaafebfeb) 12

def eo80 : LOp :=
  .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb)

def eo81 : LOp :=
  .run [.go [] 0, .ink 1 iz10] 12 (bs 60 0xbfaabfebaaabfeb) 12

def eo82 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12

def eo83 : LOp :=
  .run [.go [] 0, .ink 1 iz1] 12 (bs 46 0x2fffaafffeab) 12

def el8 : List LOp :=
  [eo73, eo74, eo75, eo76, eo77, eo78, eo79, eo80, eo81, eo82, eo83]

def ek7 : Kind :=
  .fast el7 el8 (bs 46 0x2fffaafffeab) 0 6 2

def ec12 : Cell :=
  ⟨[], 0, es34, [.go [1] 0, .go [] 0, .go [1, 1, 1, 1] 0], .turn (bs 32 0xaaffbfab) es35 ep12 [1] (bs 46 0x3ffeaafffaff) (bs 40 0x7c7fff07c0) 4 es36 ek7⟩

def es37 : List Bool :=
  bs 134 0x2abfefeffaffaaeaeaeaaaeaefefebabab

def es38 : List Bool :=
  bs 108 0xaaffbfbfebfeababffffeaaaaab

def ep13 : List Op :=
  (List.flatten [gs 8, [.lev 5 mz1], gs 5, [.go [1] 0], gs 10, [.lev 9 mz1], gs 6, [.go [1] 2, .go [] 0, .go [] 0, .ink 1 iz19, .go [] 0]])

def ec13 : Cell :=
  ⟨[1, 1, 1, 1], 0, es37, (gs 8), .turn (bs 58 0x2feffaaffbfabab) es38 ep13 [1] (bs 46 0x3ffeaafffaff) (bs 40 0x7c7fff07c0) 4 es36 ek7⟩

def es39 : List Bool :=
  bs 132 0xaaffbfbfebfeabababaaabababafeffab

def es40 : List Bool :=
  bs 112 0xaaffbfbfebfeababababfaaaabab

def ep14 : List Op :=
  (List.flatten [gs 3, [.ink 1 iz1], gs 7, [.go [1] 0], gs 19, [.go [1] 2, .lev 15 mz13, .go [] 0]])

def ec14 : Cell :=
  ⟨[1, 1, 1, 1], 0, es39, (gs 3), .turn (bs 32 0xaaffbfab) es40 ep14 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es41 : List Bool :=
  bs 148 0xaaffbfbfebaeabfebbfbfeabfebfeafebabab

def es42 : List Bool :=
  bs 112 0xaaffbfbfebfeabababaaababbfab

def ec15 : Cell :=
  ⟨[1], 0, es41, (List.flatten [gs 4, [.go [1, 1, 1, 1] 0]]), .turn (bs 40 0xaaffbfabab) es42 (List.flatten [gs 4, [.go [1] 0], gs 4, [.go [1] 2, .ink 1 iz21, .go [] 0]])
    [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es43 : List Bool :=
  bs 108 0xaaffbfbfebaeabfebbfbfeabfeb

def ep15 : List Op :=
  (List.flatten [gs 13, [.ink 2 iz6], gs 4, [.go [1] 0], gs 3, [.ink 1 iz7], gs 5, [.ink 2 iz8], gs 8, [.ink 2 iz9], gs 3, [.go [1] 0], gs 7, [.go [1] 0], gs 3, [.go [1]
    0], gs 3, [.go [0, 3] 3], gs 23, [.go [] 1], gs 3, [.go [] 1], gs 11, [.go [1] 2], gs 3, [.go [] 1], gs 27, [.go [] 1], gs 8, [.lev 51 mz3, .go [] 0, .go [1] 2], gs
    3, [.go [1] 2], gs 7])

def ea4 : SlowC :=
  ⟨es33, ep15, [1], es1, es2, 2, es3, el0⟩

def ep16 : List Op :=
  (List.flatten [gs 13, [.ink 2 iz6], gs 4, [.go [1] 0], gs 3, [.ink 1 iz7], gs 5, [.ink 2 iz8], gs 8, [.ink 2 iz9], gs 3, [.go [1] 0], gs 7, [.go [1] 0], gs 3, [.go [1]
    0], gs 3, [.go [0, 3] 3], gs 23, [.go [] 1], gs 3, [.go [] 1], gs 11, [.go [1] 2], gs 3, [.go [] 1], gs 27, [.go [] 1], gs 8])

def em4 : Mark :=
  ⟨bs 214 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfeaaa, bs 218 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfeaabf, bs 216
    0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefeffbfaa, bs 220 0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefeffbfabf⟩

def ey5 : Key :=
  ⟨em4, false, (bs 28 0xfefeaab), 120⟩

def es44 : List Bool :=
  bs 354 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeaeffaaaeffaefeffbfbfeaababbfebaeabfeabfeabfebfafeffab

def es45 : List Bool :=
  bs 330 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeaeffaaaeffaefeffbfbfeaababbfebaeabfeabfebffeaab

def ep17 : List Op :=
  (List.flatten [gs 9, [.go [1, 1] 0, .lev 6 mz1], gs 3, [.go [1] 0], gs 4, [.go [1] 0, .ink 2 iz5], gs 15, [.go [1] 0, .lev 9 mz14], gs 7, [.ink 1 iz22], gs 6, [.ink 2
    iz13], gs 7, [.ink 2 iz23], gs 5, [.go [1] 0], gs 19, [.go [1] 0], gs 28, [.lev 28 mz15], gs 5, [.go [1] 0, .lev 4 mz1, .go [] 0, .go [1] 0, .go [] 0, .go [1] 0], gs
    20, [.lev 13 mz14], gs 3, [.ink 1 iz24], gs 9, [.go [1, 0] 2, .lev 6 mz1], gs 5, [.go [1] 2, .ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1], gs 3, [.go [] 1, .go [] 0,
    .go [] 0, .ink 2 iz13], gs 5, [.go [1] 2, .lev 4 mz1, .go [] 0]])

def ec16 : Cell :=
  ⟨[], 0, es44, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) es45 ep17 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es46 : List Bool :=
  bs 358 0x2abfaffbfbfebaeaabbfebaeabfefeffaaaeaeffaaaeffaefeffbfbfeaababbfebaeabfeabfebfafefefebabab

def es47 : List Bool :=
  bs 328 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebafeafeffbffeaab

def ep18 : List Op :=
  (List.flatten [gs 9, [.go [1] 0, .lev 6 mz1], gs 5, [.go [1] 0], gs 3, [.go [1] 0, .lev 6 mz16], gs 9, [.ink 2 iz4, .go [] 0, .go [] 0, .lev 2 mz1], gs 8, [.lev 5 mz1],
    gs 10, [.lev 6 mz1], gs 4, [.ink 2 iz13], gs 6, [.ink 1 iz20], gs 4, [.ink 2 iz13], gs 5, [.go [1] 0, .lev 4 mz1, .lev 1 mz17, .ink 2 iz8, .ink 2 iz9]])

def ec17 : Cell :=
  ⟨[], 0, es46, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1] 0], gs 5]), .calm (bs 58 0x2feffaaffbfabab) es47 ep18⟩

def es48 : List Bool :=
  bs 356 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebaaffaaffafebfabafeffab

def es49 : List Bool :=
  bs 332 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebaaffaffffefeffab

def ep19 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0], gs 14, [.ink 2 iz25, .go [] 0, .go [] 0, .ink 1 iz1], gs 7, [.go [1] 0], gs 36, [.lev 23 mz18], gs 6, [.lev 4 mz1], gs 4, [.ink 1
    iz2], gs 3, [.ink 1 iz1], gs 6, [.ink 1 iz5], gs 8, [.ink 1 iz18], gs 8, [.lev 5 mz1], gs 5, [.go [1, 1] 0, .go [] 0, .go [] 0, .ink 2 iz26, .go [] 0, .go [] 0, .ink
    1 iz1], gs 7, [.ink 1 iz4], gs 4, [.ink 2 iz13], gs 8, [.ink 2 iz5], gs 5, [.go [1, 0] 2, .ink 2 iz13], gs 5, [.go [1] 2, .ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1],
    gs 3, [.go [] 1, .go [] 0, .go [] 0, .ink 2 iz13], gs 5, [.go [1] 2, .lev 4 mz1, .go [] 0]])

def ec18 : Cell :=
  ⟨[], 0, es48, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) es49 ep19 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es50 : List Bool :=
  bs 356 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebaaffaaffaafffeafebabab

def es51 : List Bool :=
  bs 336 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaebaaffaaffafebfbfab

def ep20 : List Op :=
  (List.flatten [gs 3, [.go [1, 1] 0, .ink 1 iz13], gs 3, [.go [1] 0], gs 4, [.go [1] 0, .ink 2 iz5], gs 15, [.go [1] 0, .lev 9 mz14], gs 7, [.ink 1 iz22], gs 6, [.ink 2
    iz13], gs 7, [.ink 2 iz23], gs 5, [.go [1] 0], gs 19, [.go [1] 0], gs 28, [.lev 28 mz15], gs 5, [.go [1] 0, .lev 4 mz1, .go [] 0, .go [1] 0, .go [] 0, .go [1] 0], gs
    20, [.lev 13 mz14], gs 3, [.ink 1 iz24], gs 9, [.go [1, 0] 2, .lev 6 mz1], gs 5, [.go [1] 2, .ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1], gs 3, [.go [] 1, .go [] 0,
    .go [] 0, .ink 2 iz13], gs 5, [.go [1] 2, .lev 4 mz1, .go [] 0]])

def ec19 : Cell :=
  ⟨[1], 0, es50, (gs 5), .turn (bs 40 0xaaffbfabab) es51 ep20 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es52 : List Bool :=
  bs 268 0xaafebfefeffaebaaaeffaebaaffbfbfeaababbfeaabbfebbfbfefeffaaaeaeffaeb

def ep21 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 2], gs 3, [.go [1] 2], gs 7])

def ea5 : SlowC :=
  ⟨(bs 28 0xfefeaab), ep21, [1], es1, es2, 2, es3, el0⟩

def eo84 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xbfaabfffaaeaababbfeabfeaaaaebaebaebaebaebaebaeb) 10

def el9 : List LOp :=
  [eo0, eo1, eo2, eo3, eo4, eo5, eo6, eo7, eo8, eo9, eo10, eo84]

def em5 : Mark :=
  ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩

def ey6 : Key :=
  ⟨em5, true, (bs 42 0x2feaafffeab), 120⟩

def es53 : List Bool :=
  bs 238 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfebfafeffab

def es54 : List Bool :=
  bs 214 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbffebfabfeaab

def ep22 : List Op :=
  (List.flatten [gs 18, [.lev 10 mz19], gs 34, [.lev 18 mz20, .go [] 0, .go [] 0, .ink 1 iz8], gs 4, [.lev 3 mz1, .go [] 0, .go [1, 1] 0, .ink 1 iz27]])

def ec20 : Cell :=
  ⟨[], 0, es53, [.go [1] 0, .go [] 0, .go [] 0], .calm (bs 32 0xaaffbfab) es54 ep22⟩

def es55 : List Bool :=
  bs 242 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbffebfabafefefebabab

def es56 : List Bool :=
  bs 216 0xaafebfefeffaaffbfabbffffafeafebafeffbfabafffeabaafeaab

def ep23 : List Op :=
  (List.flatten [gs 6, [.lev 4 mz1], gs 5, [.go [1, 1] 0], gs 5, [.ink 2 iz28], gs 6, [.go [1, 0] 2, .ink 1 iz29], gs 4, [.ink 2 iz13], gs 28, [.lev 15 mz21], gs 10,
    [.lev 6 mz1], gs 3, [.go [2] 2], gs 11, [.go [] 1], gs 8, [.lev 13 mz22], gs 5, [.go [1] 2, .lev 4 mz1, .go [] 0]])

def ec21 : Cell :=
  ⟨[], 0, es55, (List.flatten [[.go [1] 0], gs 8]), .turn (bs 58 0x2feffaaffbfabab) es56 ep23 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es57 : List Bool :=
  bs 240 0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefffafeaebfabafeffab

def es58 : List Bool :=
  bs 216 0xaafebfefeffaaffbfabbffffafeafebafeffbfabaeaefeabfeffab

def ep24 : List Op :=
  (List.flatten [gs 10, [.go [1, 1] 0, .ink 2 iz30], gs 25, [.go [1, 0] 2], gs 19, [.go [] 1], gs 20, [.lev 34 mz23], gs 3, [.go [1] 2, .ink 2 iz13], gs 4])

def es59 : List Bool :=
  bs 76 0xfffabfbffffeaabbfeb

def es60 : List Bool :=
  bs 70 0x1f7c7f7ffc007f07ff

def es61 : List Bool :=
  bs 74 0x3faeffaeffaaaeffaeb

def eo85 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faeabfaaffaeaeffaaaeffaeb) 9

def eo86 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feaaffaeafffaaeaeaeffaaaeffaeb) 10

def eo87 : LOp :=
  .run [.go [] 0] 12 (bs 126 0x2feafeaaaaaaeaaaeaeaeffaaaeffaeb) 12

def eo88 : LOp :=
  .run [.go [] 0] 12 (bs 130 0x2feafeaaaaaaffaaaeaeaeffaaaeffaeb) 12

def eo89 : LOp :=
  .run [.go [] 0] 12 (bs 134 0x2feafeaaabfaaffaaaeaeaeffaaaeffaeb) 12

def eo90 : LOp :=
  .run [.go [] 0, .ink 2 iz31] 12 (bs 46 0x2feafeafeaab) 12

def el10 : List LOp :=
  [eo85, eo86, eo87, eo88, eo89, eo90, eo58, eo59, eo60, eo61, eo62, eo63, eo64, eo65]

def ek8 : Kind :=
  .fast el10 el3 (bs 16 0xbfeb) 1 0 1

def ec22 : Cell :=
  ⟨[], 0, es57, [.go [] 0, .go [] 0, .go [1] 0], .turn2 (bs 32 0xaaffbfab) es58 ⟨ep24, [1], es59, es60, 0, (bs 59 0x3ef8fefff8fef80), [2], es61⟩ ek8⟩

def es62 : List Bool :=
  bs 240 0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefefffeafebabab

def es63 : List Bool :=
  bs 220 0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefffafeaebfbfab

def ep25 : List Op :=
  (List.flatten [gs 6, [.ink 1 iz32], gs 34, [.lev 18 mz20, .go [] 0, .go [] 0, .ink 1 iz8], gs 4, [.lev 3 mz1, .go [] 0, .go [1, 1] 0, .ink 1 iz27]])

def ec23 : Cell :=
  ⟨[1], 0, es62, (gs 5), .calm (bs 40 0xaaffbfabab) es63 ep25⟩

def ej0 : List Bool :=
  bs 36 0xbfbfefeff

def es64 : List Bool :=
  bs 120 0xbfbfefeffaebbfbfeaabfebafeffab

def es65 : List Bool :=
  bs 110 0x3faffabafeaeaaffabaffffeabab

def ep26 : List Op :=
  (List.flatten [[.go [] 0, .go [] 0, .ink 1 iz1], gs 10, [.go [] 1], gs 3, [.go [] 1, .ink 1 iz34], gs 4, [.go [1] 2, .ink 2 iz13, .go [] 0]])

def ec24 : Cell :=
  ⟨[], 0, es64, [.go [] 0, .go [] 0, .go [1, 2] 2], .turn (bs 32 0xaaffbfab) es65 ep26 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es66 : List Bool :=
  bs 124 0xbfbfefeffaebbfbfeafebaaafebabab

def es67 : List Bool :=
  bs 110 0x3faffabafeaeaaffabbfaaaebfab

def ep27 : List Op :=
  (List.flatten [gs 5, [.ink 1 iz2], gs 10, [.lev 6 mz1], gs 6, [.ink 2 iz2], gs 6, [.ink 1 iz20, .go [] 0, .go [] 1], gs 27, [.go [] 1, .lev 16 mz24, .go [] 0, .go [] 1,
    .ink 1 iz1], gs 3, [.ink 1 iz1], gs 3, [.go [] 1, .ink 2 iz8], gs 4, [.go [1] 2, .ink 2 iz13, .go [] 0]])

def ec25 : Cell :=
  ⟨[], 0, es66, [.go [] 0, .go [1, 2] 2, .go [] 0, .go [] 0], .turn (bs 40 0xaaffbfabab) es67 ep27 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es68 : List Bool :=
  bs 122 0x2feffbfbfebaefeffaaaefffafeffab

def es69 : List Bool :=
  bs 112 0xfebfeaebfabaabfeaeaaafebfeab

def ep28 : List Op :=
  (List.flatten [gs 6, [.ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1], gs 10, [.lev 6 mz1, .go [] 0, .go [] 0, .ink 1 iz1, .go [] 0, .go [] 0]])

def es70 : List Bool :=
  bs 70 0x3ffefeaabfebbfaaff

def es71 : List Bool :=
  bs 64 0x7c7ffdfdfc1f07ff

def es72 : List Bool :=
  bs 64 0xbfbfaaeaeaeabfeb

def eo91 : LOp :=
  .run [.go [] 0, .ink 1 iz1] 12 (bs 46 0x2fefeababfeb) 12

def eo92 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2fefebfaabfeb) 12

def eo93 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2fefebffeabfeb) 12

def eo94 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faefefffbfeabfeb) 11

def eo95 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaeabfbfeabfeb) 9

def eo96 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfbfbfeabfeb) 12

def eo97 : LOp :=
  .run [.go [] 0, .ink 1 iz4] 12 (bs 62 0x3faeaaaaeafffeab) 12

def eo98 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x3faeaaaaeafffefeb) 12

def eo99 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeaaaaefeaafeaeb) 12

def eo100 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeaaaaefeaafffaeb) 12

def eo101 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaaaaefffafeffaeb) 12

def eo102 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeaaaaeffffefeffaeb) 12

def eo103 : LOp :=
  .run [.go [] 0, .ink 2 iz2] 12 (bs 56 0xfebfeaabfaebab) 12

def eo104 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebfeaabfaebfeb) 12

def eo105 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebfefeaabfebfeb) 12

def eo106 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebfefefebfaabfeb) 12

def eo107 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebfefefebffeabfeb) 12

def eo108 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfabfaabfefefffbfeabfeb) 10

def eo109 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfabfabfafeaeabfbfeabfeb) 12

def eo110 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfabfabfafeaebfbfbfeabfeb) 12

def eo111 : LOp :=
  .run [.go [] 0, .ink 1 iz4] 12 (bs 64 0xbfabfabfaffffeab) 12

def eo112 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xbfabfabfaffffefeb) 12

def eo113 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xbfabfabffeaaafeaeb) 12

def eo114 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xbfabfabffeaaafffaeb) 12

def eo115 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xbfabfabffebfafeffaeb) 12

def eo116 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfabfabffebffefeffaeb) 12

def eo117 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfbffeaababfbfefeffaeb) 12

def eo118 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfbffeaabbfbfbfefeffaeb) 12

def eo119 : LOp :=
  .run [.go [] 0, .ink 2 iz26] 12 (bs 80 0xfebaaaabababbfeaabab) 8

def eo120 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xfebaaaabababbfeaabfeb) 12

def eo121 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebaaaabababbfefeabfeb) 12

def eo122 : LOp :=
  .run [.go [] 0, .ink 1 iz1] 12 (bs 70 0x3faeaaaaeaffaebfab) 12

def eo123 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x3faeaaaaeaffaebffeb) 12

def eo124 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaaafeaafffffbfeb) 12

def eo125 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeaaafeafeaaabfbfeb) 12

def eo126 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeaaafeafeaabfbfbfeb) 12

def eo127 : LOp :=
  .run [.go [] 0, .ink 1 iz2] 12 (bs 66 0x3faeaaafeafefeaab) 12

def eo128 : LOp :=
  .run [.go [] 0] 12 (bs 70 0x3faeaaafeafefeafeb) 12

def eo129 : LOp :=
  .run [.go [] 0, .lev 2 mz1] 12 (bs 48 0xfebaabfaaaab) 12

def eo130 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfebaabfaaafeb) 12

def eo131 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebaabfbfaaaeb) 12

def eo132 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebaabfbfabfaeb) 12

def eo133 : LOp :=
  .run [.go [] 0, .lev 3 mz1] 12 (bs 32 0xfebfeaab) 12

def eo134 : LOp :=
  .run [.go [] 0] 12 (bs 36 0xfebfeafeb) 12

def eo135 : LOp :=
  .run [.go [] 0] 12 (bs 40 0xfffaaaaaeb) 12

def eo136 : LOp :=
  .run [.go [] 0] 12 (bs 44 0xfffaaabfaeb) 12

def eo137 : LOp :=
  .run [.go [] 0] 12 (bs 48 0xfffafeaabaeb) 12

def eo138 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfffafeafebaeb) 12

def eo139 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xffffeaaaaebaeb) 12

def eo140 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xffffeaabfaebaeb) 12

def eo141 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xffffefeaabaebaeb) 12

def eo142 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xffffefeafebaebaeb) 12

def eo143 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebaaafebbfeaaaaebaebaeb) 9

def eo144 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebaaafebbfeaabfaebaebaeb) 12

def eo145 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaafebbfefeaabaebaebaeb) 12

def eo146 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaafebbfefeafebaebaebaeb) 12

def eo147 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebbfafeffbfeaaaaebaebaebaeb) 12

def eo148 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebbfafeffbfeaabfaebaebaebaeb) 12

def eo149 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebbfafeffbfefeaabaebaebaebaeb) 12

def eo150 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebbfafeffbfefeafebaebaebaebaeb) 12

def eo151 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xfebaaaababbfaaebfbfeaaaaebaebaebaebaeb) 9

def eo152 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xfebaaaababbfaaebfbfeaabfaebaebaebaebaeb) 12

def eo153 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xfebaaaababbfaaebfbfefeaabaebaebaebaebaeb) 12

def eo154 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xfebaaaababbfaaebfbfefeafebaebaebaebaebaeb) 12

def eo155 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xfebaaaababbfaaffbfbfeaaaaebaebaebaebaebaeb) 12

def eo156 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaffbfbfeaabfaebaebaebaebaebaeb) 12

def eo157 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaaaababbfaaffbfbfefeaabaebaebaebaebaebaeb) 12

def eo158 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaaaababbfaaffbfbfefeafebaebaebaebaebaebaeb) 12

def eo159 : LOp :=
  .run [.go [] 0, .lev 14 mz25] 12 (bs 52 0xfebafeaababab) 12

def eo160 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebafeaababfeb) 12

def eo161 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebafeabfaabfeb) 12

def eo162 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebafeabffeabfeb) 12

def eo163 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfffaaebfbfeabfeb) 10

def eo164 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfffaaffbfbfeabfeb) 12

def eo165 : LOp :=
  .far 0 (bs 81 0xf8fff80ffe3ffefe0f80) [4] (bs 112 0xbfaabfebaaababaaffbfbfeabfeb)

def eo166 : LOp :=
  .run [.go [] 0, .ink 1 iz35] 12 (bs 60 0xbfaabfebaaabfeb) 12

def el11 : List LOp :=
  [eo91, eo92, eo93, eo94, eo95, eo96, eo97, eo98, eo99, eo100, eo101, eo102, eo103, eo104, eo105, eo106, eo107, eo108, eo109, eo110, eo111, eo112, eo113, eo114, eo115,
    eo116, eo117, eo118, eo119, eo120, eo121, eo122, eo123, eo124, eo125, eo126, eo127, eo128, eo129, eo130, eo131, eo132, eo133, eo134, eo135, eo136, eo137, eo138,
    eo139, eo140, eo141, eo142, eo143, eo144, eo145, eo146, eo147, eo148, eo149, eo150, eo151, eo152, eo153, eo154, eo155, eo156, eo157, eo158, eo159, eo160, eo161,
    eo162, eo163, eo164, eo165, eo166]

def el12 : List LOp :=
  [eo82, eo83, eo73, eo74, eo75, eo76, eo77, eo78, eo79, eo80, eo81]

def ek9 : Kind :=
  .fast el11 el12 (bs 60 0xbfaabfebaaabfeb) 3 6 2

def ec26 : Cell :=
  ⟨[], 0, es68, (List.flatten [[.go [1, 1, 2] 2], gs 3]), .turn (bs 32 0xaaffbfab) es69 ep28 [1] es70 es71 0 es72 ek9⟩

def es73 : List Bool :=
  bs 122 0x2feffbfbfebaefeffaaafffefebabab

def es74 : List Bool :=
  bs 96 0xbfbfefeffaebbfbfebffeaab

def ep29 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 2] 2, .lev 6 mz1], gs 9, [.ink 2 iz26], gs 3, [.ink 1 iz1, .go [] 0, .go [] 1], gs 3, [.ink 1 iz2], gs 5])

def es75 : List Bool :=
  bs 86 0x3faabffffaafebfeabfaeb

def es76 : List Bool :=
  bs 80 0x7df7dfff01f7ffc1fc1f

def es77 : List Bool :=
  bs 88 0xbfbfaeaeabfaffaaaebaeb

def eo167 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfbfaeaeabfaffabfaebaeb) 12

def eo168 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfbfaeaeabffeaaaabaebaeb) 12

def eo169 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfbfaeaeabffeaaafebaebaeb) 12

def eo170 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfbfaeaeabffebfaaaebaebaeb) 12

def eo171 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfbfaeaeabffebfabfaebaebaeb) 12

def eo172 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfbfaeaeabffffaaaabaebaebaeb) 12

def eo173 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xbfbfaeaeabffffaaafebaebaebaeb) 12

def eo174 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xbfbfaeaeabffffbfaaaebaebaebaeb) 12

def eo175 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xbfbfaeaeabffffbfabfaebaebaebaeb) 12

def eo176 : LOp :=
  .run [.go [] 0, .lev 9 mz1] 12 (bs 68 0xfebbfbfafffefebab) 11

def eo177 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebbfbfafffefebfeb) 12

def eo178 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebbfbffeaafefebfeb) 12

def eo179 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebbfbffeafefefebfeb) 12

def eo180 : LOp :=
  .run [.go [] 0, .ink 1 iz24] 12 (bs 74 0x3faeaaaaeaeaeaaaaab) 9

def eo181 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x3faeaaaaeaeaeaaaafeb) 12

def eo182 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x3faeaaaaeaeaeabfaaaeb) 12

def eo183 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x3faeaaaaeaeaeabfabfaeb) 12

def eo184 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x3faeaaaaeaeaebfaaaabaeb) 12

def eo185 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaebfaaafebaeb) 12

def eo186 : LOp :=
  .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfbfaaaebaeb) 12

def eo187 : LOp :=
  .run [.go [] 0] 12 (bs 102 0x3faeaaaaeaeaebfbfabfaebaeb) 12

def eo188 : LOp :=
  .run [.go [] 0, .lev 5 mz1] 12 (bs 62 0x3faeaaaaeafffeab) 12

def el13 : List LOp :=
  [eo167, eo168, eo169, eo170, eo171, eo172, eo173, eo174, eo175, eo176, eo177, eo178, eo179, eo180, eo181, eo182, eo183, eo184, eo185, eo186, eo187, eo188, eo98, eo99,
    eo100, eo101, eo102, eo103, eo104, eo105, eo106, eo107, eo108, eo109, eo110, eo111, eo112, eo113, eo114, eo115, eo116, eo117, eo118, eo119, eo120, eo121, eo122,
    eo123, eo124, eo125, eo126, eo127, eo128, eo129, eo130, eo131, eo132, eo133, eo134, eo135, eo136, eo137, eo138, eo139, eo140, eo141, eo142, eo143, eo144, eo145,
    eo146, eo147, eo148, eo149, eo150, eo151, eo152, eo153, eo154, eo155, eo156, eo157, eo158, eo159, eo160, eo161, eo162, eo163, eo164, eo165, eo166]

def ek10 : Kind :=
  .fast el13 el12 (bs 60 0xbfaabfebaaabfeb) 5 6 2

def ec27 : Cell :=
  ⟨[1], 0, es73, (gs 6), .turn (bs 50 0x2abfaffbfabab) es74 ep29 [1] es75 es76 1 es77 ek10⟩

def em6 : Mark :=
  ⟨bs 48 0xbfbfeaababaa, bs 52 0xbfbfeaabababf, bs 50 0x2feffaaaefeaa, bs 54 0x2feffaaaefeabf⟩

def ej1 : List Bool :=
  bs 18 0x2feff

def ej2 : List Bool :=
  bs 34 0x2feffaaff

def es78 : List Bool :=
  bs 114 0x2feffaaffaebbfbfebaebfafeffab

def es79 : List Bool :=
  bs 82 0x2feffafeaaffababfaaab

def ep30 : List Op :=
  (List.flatten [gs 17, [.go [1, 2] 2, .lev 10 mz26, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 2 iz26, .go [] 0, .go [] 0, .ink 1 iz1], gs 3, [.go [1] 3], gs 15])

def es80 : List Bool :=
  bs 126 0x3ffeabfaaffbfbfaafebaebaebaebaeb

def es81 : List Bool :=
  bs 120 0x7df7df7df7df7df7ffc1ffc7ffdfff

def es82 : List Bool :=
  bs 120 0xaaaeabfefeaeaabaebaebaebaebaeb

def eo189 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xaaaeabfefeaeafebaebaebaebaebaeb) 12

def eo190 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xaaaeabfefefeaaaebaebaebaebaebaeb) 12

def eo191 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xaaaeabfefefeabfaebaebaebaebaebaeb) 12

def eo192 : LOp :=
  .run [.go [] 0, .lev 13 mz27] 12 (bs 10 0x3eb) 13

def el14 : List LOp :=
  [eo189, eo190, eo191, eo192, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, eo68, eo69]

def ek11 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ el14 1

def ec28 : Cell :=
  ⟨[], 0, es78, [.go [1] 0, .go [] 0, .go [1, 1] 0], .turn (bs 32 0xaaffbfab) es79 ep30 [1] es80 es81 0 es82 ek11⟩

def es83 : List Bool :=
  bs 110 0x2feffafeaaffabaabfefefebabab

def es84 : List Bool :=
  bs 94 0x2feffafeafeabfaaabffebab

def ep31 : List Op :=
  (List.flatten [gs 4, [.ink 1 iz20], gs 5, [.go [2] 2, .ink 2 iz13, .go [] 0, .go [] 0, .ink 1 iz24], gs 9])

def ec29 : Cell :=
  ⟨[1, 1], 0, es83, (gs 6), .turn (bs 40 0xaaffbfabab) es84 ep31 [1] es18 es19 1 es20 ek3⟩

def es85 : List Bool :=
  bs 108 0xbfbfebfaabfeaeaaffabafeffab

def es86 : List Bool :=
  bs 84 0xbfbfeabfefeffaaffbfab

def ep32 : List Op :=
  (List.flatten [gs 5, [.go [1, 2] 2, .lev 4 mz11, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 2 iz26, .go [] 0, .go [] 0, .ink 1 iz1], gs 3, [.go [1] 3], gs 15])

def ec30 : Cell :=
  ⟨[1, 1], 0, es85, (gs 9), .turn es86 (bs 60 0xbfbfffaaabfaaab) ep32 [1] es80 es81 0 es82 ek11⟩

def es87 : List Bool :=
  bs 116 0xbfbfeabfebaefeffaebfeafebabab

def es88 : List Bool :=
  bs 88 0xbfbfebfaabfeaeaaffbfab

def ep33 : List Op :=
  (List.flatten [gs 5, [.go [1, 2] 2, .ink 1 iz36, .go [] 0, .go [1] 3], gs 6, [.go [] 1, .ink 2 iz26, .go [] 0, .go [] 0, .ink 1 iz1], gs 3, [.go [1] 3], gs 15])

def ec31 : Cell :=
  ⟨[1], 0, es87, (List.flatten [gs 4, [.go [1, 1] 0]]), .turn (bs 40 0xaaffbfabab) es88 ep33 [1] es80 es81 0 es82 ek11⟩

def ej3 : List Bool :=
  bs 16 0xaaff

def ep34 : List Op :=
  (List.flatten [gs 3, [.go [2] 2, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 2 iz9], gs 5, [.go [1] 2, .lev 4 mz1, .go [] 0]])

def ec32 : Cell :=
  ⟨[], 0, (bs 60 0xaaffaebfafeffab), [.go [1] 0, .go [] 0, .go [1, 0] 2], .turn (bs 32 0xaaffbfab) (bs 34 0x3faaefeab) ep34 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20
    0xaaaeb) ek2⟩

def es89 : List Bool :=
  bs 62 0x3faaeaefefebabab

def ek12 : Kind :=
  .fast [] el3 (bs 16 0xbfeb) 0 0 1

def ec33 : Cell :=
  ⟨[1, 0], 2, es89, (List.flatten [[.go [1, 3] 2], gs 7]), .turn2 (bs 58 0x2feffaaffbfabab) (bs 52 0xfffabfbfaaaab) ⟨(List.flatten [gs 4, [.lev 3 mz1, .go [] 0]]), [1],
    (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs 16 0xbfeb)⟩ ek12⟩

def eo193 : LOp :=
  .run [.go [] 0, .ink 1 iz1] 12 (bs 10 0x3eb) 13

def el15 : List LOp :=
  [eo193, .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10, eo68, eo69]

def ek13 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ el15 1

def ec34 : Cell :=
  ⟨[1, 0], 2, (bs 60 0xfeabababafeffab), (gs 3), .turn (bs 32 0xaaffbfab) (bs 40 0xfffaaaabab) [.go [] 0, .go [] 0] [1] (bs 42 0x3ffeabfaaff) (bs 36 0x7c7ffdfff) 0 (bs 36
    0xaaaeabfeb) ek13⟩

def es90 : List Bool :=
  bs 62 0x2abfebfeafebabab

def eo194 : LOp :=
  .far 0 (bs 45 0xf8fefe0f83e) [1] (bs 52 0xbfafeababbfeb)

def el16 : List LOp :=
  [eo194]

def ek14 : Kind :=
  .fast [] el16 (bs 52 0xbfafeababbfeb) 0 0 1

def ec35 : Cell :=
  ⟨[1], 0, es90, (List.flatten [gs 4, [.go [1, 0] 2]]), .turn (bs 40 0xaaffbfabab) (bs 40 0xfeababbfab) [.go [] 0, .go [1] 2] [1] (bs 50 0x3ffeaaaffaeff) (bs 44
    0x7c7f7f07c1f) 1 (bs 52 0xbfafeababbfeb) ek14⟩

def ej4 : List Bool :=
  bs 24 0xaaaeff

def es91 : List Bool :=
  bs 74 0x2aabbfebaebfafeffab

def ep35 : List Op :=
  (List.flatten [gs 9, [.go [] 2, .lev 6 mz11, .go [] 0, .go [] 0, .go [1] 2, .ink 1 iz10, .go [] 0]])

def ec36 : Cell :=
  ⟨[], 0, es91, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) (bs 46 0x2afebabfaaab) ep35 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es92 : List Bool :=
  bs 74 0x2afebaabfefefebabab

def es93 : List Bool :=
  bs 64 0xfeafeaaaabffebab

def ep36 : List Op :=
  (List.flatten [gs 3, [.go [] 1, .ink 1 iz20], gs 13, [.go [1] 2, .lev 8 mz14, .go [] 0]])

def ec37 : Cell :=
  ⟨[1], 0, es92, (List.flatten [gs 3, [.go [] 1, .go [] 0, .go [] 0]]), .turn (bs 40 0xaaffbfabab) es93 ep36 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34
    0x2feabbfeb) ek0⟩

def es94 : List Bool :=
  bs 72 0xabfaeaaffabafeffab

def ep37 : List Op :=
  (List.flatten [gs 8, [.go [] 1, .ink 2 iz26], gs 3, [.go [1] 2, .ink 2 iz8]])

def ec38 : Cell :=
  ⟨[1], 0, es94, (List.flatten [[.go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 1], gs 3]), .turn es32 (bs 50 0x3faaaaffffeab) ep37 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff)
    0 (bs 20 0xaaaeb) ek2⟩

def es95 : List Bool :=
  bs 76 0xaaaeffaebfeafebabab

def ec39 : Cell :=
  ⟨[1], 0, es95, (List.flatten [gs 4, [.go [1] 0]]), .turn (bs 40 0xaaffbfabab) (bs 52 0xabfaeaaffbfab) (List.flatten [gs 3, [.go [] 2, .ink 1 iz37, .go [] 0, .go [] 0,
    .go [1] 2, .ink 1 iz10, .go [] 0]]) [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def ej5 : List Bool :=
  bs 68 0xaafebfefeffaaaeff

def es96 : List Bool :=
  bs 136 0xaafebfefeffaaaeffaebbfbfebfafeffab

def es97 : List Bool :=
  bs 108 0xaafebfefeffabfaeaaffabfeaab

def ep38 : List Op :=
  (List.flatten [gs 18, [.lev 10 mz28], gs 3, [.go [1, 0] 2, .ink 1 iz10], gs 5, [.go [1] 2, .ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1], gs 3, [.go [] 1, .go [] 0, .go
    [] 0, .ink 2 iz13], gs 5, [.go [1] 2, .lev 4 mz1, .go [] 0]])

def ec40 : Cell :=
  ⟨[], 0, es96, [.go [1, 1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) es97 ep38 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def es98 : List Bool :=
  bs 136 0xaafebfefeffabfaeaaffabafefefebabab

def es99 : List Bool :=
  bs 114 0x2abffebfbfaabfaaeafebfbfefeab

def ep39 : List Op :=
  (List.flatten [gs 11, [.ink 2 iz38], gs 10, [.lev 6 mz1], gs 10, [.lev 6 mz1], gs 3, [.go [0, 3] 2]])

def es100 : List Bool :=
  bs 84 0xfffabfbfebffebfebbfeb

def es101 : List Bool :=
  bs 78 0x1f7c7f0007c07fff07ff

def es102 : List Bool :=
  bs 78 0x2fefeaafeaaaeaeffaeb

def eo195 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2fefeaafffaaaeaeffaeb) 12

def eo196 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2fefffafeffaaaeaeffaeb) 12

def eo197 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feffffefeffaaaeaeffaeb) 12

def eo198 : LOp :=
  .run [.go [] 0, .ink 2 iz39] 12 (bs 64 0xfebaaabfaabfebab) 8

def eo199 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebaaabfaabfebfeb) 12

def eo200 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebaaabffebfaabfeb) 12

def eo201 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebaaabffebffeabfeb) 12

def eo202 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfffafeababfbfeabfeb) 10

def eo203 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfffafeabbfbfbfeabfeb) 12

def eo204 : LOp :=
  .far 0 (bs 93 0xf8fff80ffefe0f83efe0f80) [4] (bs 124 0xbfaabfebaaabbfafeababbfbfeabfeb)

def eo205 : LOp :=
  .run [.go [] 0, .ink 1 iz4] 12 (bs 88 0xbfaabfebaaabbfafeabfeb) 12

def eo206 : LOp :=
  .run [.go [] 0, .ink 1 iz1] 12 (bs 70 0x2feaaffaffaaaefeab) 12

def eo207 : LOp :=
  .run [.go [] 0] 12 (bs 74 0x2feaaffaffaaaefefeb) 12

def eo208 : LOp :=
  .run [.go [] 0] 12 (bs 78 0x2feaaffaffabfaefeaeb) 12

def eo209 : LOp :=
  .run [.go [] 0] 12 (bs 82 0x2feaaffaffabfaefffaeb) 12

def eo210 : LOp :=
  .run [.go [] 0] 12 (bs 86 0x2feaafffeabfbfbfeffaeb) 12

def eo211 : LOp :=
  .run [.go [] 0] 12 (bs 90 0x2feaafffebfbfabafeffaeb) 12

def eo212 : LOp :=
  .run [.go [] 0] 12 (bs 94 0x2feaafffebfbfabfefeffaeb) 12

def eo213 : LOp :=
  .far 0 (bs 87 0x3ef80ffe3ffff83efe0f80) [4] (bs 118 0x2feaaffaeaaaefeabaaabfefeffaeb)

def eo214 : LOp :=
  .run [.go [] 0] 12 (bs 122 0x2feaaffaeaaaefeabafeabfefeffaeb) 12

def eo215 : LOp :=
  .run [.go [] 0, .ink 2 iz5] 12 (bs 80 0xbfaabfebaaabbfbffeab) 12

def el17 : List LOp :=
  [eo195, eo196, eo197, eo198, eo199, eo200, eo201, eo202, eo203, eo204, eo205, eo206, eo207, eo208, eo209, eo210, eo211, eo212, eo213, eo214, eo215]

def eo216 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaabbfbffefeb) 12

def eo217 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfebfeaababaafeaeb) 12

def eo218 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfaabfebfeaababaafffaeb) 12

def eo219 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xbfaabfebfeaabfebafeffaeb) 12

def eo220 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xbfaabfebfeaabfebfefeffaeb) 12

def eo221 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbfaabfebfefebfaabfefeffaeb) 12

def eo222 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbfaabfebfefebffeabfefeffaeb) 12

def eo223 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbfaabfffafefffbfeabfefeffaeb) 12

def eo224 : LOp :=
  .far 0 (bs 105 0xfbe03ff8fff80ffff83efe0f80) [4] (bs 136 0xbfaabfebaaabbfaaeabfbfeabfefeffaeb)

def eo225 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabfebaaabbfaaebfbfbfeabfefeffaeb) 12

def eo226 : LOp :=
  .run [.go [] 0, .ink 2 iz40] 12 (bs 80 0xbfaabfebaaabbfbffeab) 12

def el18 : List LOp :=
  [eo216, eo217, eo218, eo219, eo220, eo221, eo222, eo223, eo224, eo225, eo226]

def ek15 : Kind :=
  .fast el17 el18 (bs 80 0xbfaabfebaaabbfbffeab) 0 3 1

def ec41 : Cell :=
  ⟨[1], 0, es98, (gs 9), .turn (bs 58 0x2feffaaffbfabab) es99 ep39 [1] es100 es101 0 es102 ek15⟩

def es103 : List Bool :=
  bs 134 0x2abfaffbfbfeafebaabfeaebfabafeffab

def es104 : List Bool :=
  bs 114 0x2abffebfababfafeffabfaebfebab

def ep40 : List Op :=
  (List.flatten [gs 12, [.ink 1 iz41], gs 10, [.lev 6 mz1], gs 9, [.go [1, 0] 2, .lev 6 mz1], gs 3, [.go [1] 2, .go [] 0, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .ink 2
    iz42, .go [] 0]])

def ec42 : Cell :=
  ⟨[1], 0, es103, (gs 3), .turn2 (bs 32 0xaaffbfab) es104 ⟨ep40, [1], (bs 34 0x3ffefefff), (bs 28 0x7c007ff), 0, (bs 17 0xf8fe), [0], (bs 16 0xbfeb)⟩ ek12⟩

def es105 : List Bool :=
  bs 138 0x2abfaffbfbfeaabbfebaefefffeafebabab

def es106 : List Bool :=
  bs 114 0x2abfaffbfbfeafebaabfeaebfbfab

def ep41 : List Op :=
  (List.flatten [gs 6, [.ink 1 iz43], gs 3, [.go [1, 0] 2, .ink 1 iz10], gs 5, [.go [1] 2, .ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1], gs 3, [.go [] 1, .go [] 0, .go []
    0, .ink 2 iz13], gs 5, [.go [1] 2, .lev 4 mz1, .go [] 0]])

def ec43 : Cell :=
  ⟨[1], 0, es105, (List.flatten [[.go [1] 0], gs 4]), .turn (bs 40 0xaaffbfabab) es106 ep41 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) ek2⟩

def em7 : Mark :=
  ⟨bs 64 0xbfbfeabfeabfeaaa, bs 68 0xbfbfeabfeabfeaabf, bs 66 0x2feffaaffaaffbfaa, bs 70 0x2feffaaffaaffbfabf⟩

def em8 : Mark :=
  ⟨bs 96 0xaaffaaaeaeaeaeaefebfeaaa, bs 100 0xaaffaaaeaeaeaeaefebfeaabf, bs 98 0x2abfeaabababababbfaffbfaa, bs 102 0x2abfeaabababababbfaffbfabf⟩

def es107 : List Bool :=
  bs 88 0xbfbfeabfeabfebfafeffab

def es108 : List Bool :=
  bs 64 0xbfbfeabfebffeaab

def ep42 : List Op :=
  (List.flatten [gs 9, [.go [1, 1, 2] 2, .lev 6 mz1], gs 8, [.go [1] 3, .ink 2 iz5], gs 9, [.ink 2 iz26, .go [] 0, .go [1] 2, .ink 1 iz8]])

def ec44 : Cell :=
  ⟨[], 0, es107, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) es108 ep42 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) ek0⟩

def es109 : List Bool :=
  bs 92 0xbfbfeabfebfafefefebabab

def es110 : List Bool :=
  bs 76 0xfebfeaeafeffbffeaab

def ep43 : List Op :=
  (List.flatten [gs 10, [.lev 6 mz1], gs 5, [.go [] 1], gs 8, [.lev 8 mz16], gs 8, [.go [] 1, .ink 2 iz26], gs 3, [.go [1] 2, .ink 2 iz8]])

def ec45 : Cell :=
  ⟨[], 0, es109, (List.flatten [[.go [1] 0, .go [] 0, .go [] 0, .go [1, 2] 2], gs 5]), .turn (bs 58 0x2feffaaffbfabab) es110 ep43 [1] (bs 26 0x3ffeabf) (bs 20 0x7dfff) 0
    (bs 20 0xaaaeb) ek2⟩

def es111 : List Bool :=
  bs 90 0x2feffaaffafebfabafeffab

def es112 : List Bool :=
  bs 66 0x2feffaffffefeffab

def es113 : List Bool :=
  bs 98 0x3ffebffffaaefffbfbfeabfeb

def es114 : List Bool :=
  bs 92 0x7df1fff01ffc07f07c0001f

def es115 : List Bool :=
  bs 89 0xfbe3ffe03ff80fe0f83f80

def es116 : List Bool :=
  bs 128 0xfebaaaababbfefefebbfefeffaaffaeb

def eo227 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebafeaabfebafeaeffbfefeffaaffaeb) 12

def eo228 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebafeaabfebafffaebfbfefeffaaffaeb) 12

def eo229 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebafeaabfebafffaffbfbfefeffaaffaeb) 12

def eo230 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebfeffffefebbfeaaffbfbfefeffaaffaeb) 12

def eo231 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebfeffffefebbfffaaffbfbfefeffaaffaeb) 12

def eo232 : LOp :=
  .run [.go [] 0, .ink 2 iz44] 12 (bs 88 0xbfabffebfaafebaaaeffab) 10

def eo233 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfabffebfaafebaaaefffeb) 12

def eo234 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebfeaabaaabaaaffaaabaeaeb) 11

def eo235 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebfeaabaaabaaaffaaabaffaeb) 12

def eo236 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebfeaabaaabaaaffaafffaffaeb) 12

def eo237 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebfeaabfeaababafeaaaeaaffaeb) 12

def eo238 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebfeaabfeaababafeaaaffaaffaeb) 12

def eo239 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebfeaabfeaababafebfaaffaaffaeb) 12

def eo240 : LOp :=
  .run [.go [] 0, .ink 2 iz20] 12 (bs 84 0xfebfeaabfeaabfffafeab) 12

def eo241 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebfeaabfeaabfffafefeb) 12

def eo242 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebfeaabfeaabffffefeaeb) 12

def eo243 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebfeaabfeaabffffefffaeb) 12

def eo244 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebfeaabfeabfabfaaaeffaeb) 12

def eo245 : LOp :=
  .run [.go [] 0, .ink 2 iz8] 12 (bs 68 0xfebfeaabfebfaaaab) 12

def eo246 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebfeaabfebfaaafeb) 12

def eo247 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebfeaabfebfbfaaaeb) 12

def eo248 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebfeaabfebfbfabfaeb) 12

def eo249 : LOp :=
  .run [.go [] 0, .lev 3 mz1] 12 (bs 52 0xfebfefebfaaab) 12

def eo250 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebfefebfaafeb) 12

def eo251 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfffafefeabaaaeb) 12

def eo252 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfffafefeababfaeb) 12

def eo253 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfffafefebfaaabaeb) 12

def eo254 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfffafefebfaafebaeb) 12

def eo255 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xffffefefeabaaaebaeb) 12

def eo256 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xffffefefeababfaebaeb) 12

def eo257 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xffffefefebfaaabaebaeb) 12

def eo258 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xffffefefebfaafebaebaeb) 12

def eo259 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaafebbfefefeabaaaebaebaeb) 9

def eo260 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaafebbfefefeababfaebaebaeb) 12

def eo261 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaafebbfefefebfaaabaebaebaeb) 12

def eo262 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaafebbfefefebfaafebaebaebaeb) 12

def eo263 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebbfafeffbfefefeabaaaebaebaebaeb) 12

def eo264 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebbfafeffbfefefeababfaebaebaebaeb) 12

def eo265 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebbfafeffbfefefebfaaabaebaebaebaeb) 12

def eo266 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebbfafeffbfefefebfaafebaebaebaebaeb) 12

def eo267 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaebfbfefefeabaaaebaebaebaebaeb) 9

def eo268 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaaaababbfaaebfbfefefeababfaebaebaebaebaeb) 12

def eo269 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaaaababbfaaebfbfefefebfaaabaebaebaebaebaeb) 12

def eo270 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebaaaababbfaaebfbfefefebfaafebaebaebaebaebaeb) 12

def eo271 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebaaaababbfaaffbfbfefefeabaaaebaebaebaebaebaeb) 12

def eo272 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebaaaababbfaaffbfbfefefeababfaebaebaebaebaebaeb) 12

def eo273 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebaaaababbfaaffbfbfefefebfaaabaebaebaebaebaebaeb) 12

def eo274 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebaaaababbfaaffbfbfefefebfaafebaebaebaebaebaebaeb) 12

def eo275 : LOp :=
  .run [.go [] 0, .lev 14 mz29] 12 (bs 52 0xfebafeaababab) 12

def el19 : List LOp :=
  [eo227, eo228, eo229, eo230, eo231, eo232, eo233, eo234, eo235, eo236, eo237, eo238, eo239, eo240, eo241, eo242, eo243, eo244, eo245, eo246, eo247, eo248, eo249, eo250,
    eo251, eo252, eo253, eo254, eo255, eo256, eo257, eo258, eo259, eo260, eo261, eo262, eo263, eo264, eo265, eo266, eo267, eo268, eo269, eo270, eo271, eo272, eo273,
    eo274, eo275, eo160, eo161, eo162, eo163, eo164, eo165, eo166]

def ek16 : Kind :=
  .fast el19 el12 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def ec46 : Cell :=
  ⟨[], 0, es111, [.go [] 0, .go [] 0, .go [1] 0], .turn2 (bs 32 0xaaffbfab) es112 ⟨(List.flatten [[.go [] 0, .go [1, 2] 2], gs 5]), [1], es113, es114, 1, es115, [5],
    es116⟩ ek16⟩

def es117 : List Bool :=
  bs 90 0x2feffaaffaafffeafebabab

def es118 : List Bool :=
  bs 70 0x2feffaaffafebfbfab

def ep44 : List Op :=
  (List.flatten [gs 3, [.go [1, 1, 2] 2, .ink 1 iz13], gs 8, [.go [1] 3, .ink 2 iz5], gs 9, [.ink 2 iz26, .go [] 0, .go [1] 2, .ink 1 iz8]])

def ec47 : Cell :=
  ⟨[1], 0, es117, (gs 5), .turn (bs 40 0xaaffbfabab) es118 ep44 [1] (bs 32 0xfebfefff) (bs 26 0x1f1fc1f) 1 (bs 34 0x2feabbfeb) ek0⟩

def ej6 : List Bool :=
  bs 68 0xbfbfeabfefeffaaff

def ej7 : List Bool :=
  bs 34 0x2abfefeff

def es119 : List Bool :=
  bs 416 0xbfbfefeffaebbfbfebaeabfefeffaeabfebbfbfeabfefeffaaffaeabfebbfbfebaefeffaebaaffaaaeaeaeaeaefebfebfafeffab

def es120 : List Bool :=
  bs 392 0xbfbfefeffaebbfbfebaeabfefeffaeabfebbfbfeabfefeffaaffaeabfebbfbfebaefeffaebaaffaaaeaeaeaeaeffffeaab

def ep45 : List Op :=
  (List.flatten [gs 10, [.lev 6 mz1], gs 26, [.lev 14 mz25], gs 3, [.go [1] 0, .go [1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 iz4], gs 8, [.ink 2 iz26], gs 3, [.go [1, 1]
    0], gs 5, [.go [1, 1, 1] 0, .ink 1 iz45], gs 3, [.go [1, 1, 1, 1, 2] 2], gs 3, [.ink 2 iz46], gs 7, [.ink 1 iz4, .lev 1 mz1], gs 7, [.go [] 1, .go [] 0, .go [] 0,
    .ink 2 iz18], gs 4, [.ink 1 iz1], gs 22, [.lev 12 mz30], gs 7, [.go [1] 2, .lev 5 mz1], gs 5, [.go [1] 2, .go [] 0]])

def es121 : List Bool :=
  bs 86 0x3ffeaafffefeffbfabbfeb

def es122 : List Bool :=
  bs 80 0x7df1fc1ffc07ff7f07c0

def es123 : List Bool :=
  bs 112 0xbfaabfebaaababbfbfefeaeffaeb

def eo276 : LOp :=
  .run [.go [] 0, .ink 2 iz47] 12 (bs 60 0xbfaabfebaaabfeb) 12

def el20 : List LOp :=
  [eo276]

def ek17 : Kind :=
  .fast el20 el12 (bs 60 0xbfaabfebaaabfeb) 0 6 2

def ec48 : Cell :=
  ⟨[], 0, es119, [.go [1] 0, .go [] 0, .go [] 0], .turn (bs 32 0xaaffbfab) es120 ep45 [1] es121 es122 4 es123 ek17⟩

def es124 : List Bool :=
  bs 420 0xbfbfefeffaebbfbfebaeabfefeffaeabfebbfbfeabfefeffaaffaeabfebbfbfebaefeffaebaaffaaaeaeaeaeaefffafefefebabab

def es125 : List Bool :=
  bs 390 0x2feffbfbfebaefeffaebaaffbfbfebaaffaefeffaaffbfbfeabfebaaffaefeffaebbfbfebaeabfefeabfebaaabbfbffeab

def ep46 : List Op :=
  (List.flatten [gs 11, [.ink 2 iz40, .go [] 0, .go [1, 1, 1, 1, 1] 0], gs 9, [.ink 2 iz40], gs 6, [.lev 4 mz1], gs 5, [.ink 1 iz2], gs 8, [.ink 2 iz26], gs 3, [.ink 1
    iz8], gs 10, [.lev 6 mz1], gs 10, [.lev 6 mz1], gs 6, [.ink 2 iz2], gs 4, [.ink 1 iz10], gs 6, [.lev 4 mz1], gs 9, [.go [1] 0, .lev 6 mz1, .go [] 0, .go [1, 1, 1] 0],
    gs 3, [.go [1, 1, 1, 1, 2] 2], gs 3, [.ink 2 iz48], gs 6, [.ink 2 iz5, .go [] 0, .go [] 0, .ink 1 iz1], gs 6, [.ink 1 iz35], gs 6, [.ink 2 iz2], gs 3, [.ink 1 iz1],
    gs 4])

def es126 : List Bool :=
  bs 102 0x3faffbffefeaeffaafebfaaeff

def es127 : List Bool :=
  bs 96 0x7c7f07c1f7ffc7f07ff1fc1f

def es128 : List Bool :=
  bs 104 0xbfaaeffbfabbfeabfafeabbfeb

def eo277 : LOp :=
  .far 0 (bs 97 0xf8fe0f83efff8fe0ffe3f83e) [1] (bs 104 0xbfaaeffbfabbfeabfafeabbfeb)

def el21 : List LOp :=
  [eo277]

def ek18 : Kind :=
  .fast [] el21 (bs 104 0xbfaaeffbfabbfeabfafeabbfeb) 0 0 1

def ec49 : Cell :=
  ⟨[], 0, es124, (List.flatten [[.go [1] 0], gs 5, [.go [1] 0, .go [] 0, .go [] 0]]), .turn (bs 58 0x2feffaaffbfabab) es125 ep46 [1] es126 es127 1 es128 ek18⟩

def es129 : List Bool :=
  bs 418 0x2feffbfbfebaefeffaebaaffbfbfebaaffaefeffaaffbfbfeabfebaaffaefeffaebbfbfebaeabfeaabababababbffebfabafeffab

def es130 : List Bool :=
  bs 394 0x2feffbfbfebaefeffaebaaffbfbfebaaffaefeffaaffbfbfeabfebaaffaefeffaebbfbfebaeabfeaababbfaabfffaafebab

def ep47 : List Op :=
  (List.flatten [[.go [] 0, .go [1] 0, .ink 1 iz10], gs 3, [.ink 1 iz1], gs 5, [.go [1, 1, 1, 1, 1] 0, .ink 2 iz2], gs 6, [.ink 2 iz1], gs 6, [.ink 1 iz4], gs 4, [.ink 1
    iz1, .go [] 0, .go [1, 1] 0], gs 23, [.go [1, 1, 1] 0, .lev 14 mz31], gs 40, [.lev 21 mz32, .go [] 0, .go [] 0, .ink 1 iz8], gs 16, [.go [1] 0, .lev 10 mz19, .go []
    0, .go [1, 1, 2] 2], gs 41, [.go [1] 2, .lev 23 mz33], gs 4, [.go [] 1], gs 6, [.go [] 1, .ink 2 iz47], gs 9])

def es131 : List Bool :=
  bs 90 0x3fbfbffffaaefeabfaebaeb

def es132 : List Bool :=
  bs 92 0x7df7df7dfff7f07dfdf001f

def es133 : List Bool :=
  bs 100 0xbffeffaefeababaaaebaebaeb

def eo278 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xbffeffaefeabababfaebaebaeb) 12

def eo279 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xbffeffaefeabbfaaabaebaebaeb) 12

def eo280 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xbffeffaefeabbfaafebaebaebaeb) 12

def eo281 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xbfaabfebabfaeaefeababaaaebaebaebaeb) 9

def eo282 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xbfaabfebabfaeaefeabababfaebaebaebaeb) 12

def eo283 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xbfaabfebabfaeaefeabbfaaabaebaebaebaeb) 12

def eo284 : LOp :=
  .run [.go [] 0] 12 (bs 152 0xbfaabfebabfaeaefeabbfaafebaebaebaebaeb) 12

def eo285 : LOp :=
  .run [.go [] 0] 12 (bs 156 0xbfaabfffabfbfeaefeababaaaebaebaebaebaeb) 12

def eo286 : LOp :=
  .run [.go [] 0] 12 (bs 160 0xbfaabfffabfbfeaefeabababfaebaebaebaebaeb) 12

def eo287 : LOp :=
  .run [.go [] 0] 12 (bs 164 0xbfaabfffabfbfeaefeabbfaaabaebaebaebaebaeb) 12

def eo288 : LOp :=
  .run [.go [] 0] 12 (bs 168 0xbfaabfffabfbfeaefeabbfaafebaebaebaebaebaeb) 12

def eo289 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xbfabfaaaaaabafeaefeababaaaebaebaebaebaebaeb) 12

def eo290 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xbfabfaaaaaabafeaefeabababfaebaebaebaebaebaeb) 12

def eo291 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xbfabfaaaaaabafeaefeabbfaaabaebaebaebaebaebaeb) 12

def eo292 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xbfabfaaaaaabafeaefeabbfaafebaebaebaebaebaebaeb) 12

def eo293 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xbfabfaaaaaabfefeaefeababaaaebaebaebaebaebaebaeb) 12

def eo294 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xbfabfaaaaaabfefeaefeabababfaebaebaebaebaebaebaeb) 12

def eo295 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xbfabfaaaaaabfefeaefeabbfaaabaebaebaebaebaebaebaeb) 12

def eo296 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xbfabfaaaaaabfefeaefeabbfaafebaebaebaebaebaebaebaeb) 12

def eo297 : LOp :=
  .run [.go [] 0] 12 (bs 204 0xbfabfaaaafeabfefeaefeababaaaebaebaebaebaebaebaebaeb) 12

def eo298 : LOp :=
  .run [.go [] 0] 12 (bs 208 0xbfabfaaaafeabfefeaefeabababfaebaebaebaebaebaebaebaeb) 12

def eo299 : LOp :=
  .run [.go [] 0] 12 (bs 212 0xbfabfaaaafeabfefeaefeabbfaaabaebaebaebaebaebaebaebaeb) 12

def eo300 : LOp :=
  .run [.go [] 0] 12 (bs 216 0xbfabfaaaafeabfefeaefeabbfaafebaebaebaebaebaebaebaebaeb) 12

def eo301 : LOp :=
  .run [.go [] 0, .lev 18 mz34] 12 (bs 46 0x2feafeafeaab) 12

def el22 : List LOp :=
  [eo278, eo279, eo280, eo281, eo282, eo283, eo284, eo285, eo286, eo287, eo288, eo289, eo290, eo291, eo292, eo293, eo294, eo295, eo296, eo297, eo298, eo299, eo300, eo301,
    eo58, eo59, eo60, eo61, eo62, eo63, eo64, eo65]

def ek19 : Kind :=
  .fast el22 el3 (bs 16 0xbfeb) 2 0 1

def ec50 : Cell :=
  ⟨[], 0, es129, [.go [] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) es130 ep47 [1, 3] es131 es132 1 es133 ek19⟩

def es134 : List Bool :=
  bs 418 0x2feffbfbfebaefeffaebaaffbfbfebaaffaefeffaaffbfbfeabfebaaffaefeffaebbfbfebaeabfeaabababababbfafffeafebabab

def es135 : List Bool :=
  bs 398 0x2feffbfbfebaefeffaebaaffbfbfebaaffaefeffaaffbfbfeabfebaaffaefeffaebbfbfebaeabfeaabababababbffebfbfab

def ep48 : List Op :=
  (List.flatten [gs 4, [.ink 1 iz13], gs 26, [.lev 14 mz25], gs 3, [.go [1] 0, .go [1, 1, 1, 1] 0, .go [] 0, .go [] 0, .ink 1 iz4], gs 8, [.ink 2 iz26], gs 3, [.go [1, 1]
    0], gs 5, [.go [1, 1, 1] 0, .ink 1 iz45], gs 3, [.go [1, 1, 1, 1, 2] 2], gs 3, [.ink 2 iz46], gs 7, [.ink 1 iz4, .lev 1 mz1], gs 7, [.go [] 1, .go [] 0, .go [] 0,
    .ink 2 iz18], gs 4, [.ink 1 iz1], gs 22, [.lev 12 mz30], gs 7, [.go [1] 2, .lev 5 mz1], gs 5, [.go [1] 2, .go [] 0]])

def ec51 : Cell :=
  ⟨[1], 0, es134, (gs 5), .turn (bs 40 0xaaffbfabab) es135 ep48 [1] es121 es122 4 es123 ek17⟩

def ej8 : List Bool :=
  bs 42 0x2abfaaeaeff

def ej9 : List Bool :=
  bs 68 0xbfbfeabfeabfefeff

/-! The new levels -/

def enode0 : Node :=
  ⟨ey0, ea0, [], .dig ep1, 13, ey1, ec0, ec1, ec2, ec3⟩

def enode1 : Node :=
  ⟨ey1, ea1, [], .dig (gs 4), 3, ey2, ec4, ec5, ec6, ec7⟩

def enode2 : Node :=
  ⟨ey2, ea2, [], .dig [.go [] 0, .go [] 0], 2, ey3, ec8, ec9, ec10, ec11⟩

def enode3 : Node :=
  ⟨ey3, ea3, [], .dig ep11, 17, ey4, ec12, ec13, ec14, ec15⟩

def enode4 : Node :=
  ⟨ey4, ea4, [], .dig ep16, 51, ey5, ec16, ec17, ec18, ec19⟩

def enode5 : Node :=
  ⟨ey5, ea5, [], .turn ep21 [1] es1 es2 2 es3 el9 995, 14, ey6, ec20, ec21, ec22, ec23⟩

/-! The first digits -/

def eg0 : Step := ⟨[(ej0, 1)], em2, ec24, ec25, ec26, ec27⟩

def eg1 : Step := ⟨[(ej1, 1), (ej2, 1)], em2, ec28, ec29, ec30, ec31⟩

def eg2 : Step := ⟨[(ej3, 0)], em2, ec32, ec33, ec34, ec35⟩

def eg3 : Step := ⟨[(ej4, 1)], em1, ec36, ec37, ec38, ec39⟩

def eg4 : Step := ⟨[(ej5, 1)], em2, ec40, ec41, ec42, ec43⟩

def eg5 : Step := ⟨[], em2, ec8, ec9, ec10, ec11⟩

def eg6 : Step := ⟨[], em7, ec8, ec9, ec10, ec11⟩

def eg7 : Step := ⟨[], em8, ec44, ec45, ec46, ec47⟩

def eg8 : Step := ⟨[(ej1, 1), (ej1, 1), (ej3, 0), (ej6, 0), (ej3, 0), (ej7, 0), (ej1, 1), (ej0, 1)], em2, ec48, ec49, ec50, ec51⟩

/-! The tape -/

def erNodes : List Node := [enode0, enode1, enode2, enode3, enode4, enode5]

/-- The string at the gap, and the packet that erases the run. -/
def erC : CalmC :=
  ⟨bs 25 0xbfafeb, [], bs 27 0x7fafebf, bs 37 0xf83e0f800, false, .lev false (bs 278 0x1fd555fd55fd7f57f5fff57f5ffffff5fd5557f7f5fff57f5fd7f5555fdfd55fd7f555) (bs 289
    0xfeaaafeaafebfabfafffabfaffffffafeaaabfbfafffabfafebfaaaafefffaafebfafeab) 20 (List.flatten [gs 6, [.ink 2 iz33], gs 4, [.ink 1 iz1], gs 6, [.ink 1 iz4], gs 3, [.ink
    1 iz1], gs 6, [.ink 2 iz2], gs 7, [.ink 2 iz14], gs 5, [.ink 2 iz8], gs 16]) 9 em0 (bs 157 0xfeaaafeafeabffebaaabaaabfeffbfafeabbfab), [1, 1, 1, 1, 1], 0, bs 294
    0x2aabbfebaefefebfeabfebaefeffaebaaffaefeffaaffaeabfebbfbfeaabbfebaefebfaaeb, (List.flatten [gs 3, [.go [1, 1] 0, .ink 3 iz8, .ink 2 iz33, .ink 1 iz1, .ink 1 iz4,
    .ink 1 iz1, .ink 2 iz2, .ink 2 iz14, .ink 2 iz8]])⟩

/-- The cells between the certificate and the counter. -/
def erRest : List Bool := bs 311 0x557fdfdff7f577fd75d5d5575557f5fff55fff5557f5fd5fd7f5fd557f555fdfd5d57f55fff5fd

/-- The string behind the run. -/
def erG : List Bool := bs 590
    0x2abfefeffbfabbfebaeaeaabaaabfafffaafffaaabfafeafebfafeaabfaaafefeaeabfaafffafebfaaabfaabfafeafebffeafebfffffebfaaaafefebffeafebfafeaaabfbfaabfafeaaa

/-- The words of the block of the run. -/
def erN : Nat := 32351553880020429575554

def erRow : List Step := [eg0, eg1, eg2, eg3, eg4, eg5, eg6, eg7, eg8]

/-- The words (less one) and the digits of the row. -/
def erAt : List (Nat × Nat) := [(1516479088125957636340, 3), (379119772031489409076, 3), (94779943007872352266, 0), (23694985751968088064, 0), (5923746437992022007, 1),
    (1480936609498005500, 3), (370234152374501373, 3), (92558538093625338, 1), (23139634523406303, 3)]

/-- The rest of the counter. -/
def erMore : List Piece := [.ink ej8 0, .ink ej1 1, .ink ej2 0, .lev em2 0 5784908630851569, .ink ej0 1, .ink ej9 0, .lev em8 2 1446227157712883, .ink ej1 1, .ink ej1 1,
    .ink ej3 0, .ink ej6 0, .ink ej3 0, .ink ej7 0, .ink ej1 1, .ink ej0 1, .lev em2 3 361556789428189, .ink ej8 0, .ink ej1 1, .ink ej2 0, .lev em2 3 90389197357040,
    .ink ej0 1, .ink ej9 0, .lev em8 1 22597299339250, .ink ej1 1, .ink ej1 1, .ink ej3 0, .ink ej6 0, .ink ej3 0, .ink ej7 0, .ink ej1 1, .ink ej0 1, .lev em2 3
    5649324834781, .ink ej8 0, .ink ej1 1, .ink ej2 0, .lev em2 3 1412331208688, .ink ej0 1, .ink ej9 0, .lev em8 1 353082802162, .ink ej1 1, .ink ej1 1, .ink ej3 0, .ink
    ej6 0, .ink ej3 0, .ink ej7 0, .ink ej1 1, .ink ej0 1, .lev em2 3 88270700509, .ink ej8 0, .ink ej1 1, .ink ej2 0, .lev em2 3 22067675120, .ink ej0 1, .ink ej9 0,
    .lev em8 1 5516918770, .ink ej1 1, .ink ej1 1, .ink ej3 0, .ink ej6 0, .ink ej3 0, .ink ej7 0, .ink ej1 1, .ink ej0 1, .lev em2 3 1379229661, .ink ej8 0, .ink ej1 1,
    .ink ej2 0, .lev em2 3 344807408, .ink ej0 1, .ink ej9 0, .lev em8 1 86201842, .ink ej1 1, .ink ej1 1, .ink ej3 0, .ink ej6 0, .ink ej3 0, .ink ej7 0, .ink ej1 1,
    .ink ej0 1, .lev em2 3 21550429, .ink ej8 0, .ink ej1 1, .ink ej2 0, .lev em2 3 5387600, .ink ej0 1, .ink ej9 0, .lev em8 1 1346890, .ink ej1 1, .ink ej1 1, .ink ej3
    0, .ink ej6 0, .ink ej3 0, .ink ej7 0, .ink ej1 1, .ink ej0 1, .lev em2 3 336691, .ink ej8 0, .ink ej1 1, .ink ej2 0, .lev em2 2 84166, .ink ej0 1, .ink ej9 0, .lev
    em8 0 21032, .ink ej1 1, .ink ej1 1, .ink ej3 0, .ink ej6 0, .ink ej3 0, .ink ej7 0, .ink ej1 1, .ink ej0 1, .lev em2 2 5227, .ink ej8 0, .ink ej1 1, .ink ej2 0, .lev
    em2 2 1300, .ink ej0 1, .ink ej9 0, .lev em8 3 315, .ink ej1 1, .ink ej1 1, .ink ej3 0, .ink ej6 0, .ink ej3 0, .ink ej7 0, .ink ej1 1, .ink ej0 1]

/-- The counter in front of the string `erS`. -/
def erTop : List Piece := .lev em6 0 6065916352503830545384 :: rowP erRow erAt erMore

/-- What stands behind the counter: neither a digit nor a string with a stock. -/
def erS : List Bool := U 48 ++ bs 1532
    0xaaaeffaebbfbfebaeabfefeffaebbfeaabaaafeabffffafebfaffffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaeafffeabababfffaaeaefeaafefebfeaaafeaebaaaabaebaebaefeffaaffaefeffaebaafeababbfebbfabf

/-- What it does with the first packets, before the tape behind it is asked. -/
def erP : List Op := (List.flatten [[.go [] 0, .lev 49 mz1, .ink 1 iz46, .ink 2 iz2, .ink 1 iz4], gs 3, [.lev 8 mz1], gs 5, [.ink 2 iz26], gs 10, [.ink 1 iz49], gs 44,
    [.lev 23 mz35], gs 7, [.ink 2 iz2], gs 6, [.ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1], gs 12, [.ink 1 iz50, .go [] 0, .go [] 0, .ink 1 iz1], gs 7, [.ink 1 iz5], gs
    7, [.ink 2 iz2], gs 8, [.ink 2 iz26], gs 4, [.lev 3 mz1, .go [] 0, .go [] 0, .ink 1 iz46], gs 3, [.ink 2 iz2], gs 7, [.ink 1 iz4, .go [] 0, .go [] 0, .lev 2 mz1], gs
    8, [.ink 2 iz26], gs 10, [.ink 1 iz49], gs 44, [.lev 23 mz35], gs 7, [.ink 2 iz2], gs 6, [.ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1], gs 12, [.ink 1 iz50, .go [] 0,
    .go [] 0, .ink 1 iz1], gs 7, [.ink 1 iz5], gs 7, [.ink 2 iz2], gs 8, [.ink 2 iz26], gs 4, [.lev 3 mz1, .go [] 0, .go [] 0, .ink 1 iz46], gs 3, [.ink 2 iz2], gs 7,
    [.ink 1 iz4, .go [] 0, .go [] 0, .lev 2 mz1], gs 8, [.ink 2 iz26], gs 10, [.ink 1 iz49], gs 44, [.lev 23 mz35], gs 7, [.ink 2 iz2], gs 6, [.ink 2 iz2, .go [] 0, .go
    [] 0, .ink 1 iz1], gs 12, [.ink 1 iz50, .go [] 0, .go [] 0, .ink 1 iz1], gs 7, [.ink 1 iz5], gs 7, [.ink 2 iz2], gs 8, [.ink 2 iz26], gs 4, [.lev 3 mz1, .go [] 0, .go
    [] 0, .ink 1 iz46], gs 3, [.ink 2 iz2], gs 7, [.ink 1 iz4, .go [] 0, .go [] 0, .lev 2 mz1], gs 8, [.ink 2 iz26], gs 10, [.ink 1 iz49], gs 44, [.lev 23 mz35], gs 7,
    [.ink 2 iz2], gs 6, [.ink 2 iz2, .go [] 0, .go [] 0, .ink 1 iz1], gs 12, [.ink 1 iz50, .go [] 0, .go [] 0, .ink 1 iz1], gs 7, [.ink 1 iz5], gs 24, [.lev 13 mz0], gs
    8, [.lev 5 mz1, .go [] 0]])

/-! The checks -/

theorem xs0 : enode0.small es16 = true := by decide +kernel

theorem xp0 : enode0.plan = true := by decide +kernel

theorem xw0 : enode0.walk = true := by decide +kernel

theorem xc0 : ec0.ok (U 2 ++ (em0.m0 ++ es16)) = true := by decide +kernel

theorem xc1 : ec1.ok (U 2 ++ (em0.m1 ++ es16)) = true := by decide +kernel

theorem xc2 : ec2.ok (U 2 ++ (em0.m2 ++ es16)) = true := by decide +kernel

theorem xc3 : ec3.ok (U 2 ++ (em0.m3 ++ es16)) = true := by decide +kernel

theorem xs1 : enode1.small ([]) = true := by decide +kernel

theorem xp1 : enode1.plan = true := by decide +kernel

theorem xw1 : enode1.walk = true := by decide +kernel

theorem xc4 : ec4.ok (U 2 ++ (em1.m0 ++ ([]))) = true := by decide +kernel

theorem xc5 : ec5.ok (U 2 ++ (em1.m1 ++ ([]))) = true := by decide +kernel

theorem xc6 : ec6.ok (U 2 ++ (em1.m2 ++ ([]))) = true := by decide +kernel

theorem xc7 : ec7.ok (U 2 ++ (em1.m3 ++ ([]))) = true := by decide +kernel

theorem xs2 : enode2.small ([]) = true := by decide +kernel

theorem xp2 : enode2.plan = true := by decide +kernel

theorem xw2 : enode2.walk = true := by decide +kernel

theorem xc8 : ec8.ok (U 2 ++ (em2.m0 ++ ([]))) = true := by decide +kernel

theorem xc9 : ec9.ok (U 2 ++ (em2.m1 ++ ([]))) = true := by decide +kernel

theorem xc10 : ec10.ok (U 2 ++ (em2.m2 ++ ([]))) = true := by decide +kernel

theorem xc11 : ec11.ok (U 2 ++ (em2.m3 ++ ([]))) = true := by decide +kernel

theorem xs3 : enode3.small es43 = true := by decide +kernel

theorem xp3 : enode3.plan = true := by decide +kernel

theorem xw3 : enode3.walk = true := by decide +kernel

theorem xc12 : ec12.ok (U 2 ++ (em2.m0 ++ es43)) = true := by decide +kernel

theorem xc13 : ec13.ok (U 2 ++ (em2.m1 ++ es43)) = true := by decide +kernel

theorem xc14 : ec14.ok (U 2 ++ (em2.m2 ++ es43)) = true := by decide +kernel

theorem xc15 : ec15.ok (U 2 ++ (em2.m3 ++ es43)) = true := by decide +kernel

theorem xs4 : enode4.small es52 = true := by decide +kernel

theorem xp4 : enode4.plan = true := by decide +kernel

theorem xw4 : enode4.walk = true := by decide +kernel

theorem xc16 : ec16.ok (U 2 ++ (em3.m0 ++ es52)) = true := by decide +kernel

theorem xc17 : ec17.ok (U 2 ++ (em3.m1 ++ es52)) = true := by decide +kernel

theorem xc18 : ec18.ok (U 2 ++ (em3.m2 ++ es52)) = true := by decide +kernel

theorem xc19 : ec19.ok (U 2 ++ (em3.m3 ++ es52)) = true := by decide +kernel

theorem xs5 : enode5.small ([]) = true := by decide +kernel

theorem xp5 : enode5.plan = true := by decide +kernel

theorem xw5 : enode5.walk = true := by decide +kernel

theorem xc20 : ec20.ok (U 2 ++ (em4.m0 ++ ([]))) = true := by decide +kernel

theorem xc21 : ec21.ok (U 2 ++ (em4.m1 ++ ([]))) = true := by decide +kernel

theorem xc22 : ec22.ok (U 2 ++ (em4.m2 ++ ([]))) = true := by decide +kernel

theorem xc23 : ec23.ok (U 2 ++ (em4.m3 ++ ([]))) = true := by decide +kernel

theorem enode0_ok : enode0.ok = true := Node.of xs0 xp0 xw0 xc0 xc1 xc2 xc3

theorem enode1_ok : enode1.ok = true := Node.of xs1 xp1 xw1 xc4 xc5 xc6 xc7

theorem enode2_ok : enode2.ok = true := Node.of xs2 xp2 xw2 xc8 xc9 xc10 xc11

theorem enode3_ok : enode3.ok = true := Node.of xs3 xp3 xw3 xc12 xc13 xc14 xc15

theorem enode4_ok : enode4.ok = true := Node.of xs4 xp4 xw4 xc16 xc17 xc18 xc19

theorem enode5_ok : enode5.ok = true := Node.of xs5 xp5 xw5 xc20 xc21 xc22 xc23

theorem eg0_ok : eg0.ok em6 = true := by decide +kernel

theorem eg1_ok : eg1.ok em2 = true := by decide +kernel

theorem eg2_ok : eg2.ok em2 = true := by decide +kernel

theorem eg3_ok : eg3.ok em2 = true := by decide +kernel

theorem eg4_ok : eg4.ok em1 = true := by decide +kernel

theorem eg5_ok : eg5.ok em2 = true := by decide +kernel

theorem eg6_ok : eg6.ok em2 = true := by decide +kernel

theorem eg7_ok : eg7.ok em7 = true := by decide +kernel

theorem eg8_ok : eg8.ok em8 = true := by decide +kernel

theorem erNodes_ok : ∀ N ∈ erNodes, N.ok = true := by
  simp only [erNodes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨enode0_ok, enode1_ok, enode2_ok, enode3_ok, enode4_ok, enode5_ok⟩

theorem erRow_ok : rowOk em6 erRow := ⟨eg0_ok, eg1_ok, eg2_ok, eg3_ok, eg4_ok, eg5_ok, eg6_ok, eg7_ok, eg8_ok, trivial⟩

end H60438
