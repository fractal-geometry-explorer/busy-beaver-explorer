import GrownCounter
import GapCopies
import LongString

/-!
# A real gap where the packets use up a run of ones: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/gap_tape.py`, `py/after/long_strings.lean`, `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every step.  The theorems are in GrownUsed.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Strings and programs -/

def mu0 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩

def mu1 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def mu2 : Mark := ⟨bs 68 0xaaffbfbfefefeabaa, bs 72 0xaaffbfbfefefeababf, bs 70 0x2abfefeffbfbfafeaa, bs 74 0x2abfefeffbfbfafeabf⟩

def mu3 : Mark := ⟨bs 58 0x2feffbfabbfeaaa, bs 62 0x2feffbfabbfeaabf, bs 60 0xbfbfefeaeffbfaa, bs 64 0xbfbfefeaeffbfabf⟩

def mu4 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def mu5 : Mark := ⟨bs 48 0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩

def mu6 : Mark := ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩

def iu0 : List Bool := bs 68 0xaaffbfbfefeffaaff

def iu1 : List Bool := bs 32 0xaaffaaff

def iu2 : List Bool := bs 24 0xaaaeff

def iu3 : List Bool := bs 50 0x2abfefeffaaff

def iu4 : List Bool := bs 16 0xaaff

def iu5 : List Bool := bs 18 0x2feff

def iu6 : List Bool := bs 26 0x2abfaff

def iu7 : List Bool := bs 52 0xbfbfeaabbfaff

def iu8 : List Bool := bs 52 0xbfbfefeffaaff

def iu9 : List Bool := bs 66 0x2abfefeaeffaaaeff

def iu10 : List Bool := bs 26 0x2feaeff

def iu11 : List Bool := bs 44 0xaafebfefeff

def iu12 : List Bool := bs 68 0xaafebfeabfefeaeff

def iu13 : List Bool := bs 76 0xaaffaaffbfababbfaff

def iu14 : List Bool := bs 34 0x2feffaaff

def uo0 : LOp :=
  .far 0 (bs 27 0x3e3f83e) [1] (bs 34 0x2feabbfeb)

def ul0 : List LOp :=
  [uo0]

def uk0 : Kind :=
  .fast [] ul0 (bs 34 0x2feabbfeb) 0 0 1

def uc0 : Cell :=
  ⟨[1], 0, (bs 40 0xfeafebabab), (List.flatten [[.go [] 1], gs 3, [.go [1] 2]]), .turn (bs 40 0xaaffbfabab) (bs 34 0x3faffbfab) [.go [] 0] [1] (bs 32 0xfebfefff) (bs 26
    0x1f1fc1f) 1 (bs 34 0x2feabbfeb) uk0⟩

def us0 : List Bool :=
  bs 66 0x2abfebaebfafeffab

def uk1 : Kind :=
  .third ⟨bs 8 0xaa, bs 34 0x2feabfaeb, bs 33 0xfbefbffe⟩ [] 0

def uc1 : Cell :=
  ⟨[], 0, us0, [.go [1] 0, .go [] 0, .go [1] 0], .turn (bs 32 0xaaffbfab) (bs 38 0x2bfabfaaab) (List.flatten [gs 9, [.go [1] 2, .lev 6 mu0, .go [] 0]]) [1] (bs 26
    0x3ffeabf) (bs 20 0x7dfff) 0 (bs 20 0xaaaeb) uk1⟩

def us1 : List Bool :=
  bs 90 0x2feffaaffafebfabafeffab

def us2 : List Bool :=
  bs 66 0x2feffaffffefeffab

def us3 : List Bool :=
  bs 98 0x3ffebffffaaefffbfbfeabfeb

def us4 : List Bool :=
  bs 92 0x7df1fff01ffc07f07c0001f

def us5 : List Bool :=
  bs 89 0xfbe3ffe03ff80fe0f83f80

def us6 : List Bool :=
  bs 128 0xfebaaaababbfefefebbfefeffaaffaeb

def uo1 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebafeaabfebafeaeffbfefeffaaffaeb) 12

def uo2 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebafeaabfebafffaebfbfefeffaaffaeb) 12

def uo3 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebafeaabfebafffaffbfbfefeffaaffaeb) 12

def uo4 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebfeffffefebbfeaaffbfbfefeffaaffaeb) 12

def uo5 : LOp :=
  .run [.go [] 0] 12 (bs 148 0xfebfeffffefebbfffaaffbfbfefeffaaffaeb) 12

def uo6 : LOp :=
  .run [.go [] 0, .ink 2 iu0] 12 (bs 88 0xbfabffebfaafebaaaeffab) 10

def uo7 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xbfabffebfaafebaaaefffeb) 12

def uo8 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebfeaabaaabaaaffaaabaeaeb) 11

def uo9 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebfeaabaaabaaaffaaabaffaeb) 12

def uo10 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebfeaabaaabaaaffaafffaffaeb) 12

def uo11 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebfeaabfeaababafeaaaeaaffaeb) 12

def uo12 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebfeaabfeaababafeaaaffaaffaeb) 12

def uo13 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebfeaabfeaababafebfaaffaaffaeb) 12

def uo14 : LOp :=
  .run [.go [] 0, .ink 2 iu1] 12 (bs 84 0xfebfeaabfeaabfffafeab) 12

def uo15 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xfebfeaabfeaabfffafefeb) 12

def uo16 : LOp :=
  .run [.go [] 0] 12 (bs 92 0xfebfeaabfeaabffffefeaeb) 12

def uo17 : LOp :=
  .run [.go [] 0] 12 (bs 96 0xfebfeaabfeaabffffefffaeb) 12

def uo18 : LOp :=
  .run [.go [] 0] 12 (bs 100 0xfebfeaabfeabfabfaaaeffaeb) 12

def uo19 : LOp :=
  .run [.go [] 0, .ink 2 iu2] 12 (bs 68 0xfebfeaabfebfaaaab) 12

def uo20 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebfeaabfebfaaafeb) 12

def uo21 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebfeaabfebfbfaaaeb) 12

def uo22 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xfebfeaabfebfbfabfaeb) 12

def uo23 : LOp :=
  .run [.go [] 0, .lev 3 mu1] 12 (bs 52 0xfebfefebfaaab) 12

def uo24 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebfefebfaafeb) 12

def uo25 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfffafefeabaaaeb) 12

def uo26 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfffafefeababfaeb) 12

def uo27 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfffafefebfaaabaeb) 12

def uo28 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfffafefebfaafebaeb) 12

def uo29 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xffffefefeabaaaebaeb) 12

def uo30 : LOp :=
  .run [.go [] 0] 12 (bs 80 0xffffefefeababfaebaeb) 12

def uo31 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xffffefefebfaaabaebaeb) 12

def uo32 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xffffefefebfaafebaebaeb) 12

def uo33 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaafebbfefefeabaaaebaebaeb) 9

def uo34 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaafebbfefefeababfaebaebaeb) 12

def uo35 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaafebbfefefebfaaabaebaebaeb) 12

def uo36 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaafebbfefefebfaafebaebaebaeb) 12

def uo37 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebbfafeffbfefefeabaaaebaebaebaeb) 12

def uo38 : LOp :=
  .run [.go [] 0] 12 (bs 136 0xfebbfafeffbfefefeababfaebaebaebaeb) 12

def uo39 : LOp :=
  .run [.go [] 0] 12 (bs 140 0xfebbfafeffbfefefebfaaabaebaebaebaeb) 12

def uo40 : LOp :=
  .run [.go [] 0] 12 (bs 144 0xfebbfafeffbfefefebfaafebaebaebaebaeb) 12

def uo41 : LOp :=
  .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaebfbfefefeabaaaebaebaebaebaeb) 9

def uo42 : LOp :=
  .run [.go [] 0] 12 (bs 176 0xfebaaaababbfaaebfbfefefeababfaebaebaebaebaeb) 12

def uo43 : LOp :=
  .run [.go [] 0] 12 (bs 180 0xfebaaaababbfaaebfbfefefebfaaabaebaebaebaebaeb) 12

def uo44 : LOp :=
  .run [.go [] 0] 12 (bs 184 0xfebaaaababbfaaebfbfefefebfaafebaebaebaebaebaeb) 12

def uo45 : LOp :=
  .run [.go [] 0] 12 (bs 188 0xfebaaaababbfaaffbfbfefefeabaaaebaebaebaebaebaeb) 12

def uo46 : LOp :=
  .run [.go [] 0] 12 (bs 192 0xfebaaaababbfaaffbfbfefefeababfaebaebaebaebaebaeb) 12

def uo47 : LOp :=
  .run [.go [] 0] 12 (bs 196 0xfebaaaababbfaaffbfbfefefebfaaabaebaebaebaebaebaeb) 12

def uo48 : LOp :=
  .run [.go [] 0] 12 (bs 200 0xfebaaaababbfaaffbfbfefefebfaafebaebaebaebaebaebaeb) 12

def uo49 : LOp :=
  .run [.go [] 0, .lev 14 mu2] 12 (bs 52 0xfebafeaababab) 12

def uo50 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebafeaababfeb) 12

def uo51 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebafeabfaabfeb) 12

def uo52 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebafeabffeabfeb) 12

def uo53 : LOp :=
  .run [.go [] 0] 12 (bs 84 0xbfaabfffaaebfbfeabfeb) 10

def uo54 : LOp :=
  .run [.go [] 0] 12 (bs 88 0xbfaabfffaaffbfbfeabfeb) 12

def uo55 : LOp :=
  .far 0 (bs 81 0xf8fff80ffe3ffefe0f80) [4] (bs 112 0xbfaabfebaaababaaffbfbfeabfeb)

def uo56 : LOp :=
  .run [.go [] 0, .ink 1 iu3] 12 (bs 60 0xbfaabfebaaabfeb) 12

def ul1 : List LOp :=
  [uo1, uo2, uo3, uo4, uo5, uo6, uo7, uo8, uo9, uo10, uo11, uo12, uo13, uo14, uo15, uo16, uo17, uo18, uo19, uo20, uo21, uo22, uo23, uo24, uo25, uo26, uo27, uo28, uo29,
    uo30, uo31, uo32, uo33, uo34, uo35, uo36, uo37, uo38, uo39, uo40, uo41, uo42, uo43, uo44, uo45, uo46, uo47, uo48, uo49, uo50, uo51, uo52, uo53, uo54, uo55, uo56]

def uo57 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xbfaabfebafeabfeb) 12

def uo58 : LOp :=
  .run [.go [] 0, .ink 1 iu4] 12 (bs 46 0x2fffaafffeab) 12

def uo59 : LOp :=
  .run [.go [] 0] 12 (bs 50 0x2fffaafffefeb) 12

def uo60 : LOp :=
  .run [.go [] 0] 12 (bs 54 0x2fffafeaafeaeb) 12

def uo61 : LOp :=
  .run [.go [] 0] 12 (bs 58 0x2fffafeaafffaeb) 12

def uo62 : LOp :=
  .run [.go [] 0] 12 (bs 62 0x2fffafffafeffaeb) 12

def uo63 : LOp :=
  .run [.go [] 0] 12 (bs 66 0x2fffaffffefeffaeb) 12

def uo64 : LOp :=
  .far 0 (bs 59 0x3ef80ffe0000f80) [4] (bs 90 0x2feaafffeabfaeaefeffaeb)

def uo65 : LOp :=
  .run [.go [] 0, .ink 2 iu5] 12 (bs 64 0xbfaabfffaafebfeb) 12

def uo66 : LOp :=
  .far 0 (bs 57 0xf80fbffefe0f80) [4] (bs 88 0xbfaabfebaaababaafebfeb)

def uo67 : LOp :=
  .run [.go [] 0, .ink 1 iu6] 12 (bs 60 0xbfaabfebaaabfeb) 12

def ul2 : List LOp :=
  [uo57, uo58, uo59, uo60, uo61, uo62, uo63, uo64, uo65, uo66, uo67]

def uk2 : Kind :=
  .fast ul1 ul2 (bs 60 0xbfaabfebaaabfeb) 2 6 2

def uc2 : Cell :=
  ⟨[], 0, us1, [.go [] 0, .go [] 0, .go [1] 0], .turn2 (bs 32 0xaaffbfab) us2 ⟨(List.flatten [[.go [] 0, .go [1, 2] 2], gs 5]), [1], us3, us4, 1, us5, [5], us6⟩ uk2⟩

def us7 : List Bool :=
  bs 134 0x2aabbfebaeabfefeffaebfafefefebabab

def us8 : List Bool :=
  bs 96 0xabffeaaaefeaebfababfeaab

def up0 : List Op :=
  (List.flatten [gs 13, [.go [] 1], gs 23, [.go [] 1, .lev 20 mu3], gs 8, [.go [] 1, .ink 2 iu7, .go [] 0, .go [] 1], gs 3, [.go [] 1], gs 4])

def us9 : List Bool :=
  bs 106 0x3ffeaabbfebfffbfbfefeffaaff

def us10 : List Bool :=
  bs 100 0x7c7ffc07ff01ffc001f1fdfff

def us11 : List Bool :=
  bs 100 0xabffeaaaeaefeffbfbfeabfeb

def uo68 : LOp :=
  .run [.go [] 0, .ink 1 iu8] 12 (bs 38 0x3ffaaabfeb) 13

def uo69 : LOp :=
  .run [.go [] 0] 12 (bs 42 0x3ffafeabfeb) 12

def uo70 : LOp :=
  .run [.go [] 0, .ink 1 iu4] 12 (bs 48 0xfebaaaabaaab) 9

def uo71 : LOp :=
  .run [.go [] 0] 12 (bs 52 0xfebaaaabaafeb) 12

def uo72 : LOp :=
  .run [.go [] 0] 12 (bs 56 0xfebaaafebaaaeb) 12

def uo73 : LOp :=
  .run [.go [] 0] 12 (bs 60 0xfebaaafebabfaeb) 12

def uo74 : LOp :=
  .run [.go [] 0] 12 (bs 64 0xfebaaafffaaabaeb) 12

def uo75 : LOp :=
  .run [.go [] 0] 12 (bs 68 0xfebaaafffaafebaeb) 12

def uo76 : LOp :=
  .run [.go [] 0] 12 (bs 72 0xfebbfafeffaaaebaeb) 12

def uo77 : LOp :=
  .run [.go [] 0] 12 (bs 76 0xfebbfafeffabfaebaeb) 12

def uo78 : LOp :=
  .run [.go [] 0] 12 (bs 104 0xfebaaaababbfaaeaaaabaebaeb) 9

def uo79 : LOp :=
  .run [.go [] 0] 12 (bs 108 0xfebaaaababbfaaeaaafebaebaeb) 12

def uo80 : LOp :=
  .run [.go [] 0] 12 (bs 112 0xfebaaaababbfaaebfaaaebaebaeb) 12

def uo81 : LOp :=
  .run [.go [] 0] 12 (bs 116 0xfebaaaababbfaaebfabfaebaebaeb) 12

def uo82 : LOp :=
  .run [.go [] 0] 12 (bs 120 0xfebaaaababbfaaffaaaabaebaebaeb) 12

def uo83 : LOp :=
  .run [.go [] 0] 12 (bs 124 0xfebaaaababbfaaffaaafebaebaebaeb) 12

def uo84 : LOp :=
  .run [.go [] 0] 12 (bs 128 0xfebaaaababbfaaffbfaaaebaebaebaeb) 12

def uo85 : LOp :=
  .run [.go [] 0] 12 (bs 132 0xfebaaaababbfaaffbfabfaebaebaebaeb) 12

def uo86 : LOp :=
  .run [.go [] 0, .lev 9 mu4] 12 (bs 52 0xfebafeaababab) 12

def ul3 : List LOp :=
  [uo68, uo69, uo70, uo71, uo72, uo73, uo74, uo75, uo76, uo77, uo78, uo79, uo80, uo81, uo82, uo83, uo84, uo85, uo86, uo50, uo51, uo52, uo53, uo54, uo55, uo56]

def uk3 : Kind :=
  .fast ul3 ul2 (bs 60 0xbfaabfebaaabfeb) 1 6 2

def uc3 : Cell :=
  ⟨[], 0, us7, (List.flatten [[.go [1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0], gs 5]), .turn (bs 58 0x2feffaaffbfabab) us8 up0 [1] us9 us10 0 us11 uk3⟩

def um0 : Mark :=
  ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩

def um1 : Mark :=
  ⟨bs 64 0xbfbfeabfeabfeaaa, bs 68 0xbfbfeabfeabfeaabf, bs 66 0x2feffaaffaaffbfaa, bs 70 0x2feffaaffaaffbfabf⟩

def um2 : Mark :=
  ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩

def um3 : Mark :=
  ⟨bs 40 0xbfbfeaabaa, bs 44 0xbfbfeaababf, bs 42 0x2feffaafeaa, bs 46 0x2feffaafeabf⟩

def uj0 : List Bool :=
  bs 16 0xaaff

def uj1 : List Bool :=
  bs 34 0x2abfefeff

def uj2 : List Bool :=
  bs 24 0xaaaeff

def uj3 : List Bool :=
  bs 26 0x2feaeff

def uj4 : List Bool :=
  bs 28 0xbfbfaff

def uj5 : List Bool :=
  bs 36 0xbfbfefeff

def uj6 : List Bool :=
  bs 18 0x2feff

def uj7 : List Bool :=
  bs 50 0x2aababbfefeff

def uj8 : List Bool :=
  bs 26 0x2abfaff

def uj9 : List Bool :=
  bs 48 0xaaaeaeffaaff

/-! The tape -/

/-- The string at the gap, and the packets that take words from the run. -/
def usO : OneC :=
  ⟨bs 97 0xafefeaabbfbfafffbffebaeb, [], 8, bs 99 0x7fabfbfaaaefefebffefffaeb, bs 109 0xfbef8fefff8fefe03ffffbfffff, 4, ⟨bs 117 0xaaaaaaaeaafeffabbfeaabbfebaeb,
    (List.flatten [gs 4, [.ink 3 iu9], gs 5, [.ink 1 iu5], gs 4, [.ink 2 iu2]]), 4, bs 33 0xbfaafeab, (List.flatten [gs 6, [.ink 2 iu10]]), 7⟩⟩

/-- The run. -/
def usN : Nat := 833693195336817917033371102723849
/-- So many rounds use it up. -/
def usR : Nat := 59549513952629851216669364480273
/-- This much of it is left. -/
def usJ : Nat := 0

/-- The string behind the run, without its first three cells. -/
def usG : List Bool := bs 315 0x557fd57fd77f577fdfdfd7fd77f7fd57fdfdff555dff5d7555dff5d757555d57f5fd57ffd57f7f5

/-- What is left when the run is used up: it turns the digit behind it into a stock. -/
def usQ : SlowC :=
  ⟨bs 354 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebabaaaeabfafeabffeabfbfafebfaafeab, (List.flatten [gs 6, [.ink 2 iu10], gs 32, [.lev 17 mu5], gs 8,
    [.ink 2 iu11], gs 8, [.lev 5 mu1], gs 10, [.lev 6 mu1], gs 7, [.go [1] 0, .lev 5 mu1], gs 4, [.go [1] 0, .ink 2 iu12], gs 3, [.ink 1 iu4], gs 20, [.lev 11 mu4, .go []
    0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 iu5], gs 13, [.go [0] 2, .lev 8 mu6], gs 15, [.go [] 1, .lev 9 mu4], gs 4, [.go [] 2], gs 5, [.ink 1
    iu13], gs 5, [.go [] 1, .ink 1 iu14], gs 7, [.ink 1 iu14, .go [] 0, .go [1] 2], gs 8, [.lev 6 mu1, .go [] 0]]), [1], bs 52 0xfffbfbfbfffbf, bs 46 0x1f07ffff07ff, 0,
    bs 46 0x2feaeaafeaeb, [.run [.go [] 0] 12 (bs 50 0x2feaeaafffaeb) 12, .run [.go [] 0] 12 (bs 54 0x2feaffafeffaeb) 12, .run [.go [] 0] 12 (bs 58 0x2feafffefeffaeb) 12,
    .run [.go [] 0, .ink 2 iu5] 12 (bs 40 0xfebfeaabab) 11, .run [.go [] 0] 12 (bs 44 0xfebfeaabfeb) 12, .run [.go [] 0] 12 (bs 48 0xfebfefeabfeb) 12, .run [.go [] 0,
    .ink 1 iu4] 12 (bs 30 0x3ffebfab) 12, .run [.go [] 0] 12 (bs 34 0x3ffebffeb) 12, .run [.go [] 0] 12 (bs 62 0x3faeaaaaefffbfeb) 9, .run [.go [] 0] 12 (bs 66
    0x3faeaabfaeabfbfeb) 12, .run [.go [] 0] 12 (bs 70 0x3faeaabfaebfbfbfeb) 12, .run [.go [] 0, .ink 1 iu5] 12 (bs 50 0x3faefeaabfeab) 12, .run [.go [] 0] 12 (bs 54
    0x3faefeaabfefeb) 12, .run [.go [] 0] 12 (bs 58 0x3faefeabfafeaeb) 12, .run [.go [] 0] 12 (bs 62 0x3faefeabfafffaeb) 12, .run [.go [] 0] 12 (bs 90
    0x3faeaaaaeaeaeabffeffaeb) 9, .run [.go [] 0] 12 (bs 94 0x3faeaaaaeaeaebfaafeffaeb) 12, .run [.go [] 0] 12 (bs 98 0x3faeaaaaeaeaebfafefeffaeb) 12, .run [.go [] 0,
    .ink 2 iu5] 12 (bs 72 0xfebaaaababfffafeab) 12, .run [.go [] 0] 12 (bs 76 0xfebaaaababfffafefeb) 12, .run [.go [] 0] 12 (bs 80 0xfebaaaababffffefeaeb) 12, .run [.go
    [] 0] 12 (bs 84 0xfebaaaababffffefffaeb) 12, .run [.go [] 0] 12 (bs 88 0xfebaaaabbfabfaaaeffaeb) 12, .run [.go [] 0, .ink 2 iu2, .lev 1 mu1] 12 (bs 36 0xfebaaafeb)
    12, .run [.go [] 0] 12 (bs 40 0xfebbfaaaeb) 12, .run [.go [] 0] 12 (bs 44 0xfebbfabfaeb) 12, .run [.go [] 0, .lev 3 mu1] 12 (bs 32 0xbfaabfeb) 10, .run [.go [] 0] 12
    (bs 36 0xbffeabfeb) 12]⟩

/-- The markers of the seven digits, their words (less one), and the inert strings between them. -/

def usM1 : Mark := um0
def usN1 : Nat := 32566140442844449884116058700128

def usM2 : Mark := um0
def usN2 : Nat := 8141535110711112471029014675031

def usM3 : Mark := um1
def usN3 : Nat := 2035383777677778117757253668755

def usM4 : Mark := um2
def usN4 : Nat := 508845944419444529439313417183

def usM5 : Mark := um0
def usN5 : Nat := 127211486104861132359828354287

def usM6 : Mark := um0
def usN6 : Nat := 31802871526215283089957088571

def usM7 : Mark := um3
def usN7 : Nat := 7950717881553820772489272138

def usI1 : List (List Bool × Nat) := []

def usI2 : List (List Bool × Nat) := [(uj0, 1)]

def usI3 : List (List Bool × Nat) := []

def usI4 : List (List Bool × Nat) := [(uj1, 0), (uj2, 1)]

def usI5 : List (List Bool × Nat) := []

def usI6 : List (List Bool × Nat) := [(uj0, 0), (uj3, 1)]

/-- Digit 1 shows 3 when it has become a stock. -/
def usC1 : Cell := uc0

/-- Digit 2 shows 0 when it has become a stock. -/
def usC2 : Cell := uc1

/-- Digit 3 shows 2 when it has become a stock. -/
def usC3 : Cell := uc2

/-- Digit 4 shows 1 when it has become a stock. -/
def usC4 : Cell := uc3

/-- The first repeated word is an inert string. -/
def usI : List Bool := bs 42 0x2feffaaaeff
def usIn : Nat := 795071788155382077248927213

/-- The second one, with the cells in front of it and behind it. -/
def usK : List Seg := [.lit (uL ++ (usI ++ bs 24 0xfebfbf)), .cop (bs 16 0xfeab) 0, .lit (bs 12 0xbfb)]
def usKn : Nat := 405486611959244859396952879313

/-- The digits behind the repeated words. -/
def usMore : List Piece := [.lev um0 0 1221627802500744561692976664857, .ink uj0 2, .ink uj4 0, .lev um0 0 305406950625186140423244166208, .ink uj5 1, .lev um0 3
    76351737656296535105811041546, .ink uj2 0, .ink uj6 0, .ink uj7 0, .ink uj6 1, .ink uj8 0, .lev um0 0 19087934414074133776452760374, .lev um0 1
    4771983603518533444113190092, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 2 1192995900879633361028297515, .lev um0 3 298248975219908340257074377, .ink uj9 0, .ink
    uj6 1, .ink uj8 0, .lev um0 0 74562243804977085064268586, .lev um0 3 18640560951244271266067145, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 0
    4660140237811067816516778, .lev um0 3 1165035059452766954129193, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 0 291258764863191738532290, .lev um0 3
    72814691215797934633071, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 3 18203672803949483658259, .lev um0 3 4550918200987370914563, .ink uj9 0, .ink uj6 1, .ink uj8
    0, .lev um0 1 1137729550246842728632, .lev um0 2 284432387561710682157, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 2 71108096890427670531, .lev um0 3
    17777024222606917631, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 3 4444256055651729399, .lev um0 1 1111064013912932348, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0
    2 277766003478233079, .lev um0 1 69441500869558268, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 2 17360375217389559, .lev um0 1 4340093804347388, .ink uj9 0, .ink
    uj6 1, .ink uj8 0, .lev um0 2 1085023451086839, .lev um0 1 271255862771708, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 2 67813965692919, .lev um0 1 16953491423228,
    .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 2 4238372855799, .lev um0 1 1059593213948, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 2 264898303479, .lev um0 1
    66224575868, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 2 16556143959, .lev um0 1 4139035988, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 2 1034758989, .lev um0 0
    258689746, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 1 64672428, .lev um0 0 16168106, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 1 4042018, .lev um0 3 1010503,
    .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 3 252617, .lev um0 2 63153, .ink uj9 0, .ink uj6 1, .ink uj8 0, .lev um0 0 15780, .lev um0 0 3944, .ink uj9 0, .ink uj6
    1, .ink uj8 0]

/-- The last digit that is needed: its marker and its words. -/
def usLm : Mark := um0
def usLn : Nat := 979

end H60438
