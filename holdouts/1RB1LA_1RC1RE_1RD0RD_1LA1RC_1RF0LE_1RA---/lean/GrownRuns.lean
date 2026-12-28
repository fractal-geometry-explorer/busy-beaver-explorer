import Grown

/-!
# The strings of the old row whose erased run becomes a new stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from Grown.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- The bounds of `new_stock` hold from n = 3000 on, and the last window of the conversion is one of the three kinds of `window`. -/
def GrowC.fine (C : GrowC) : Bool := decide (C.need C.v0 ≤ 4000 ∧ C.need C.v1 ≤ 4000) && [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2)].all (fun x => winOk C.M x.1 x.2)

/-! Markers and inert strings -/

def mg0 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
def mg1 : Mark := ⟨bs 40 0xaaffbfabaa, bs 44 0xaaffbfababf, bs 42 0x2abfefefeaa, bs 46 0x2abfefefeabf⟩
def mg2 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩
def mg3 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩
def mg4 : Mark := ⟨bs 30 0x2aababaa, bs 34 0x2aabababf, bs 32 0xaaaefeaa, bs 36 0xaaaefeabf⟩
def mg5 : Mark := ⟨bs 40 0xaafebfeaaa, bs 44 0xaafebfeaabf, bs 42 0x2abfaffbfaa, bs 46 0x2abfaffbfabf⟩
def mg6 : Mark := ⟨bs 58 0x2feffbfabbfeaaa, bs 62 0x2feffbfabbfeaabf, bs 60 0xbfbfefeaeffbfaa, bs 64 0xbfbfefeaeffbfabf⟩
def mg7 : Mark := ⟨bs 42 0x2feffbfabaa, bs 46 0x2feffbfababf, bs 44 0xbfbfefefeaa, bs 48 0xbfbfefefeabf⟩
def mg8 : Mark := ⟨bs 74 0x2aababbfefefeababaa, bs 78 0x2aababbfefefeabababf, bs 76 0xaaaeaeffbfbfaaefeaa, bs 80 0xaaaeaeffbfbfaaefeabf⟩
def mg9 : Mark := ⟨bs 50 0x2feffbfababaa, bs 54 0x2feffbfabababf, bs 52 0xbfbfefeaefeaa, bs 56 0xbfbfefeaefeabf⟩
def mg10 : Mark := ⟨bs 72 0xbfbfeabfeaabababaa, bs 76 0xbfbfeabfeaababababf, bs 74 0x2feffaaffaaaeaefeaa, bs 78 0x2feffaaffaaaeaefeabf⟩
def mg11 : Mark := ⟨bs 48 0xbfbfeaababaa, bs 52 0xbfbfeaabababf, bs 50 0x2feffaaaefeaa, bs 54 0x2feffaaaefeabf⟩
def mg12 : Mark := ⟨bs 74 0x2abfefeffaafebfeaaa, bs 78 0x2abfefeffaafebfeaabf, bs 76 0xaaffbfbfeabfaffbfaa, bs 80 0xaaffbfbfeabfaffbfabf⟩
def mg13 : Mark := ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩
def mg14 : Mark := ⟨bs 48 0xaafeabbfeaaa, bs 52 0xaafeabbfeaabf, bs 50 0x2abfaaeffbfaa, bs 54 0x2abfaaeffbfabf⟩
def mg15 : Mark := ⟨bs 64 0xbfbfeabfeaababaa, bs 68 0xbfbfeabfeaabababf, bs 66 0x2feffaaffaaaefeaa, bs 70 0x2feffaaffaaaefeabf⟩
def mg16 : Mark := ⟨bs 64 0xaaaeaeffaafeabaa, bs 68 0xaaaeaeffaafeababf, bs 66 0x2aababbfeabfafeaa, bs 70 0x2aababbfeabfafeabf⟩
def mg17 : Mark := ⟨bs 50 0x2feffbfbfeaaa, bs 54 0x2feffbfbfeaabf, bs 52 0xbfbfefeffbfaa, bs 56 0xbfbfefeffbfabf⟩
def mg18 : Mark := ⟨bs 46 0x2aababbfeaaa, bs 50 0x2aababbfeaabf, bs 48 0xaaaeaeffbfaa, bs 52 0xaaaeaeffbfabf⟩
def mg19 : Mark := ⟨bs 38 0x2aabbfeaaa, bs 42 0x2aabbfeaabf, bs 40 0xaaaeffbfaa, bs 44 0xaaaeffbfabf⟩
def mg20 : Mark := ⟨bs 58 0x2fefebfeabfeaaa, bs 62 0x2fefebfeabfeaabf, bs 60 0xbfbfaffaaffbfaa, bs 64 0xbfbfaffaaffbfabf⟩
def mg21 : Mark := ⟨bs 40 0xbfbfeaabaa, bs 44 0xbfbfeaababf, bs 42 0x2feffaafeaa, bs 46 0x2feffaafeabf⟩
def mg22 : Mark := ⟨bs 40 0xaaaefeabaa, bs 44 0xaaaefeababf, bs 42 0x2aabbfafeaa, bs 46 0x2aabbfafeabf⟩
def mg23 : Mark := ⟨bs 42 0x2fefebfeaaa, bs 46 0x2fefebfeaabf, bs 44 0xbfbfaffbfaa, bs 48 0xbfbfaffbfabf⟩
def mg24 : Mark := ⟨bs 66 0x2abfefeaefebfeaaa, bs 70 0x2abfefeaefebfeaabf, bs 68 0xaaffbfabbfaffbfaa, bs 72 0xaaffbfabbfaffbfabf⟩
def ig0 : List Bool := bs 76 0xbfbfeabfefeffaaaeff
def ig1 : List Bool := bs 54 0x2feaeffbfbfaff
def ig2 : List Bool := bs 44 0xbfbfeabfaff
def ig3 : List Bool := bs 26 0x2feaeff
def ig4 : List Bool := bs 60 0xaaffbfbfefeaeff
def ig5 : List Bool := bs 34 0x2abfaaeff
def ig6 : List Bool := bs 28 0xbfbfaff
def ig7 : List Bool := bs 16 0xaaff
def ig8 : List Bool := bs 18 0x2feff
def ig9 : List Bool := bs 52 0xaaffbfabbfaff
def ig10 : List Bool := bs 50 0x2abfaffaaaeff
def ig11 : List Bool := bs 34 0x2abfefeff
def ig12 : List Bool := bs 32 0xaaffaaff
def ig13 : List Bool := bs 24 0xaaaeff
def ig14 : List Bool := bs 26 0x2abfaff
def ig15 : List Bool := bs 34 0x2feffaaff
def ig16 : List Bool := bs 58 0x2abfefeffaaaeff
def ig17 : List Bool := bs 36 0xbfbfefeff
def ig18 : List Bool := bs 52 0xbfbfeabfefeff
def ig19 : List Bool := bs 34 0x2feaeaeff
def ig20 : List Bool := bs 50 0x2abfefeffaaff
def ig21 : List Bool := bs 32 0xaaaeaeff
def ig22 : List Bool := bs 66 0x2abfefeaeffaaaeff
def ig23 : List Bool := bs 46 0x2fefebfefeff
def ig24 : List Bool := bs 52 0xbfbfefeaeaeff
def ig25 : List Bool := bs 42 0x2abfaffaaff
def ig26 : List Bool := bs 58 0x2aabbfeabfefeff
def ig27 : List Bool := bs 60 0xaafebfefeaeaeff
def ig28 : List Bool := bs 44 0xbfbfefeaeff
def ig29 : List Bool := bs 58 0x2abfaffaaffaaff
def ig30 : List Bool := bs 44 0xaafebfefeff
def ig31 : List Bool := bs 70 0x2feffbfbfefeaeaeff
def ig32 : List Bool := bs 60 0xbfbfeaabbfaaeff
def ig33 : List Bool := bs 58 0x2abfeabfefeaeff
def ig34 : List Bool := bs 86 0x2abfefeffbfbfeabfaaeff
def ig35 : List Bool := bs 78 0x2abfafeababbfefeaeff
def ig36 : List Bool := bs 68 0xaaffbfbfeabfefeff
def ig37 : List Bool := bs 136 0xbfbfeabfefeffaafebfeabfefeffaaaeff
def ig38 : List Bool := bs 146 0x2abfefeffbfbfaaeaeffaafebfefeffaaaeff
def ig39 : List Bool := bs 58 0x2abfeabfaaeaeff
def ig40 : List Bool := bs 50 0x2feffaaffaaff
def ig41 : List Bool := bs 104 0xbfbfefefeababbfefeffaaaeff
def ig42 : List Bool := bs 42 0x2abfaaeaeff
def ig43 : List Bool := bs 96 0xbfbfefeffbfbfefeffaaaeff
def ig44 : List Bool := bs 52 0xbfbfefeffaaff

/-! From the right end of a new stock to the slow rounds -/

def lg0 : List LOp := [
  .run [.go [] 0] 12 (bs 48 0xaaafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaebaebaeb) 12,
  .run [.go [] 0, .lev 7 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg1 : List LOp := [
  .run [.go [] 0] 12 (bs 30 0x2aabfaeb) 12,
  .run [.go [] 0] 12 (bs 34 0x2feaabaeb) 12,
  .run [.go [] 0] 12 (bs 38 0x2feafebaeb) 12,
  .run [.go [] 0, .lev 4 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg2 : List LOp := [
  .run [.go [] 0, .ink 2 ig3] 12 (bs 80 0xbfabafefeabbfebaafeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfabfefefeabbfebaaaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfabfefefeabbfebabfaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbfabfefefeabbfffaaabaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfabfefefeabbfffaafebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xfebaabfafeaefeaebabaaaebaeb) 11,
  .run [.go [] 0] 12 (bs 112 0xfebaabfafeaefeaebababfaebaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xfebaabfafeaefeaebbfaaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xfebaabfafeaefeaebbfaafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xfebaabfafffaeaaaffabaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 128 0xfebaabfafffaeaaaffababfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 132 0xfebaabfafffaeaaaffbfaaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 136 0xfebaabfafffaeaaaffbfaafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 140 0xfebaabfafffaeaafebfabaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 144 0xfebaabfafffaeaafebfababfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 148 0xfebaabfafffaeaafebfbfaaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xfebaabfafffaeaafebfbfaafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 156 0xfebaabfafffaeaafffbfabaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 160 0xfebaabfafffaeaafffbfababfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 164 0xfebaabfafffaeaafffbfbfaaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xfebaabfafffaeaafffbfbfaafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 172 0xfebaabfafffaffafeffbfabaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 176 0xfebaabfafffaffafeffbfababfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 180 0xfebaabfafffaffafeffbfbfaaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 184 0xfebaabfafffaffafeffbfbfaafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 188 0xfebaabfafffafffefeffbfabaaaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 192 0xfebaabfafffafffefeffbfababfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 196 0xfebaabfafffafffefeffbfbfaaabaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 200 0xfebaabfafffafffefeffbfbfaafebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 16 mg7] 12 (bs 82 0x2feafffafeaaaeaaaabab) 10,
  .run [.go [] 0] 12 (bs 86 0x2feafffafeaaaeaaaabfeb) 12,
  .run [.go [] 0] 12 (bs 90 0x2feafffafeaaaeaafeabfeb) 12,
  .run [.go [] 0, .ink 1 ig7] 12 (bs 72 0xbfabffebfaaabfeaab) 12,
  .run [.go [] 0] 12 (bs 76 0xbfabffebfaaabfeafeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbfabffebfaabfaaaaaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfabffebfaabfaaabfaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfabffebfaabfafeaabaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbfabffebfaabfafeafebaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfabffebfaabffeaaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 100 0xbfabffebfaabffeaabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfabffebfaabffefeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbfabffebfaabffefeafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xbfabffebffebfbfeaaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xbfabffebffebfbfeaabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xbfabffebffebfbfefeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xbfabffebffebfbfefeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 128 0xbfabffebffffbfbfeaaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 132 0xbfabffebffffbfbfeaabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 136 0xbfabffebffffbfbfefeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 140 0xbfabffebffffbfbfefeafebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 10 mg2] 12 (bs 60 0xfebfeabfaafebab) 11,
  .run [.go [] 0] 12 (bs 64 0xfebfeabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ig14] 12 (bs 52 0xbfabfaabfeaab) 10,
  .run [.go [] 0] 12 (bs 56 0xbfabfaabfeafeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfabfaaaaaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfabfaaabfaeb) 12,
  .run [.go [] 0] 12 (bs 68 0xbfabfabfafeaabaeb) 12,
  .run [.go [] 0] 12 (bs 72 0xbfabfabfafeafebaeb) 12,
  .run [.go [] 0] 12 (bs 76 0xbfabfabffeaaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbfabfabffeaabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfabfabffefeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfabfabffefeafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbfbfaabfbfeaaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfbfaabfbfeaabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 100 0xbfbfaabfbfefeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfbfaabfbfefeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbfbfabfbfbfeaaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xbfbfabfbfbfeaabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xbfbfabfbfbfefeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xbfbfabfbfbfefeafebaebaebaebaeb) 12,
  .far 0 (bs 113 0xfbefbefbefbefbffff80ffeffffe) [0] (bs 112 0xaaaabbfbfeaaaaebaebaebaebaeb),
  .run [.go [] 0] 12 (bs 116 0xaaaabbfbfeaabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xaaaabbfbfefeaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xaaaabbfbfefeafebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 12 mg2] 12 (bs 24 0xaaafeb) 12,
  .run [.go [] 0] 12 (bs 28 0xbfaaaeb) 12,
  .run [.go [] 0] 12 (bs 32 0xbfabfaeb) 12,
  .run [.go [] 0, .lev 3 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg3 : List LOp := [
  .run [.go [] 0] 12 (bs 104 0xfebbfefefeabababfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xfebbfefefeabbfaaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfebbfefefeabbfaafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 140 0xfebaaaababbfefefeababaaaebaebaebaeb) 9,
  .run [.go [] 0] 12 (bs 144 0xfebaaaababbfefefeabababfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 148 0xfebaaaababbfefefeabbfaaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xfebaaaababbfefefeabbfaafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 156 0xfebafeaababbfefefeababaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 160 0xfebafeaababbfefefeabababfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 164 0xfebafeaababbfefefeabbfaaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xfebafeaababbfefefeabbfaafebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 12 mg8] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ig14] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mg0, .lev 1 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg4 : List LOp := [
  .run [.go [] 0, .ink 1 ig20] 12 (bs 20 0xbffeb) 12,
  .far 0 (bs 13 0xf80) [2] (bs 28 0xfebbfeb),
  .run [.go [] 0] 12 (bs 56 0xfebaaaababbfeb) 9,
  .run [.go [] 0] 12 (bs 60 0xfebafeaababbfeb) 12,
  .run [.go [] 0, .ink 1 ig21] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ig14] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mg0, .lev 1 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg5 : List LOp := [
  .run [.go [] 0, .ink 2 ig3] 12 (bs 62 0x2feabbfabaefefeb) 12,
  .run [.go [] 0] 12 (bs 66 0x2feabbffebaefeaeb) 12,
  .run [.go [] 0] 12 (bs 70 0x2feabbffebaefffaeb) 12,
  .far 0 (bs 63 0x3ef80fe03e03f83e) [2] (bs 78 0x3faefeaebfeabfeffaeb),
  .run [.go [] 0] 12 (bs 82 0x3faefeaebfebfafeffaeb) 12,
  .run [.go [] 0] 12 (bs 86 0x3faefeaebfebffefeffaeb) 12,
  .run [.go [] 0] 12 (bs 90 0x3faeffffffabfbfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 94 0x3faeffffffbfbfbfefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig17] 12 (bs 66 0x2feaaffaeaaaabfab) 10,
  .run [.go [] 0] 12 (bs 70 0x2feaaffaeaaaabffeb) 12,
  .run [.go [] 0] 12 (bs 74 0x2feaaffaeaafebfbfeb) 12,
  .run [.go [] 0] 12 (bs 78 0x2feaaffaeaafffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 82 0x2feaaffaffafeffbfbfeb) 12,
  .run [.go [] 0] 12 (bs 86 0x2feaaffafffefeffbfbfeb) 12,
  .run [.go [] 0, .ink 1 ig17] 12 (bs 48 0xbffffaaaabab) 12,
  .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12,
  .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb),
  .run [.go [] 0, .ink 1 ig7] 12 (bs 62 0x2fffaaffaeaeafeb) 12,
  .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12,
  .run [.go [] 0] 12 (bs 70 0x2fffaaffaefeabfaeb) 12,
  .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb),
  .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12,
  .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaeaaaeaefeaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaeaaaeaefeabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaeaefeaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 130 0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaeaeaeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaeaeaeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffaaaeaefeaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 146 0x3faeabfafeaaffaaaeaefeabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaeaeaeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaeaeaeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffaaaeaefeaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 162 0x3faeabfafffaaffaaaeaefeabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaeaeaeaabaebaebaebaebaeb) 10,
  .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaeaeaeafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffaaaeaefeaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 194 0x2feaaffaeabffeffaaffaaaeaefeabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaeaeaeaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaeaeaeafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffaaaeaefeaaaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 210 0x2feaaffaebfaafeffaaffaaaeaefeabfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaeaeaeaabaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaeaeaeafebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 222 0x2feaaffaebfafefeffaaffaaaeaefeaaaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 226 0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 17 mg10] 12 (bs 56 0xbffeabfffafeab) 12]
def lg6 : List LOp := [
  .run [.go [] 0] 12 (bs 148 0xfebaaaabfebaaabbffeffaaaeaeafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xfebaaaabfebaaabbffeffaaaefeaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 156 0xfebaaaabfebaaabbffeffaaaefeabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 160 0xfebaaaabfebaafebaafeffaaaeaeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 164 0xfebaaaabfebaafebaafeffaaaeaeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xfebaaaabfebaafebaafeffaaaefeaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 172 0xfebaaaabfebaafebaafeffaaaefeabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 176 0xfebaaaabfebaafebafefeffaaaeaeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 180 0xfebaaaabfebaafebafefeffaaaeaeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 184 0xfebaaaabfebaafebafefeffaaaefeaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 188 0xfebaaaabfebaafebafefeffaaaefeabfaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 11 mg11] 12 (bs 78 0x3faeabfaaffaeaabfeab) 12,
  .run [.go [] 0] 12 (bs 82 0x3faeabfaaffaeaabfefeb) 12,
  .run [.go [] 0] 12 (bs 86 0x3faeabfaaffaeabfafeaeb) 12,
  .run [.go [] 0] 12 (bs 90 0x3faeabfaaffaeabfafffaeb) 12,
  .run [.go [] 0] 12 (bs 110 0x2feaaffaeaabaaffaeabffeffaeb) 10,
  .run [.go [] 0] 12 (bs 114 0x2feaaffaeaabaaffaebfaafeffaeb) 12,
  .run [.go [] 0] 12 (bs 118 0x2feaaffaeaabaaffaebfafefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 92 0xbfaabfebabfaeabfffafeab) 12,
  .run [.go [] 0] 12 (bs 96 0xbfaabfebabfaeabfffafefeb) 12,
  .run [.go [] 0] 12 (bs 100 0xbfaabfebabfaeabffffefeaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfaabfebabfaeabffffefffaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbfaabfebabfaebfabfaaaeffaeb) 12,
  .run [.go [] 0, .ink 2 ig13] 12 (bs 76 0xbfaabfebabfaffaaaab) 12,
  .run [.go [] 0] 12 (bs 80 0xbfaabfebabfaffaaafeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfaabfebabfaffbfaaaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfaabfebabfaffbfabfaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbfaabfffaabfaffaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfaabfffaabfaffaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 100 0xbfaabfffaabfaffbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfaabfffaabfaffbfabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbfaabffffeabfaffaaaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xbfaabffffeabfaffaaafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xbfaabffffeabfaffbfaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xbfaabffffeabfaffbfabfaebaebaeb) 12,
  .far 0 (bs 113 0xfbefbefbeffffe03efff80fe0f80) [4] (bs 144 0xbfaabfebaafebbfeabfaffaaaabaebaebaeb),
  .run [.go [] 0] 12 (bs 148 0xbfaabfebaafebbfeabfaffaaafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xbfaabfebaafebbfeabfaffbfaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 156 0xbfaabfebaafebbfeabfaffbfabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 160 0xbffeabfebafeffbfeabfaffaaaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 164 0xbffeabfebafeffbfeabfaffaaafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xbffeabfebafeffbfeabfaffbfaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 172 0xbffeabfebafeffbfeabfaffbfabfaebaebaebaebaeb) 12,
  .far 0 (bs 165 0xfbefbefbefbefbeffffe03efff80fff83ef8fff80) [2] (bs 180 0xfebbfeabfffaaebfbfeabfaffaaaabaebaebaebaebaeb),
  .run [.go [] 0] 12 (bs 184 0xfebbfeabfffaaebfbfeabfaffaaafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 188 0xfebbfeabfffaaebfbfeabfaffbfaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 192 0xfebbfeabfffaaebfbfeabfaffbfabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 196 0xfebbfeabfffaaffbfbfeabfaffaaaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 200 0xfebbfeabfffaaffbfbfeabfaffaaafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 204 0xfebbfeabfffaaffbfbfeabfaffbfaaaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 208 0xfebbfeabfffaaffbfbfeabfaffbfabfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 15 mg12] 12 (bs 72 0xfebafeaabfebaaabab) 9,
  .run [.go [] 0] 12 (bs 76 0xfebafeaabfebaaabfeb) 12,
  .run [.go [] 0] 12 (bs 80 0xfebafeaabfebafeabfeb) 12,
  .run [.go [] 0, .ink 1 ig7] 12 (bs 62 0x3faebfbfaafffeab) 12,
  .run [.go [] 0] 12 (bs 66 0x3faebfbfaafffefeb) 12,
  .run [.go [] 0] 12 (bs 70 0x3faebfbfafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 74 0x3faebfbfafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 78 0x3faebfbfafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 82 0x3faebfbfaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 72 0xbfabfabffefeaeffab) 10,
  .run [.go [] 0] 12 (bs 76 0xbfabfabffefeaefffeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbfbffeafffaaeffaeaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfbffeafffaaeffaffaeb) 12,
  .far 0 (bs 77 0xfbe03e3f83e03fffffe) [0] (bs 76 0xabfaaaeabfaeaaffaeb),
  .run [.go [] 0, .ink 2 ig25] 12 (bs 18 0x3eaab) 13,
  .run [.go [] 0] 12 (bs 22 0x3eafeb) 12,
  .run [.go [] 0] 12 (bs 34 0x2feaaaaeb) 11,
  .run [.go [] 0] 12 (bs 38 0x2feaabfaeb) 12,
  .run [.go [] 0] 12 (bs 42 0x2fefeaabaeb) 12,
  .run [.go [] 0] 12 (bs 46 0x2fefeafebaeb) 12,
  .far 0 (bs 39 0x3efbeffffe) [0] (bs 38 0x2aaaaebaeb),
  .run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafebaebaeb) 12,
  .run [.go [] 0, .lev 6 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg7 : List LOp := [
  .run [.go [] 0, .ink 1 ig27] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg8 : List LOp := [
  .run [.go [] 0] 12 (bs 48 0xbfaaffbfbfeb) 12,
  .far 0 (bs 41 0xf80ffe3ffe) [0] (bs 40 0xaaffbfbfeb),
  .run [.go [] 0, .ink 1 ig11] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg9 : List LOp := [
  .run [.go [] 0] 12 (bs 104 0xfeaabafeffbfbfeabfaaeffaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xfeaabfefeffbfbfeabfaaeffaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfefeabfefeffbfbfeabfaaeffaeb) 12,
  .run [.go [] 0, .ink 2 ig34] 12 (bs 26 0x2febfab) 11,
  .run [.go [] 0] 12 (bs 30 0x2febffeb) 12,
  .far 0 (bs 23 0x3e003e) [1] (bs 30 0x2fffbfeb),
  .run [.go [] 0] 12 (bs 42 0x3faeabfbfeb) 11,
  .run [.go [] 0] 12 (bs 46 0x3faebfbfbfeb) 12,
  .run [.go [] 0, .ink 1 ig8] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ig14] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mg0, .lev 1 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg10 : List LOp := [
  .run [.go [] 0, .ink 2 ig28] 12 (bs 78 0x2feaafffeaaaeaafefeb) 12,
  .run [.go [] 0] 12 (bs 82 0x2feaafffeaaaeafefeaeb) 12,
  .run [.go [] 0] 12 (bs 86 0x2feaafffeaaaeafefffaeb) 12,
  .run [.go [] 0, .ink 2 ig3] 12 (bs 52 0xbfaabfffaafeb) 12,
  .far 0 (bs 45 0xfbffefe0f80) [4] (bs 76 0xbfaabfebaaababaaaeb),
  .run [.go [] 0] 12 (bs 80 0xbfaabfebaaabababfaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaabbfaaabaeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfaabfebaaabbfaafebaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbfaabfebfeaababaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfaabfebfeaabababfaebaeb) 12,
  .run [.go [] 0] 12 (bs 100 0xbfaabfebfeaabbfaaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfaabfebfeaabbfaafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbffebfaabfeaababaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xbffebfaabfeaabababfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xbffebfaabfeaabbfaaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xbffebfaabfeaabbfaafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xbffebffeabfeaababaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 128 0xbffebffeabfeaabababfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 132 0xbffebffeabfeaabbfaaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 136 0xbffebffeabfeaabbfaafebaebaebaebaeb) 12,
  .far 0 (bs 129 0xfbefbefbefbefbffefefff8fff800f80) [4] (bs 160 0xbfaabfebabfbfeabfeaababaaaebaebaebaebaeb),
  .run [.go [] 0] 12 (bs 164 0xbfaabfebabfbfeabfeaabababfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xbfaabfebabfbfeabfeaabbfaaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 172 0xbfaabfebabfbfeabfeaabbfaafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 176 0xbfaabfebbfbfbfeabfeaababaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 180 0xbfaabfebbfbfbfeabfeaabababfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 184 0xbfaabfebbfbfbfeabfeaabbfaaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 188 0xbfaabfebbfbfbfeabfeaabbfaafebaebaebaebaebaebaeb) 12,
  .far 0 (bs 181 0xfbefbefbefbefbefbefbffefefff8fff80ffefefe0f80) [4] (bs 212 0xbfaabfebaaabababbfbfeabfeaababaaaebaebaebaebaebaebaeb),
  .run [.go [] 0] 12 (bs 216 0xbfaabfebaaabababbfbfeabfeaabababfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 220 0xbfaabfebaaabababbfbfeabfeaabbfaaabaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 224 0xbfaabfebaaabababbfbfeabfeaabbfaafebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 16 mg15] 12 (bs 68 0xbfaabfebaaababfeb) 12,
  .run [.go [] 0] 12 (bs 72 0xbfaabfebaabfaabfeb) 12,
  .run [.go [] 0] 12 (bs 76 0xbfaabfebaabffeabfeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbfaabfebfebfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfaabfebfffbfbfeabfeb) 12,
  .run [.go [] 0, .ink 1 ig15] 12 (bs 48 0xbffffaaaabab) 12,
  .run [.go [] 0] 12 (bs 52 0xbffffaaaabfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbffffaafeabfeb) 12,
  .far 0 (bs 49 0xf8fffbffe000) [4] (bs 80 0xbffeabfebabaaaeabfeb),
  .run [.go [] 0, .ink 1 ig7] 12 (bs 62 0x2fffaaffaeaeafeb) 12,
  .run [.go [] 0] 12 (bs 66 0x2fffaaffaefeaaaeb) 12,
  .run [.go [] 0] 12 (bs 70 0x2fffaaffaefeabfaeb) 12,
  .far 0 (bs 63 0x3efbffefe00fff80) [5] (bs 102 0x3faeaaaaffaeaaaeaeaeaabaeb),
  .run [.go [] 0] 12 (bs 106 0x3faeaaaaffaeaaaeaeaeafebaeb) 12,
  .run [.go [] 0] 12 (bs 110 0x3faeaaaaffaeaaaeaefeaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 114 0x3faeaaaaffaeaaaeaefeabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 118 0x3faeaaaaffaffaaaeaeaeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaffaffaaaeaeaeafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 126 0x3faeaaaaffaffaaaeaefeaaaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 130 0x3faeaaaaffaffaaaeaefeabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 134 0x3faeabfafeaaffaaaeaeaeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 138 0x3faeabfafeaaffaaaeaeaeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 142 0x3faeabfafeaaffaaaeaefeaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 146 0x3faeabfafeaaffaaaeaefeabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 150 0x3faeabfafffaaffaaaeaeaeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 154 0x3faeabfafffaaffaaaeaeaeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 158 0x3faeabfafffaaffaaaeaefeaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 162 0x3faeabfafffaaffaaaeaefeabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 182 0x2feaaffaeabffeffaaffaaaeaeaeaabaebaebaebaebaeb) 10,
  .run [.go [] 0] 12 (bs 186 0x2feaaffaeabffeffaaffaaaeaeaeafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 190 0x2feaaffaeabffeffaaffaaaeaefeaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 194 0x2feaaffaeabffeffaaffaaaeaefeabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 198 0x2feaaffaebfaafeffaaffaaaeaeaeaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 202 0x2feaaffaebfaafeffaaffaaaeaeaeafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 206 0x2feaaffaebfaafeffaaffaaaeaefeaaaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 210 0x2feaaffaebfaafeffaaffaaaeaefeabfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 214 0x2feaaffaebfafefeffaaffaaaeaeaeaabaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 218 0x2feaaffaebfafefeffaaffaaaeaeaeafebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 222 0x2feaaffaebfafefeffaaffaaaeaefeaaaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 226 0x2feaaffaebfafefeffaaffaaaeaefeabfaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 17 mg10] 12 (bs 56 0xbffeabfffafeab) 12]
def lg11 : List LOp := [
  .run [.go [] 0] 12 (bs 82 0x3faeffaafeababfaebaeb) 12,
  .run [.go [] 0] 12 (bs 86 0x3faeffaafebfaaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 90 0x3faeffaafebfaafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 118 0x3faeaaaaeaeffaafeabaaaebaebaeb) 9,
  .run [.go [] 0] 12 (bs 122 0x3faeaaaaeaeffaafeababfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 126 0x3faeaaaaeaeffaafebfaaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 130 0x3faeaaaaeaeffaafebfaafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 134 0x3faebfaaaeaeffaafeabaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 138 0x3faebfaaaeaeffaafeababfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 142 0x3faebfaaaeaeffaafebfaaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 146 0x3faebfaaaeaeffaafebfaafebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 10 mg16] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ig14] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mg0, .lev 1 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg12 : List LOp := [
  .run [.go [] 0] 12 (bs 76 0xfebbfeaabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 80 0xfebbfefeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xfebbfefeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfebaaaababbfeaaaaebaebaebaeb) 9,
  .run [.go [] 0] 12 (bs 116 0xfebaaaababbfeaabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xfebaaaababbfefeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xfebaaaababbfefeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 128 0xfebafeaababbfeaaaaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 132 0xfebafeaababbfeaabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 136 0xfebafeaababbfefeaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 140 0xfebafeaababbfefeafebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 12 mg18] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ig14] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mg0, .lev 1 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg13 : List LOp := [
  .run [.go [] 0, .ink 1 ig1] 12 (bs 122 0x3faeaaaaffaeabfaeffabaabffebfeb) 12,
  .run [.go [] 0] 12 (bs 126 0x3faeabfaaffaeaabaeaabfaaabaabfeb) 12,
  .run [.go [] 0] 12 (bs 130 0x3faeabfaaffaeaabaeaabfaaabfeabfeb) 12,
  .run [.go [] 0] 12 (bs 134 0x3faeabfaaffaeaabaeaabfafeabfeabfeb) 12,
  .run [.go [] 0, .ink 1 ig12] 12 (bs 100 0xfebaafeabfebaaaebbfaafeab) 12,
  .run [.go [] 0] 12 (bs 104 0xfebaafeabfebaaaebbfaafefeb) 12,
  .run [.go [] 0] 12 (bs 108 0xfebaafeabfebaaaebbfafefeaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfebaafeabfebaaaebbfafefffaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xfebaafeabfebabfaebaafeaeffaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xfebaafeabfebabfaebafefeaeffaeb) 12,
  .run [.go [] 0, .ink 2 ig3] 12 (bs 86 0x3faeabfaafffeaaaebfeab) 12,
  .run [.go [] 0] 12 (bs 90 0x3faeabfaafffeaaaebfefeb) 12,
  .run [.go [] 0] 12 (bs 94 0x3faeabfaafffeaaaffafeaeb) 12,
  .run [.go [] 0] 12 (bs 98 0x3faeabfaafffeaaaffafffaeb) 12,
  .run [.go [] 0] 12 (bs 102 0x3faeabfaafffebfafeafeffaeb) 12,
  .run [.go [] 0] 12 (bs 106 0x3faeabfaafffebfafefefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 80 0xfebaafeabfffafffbfab) 12,
  .run [.go [] 0] 12 (bs 84 0xfebaafeabfffafffbffeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfaabfebabffefebbfeaabbfeb) 10,
  .far 0 (bs 97 0xf8fefff8fe3fbffefefe0f80) [4] (bs 128 0xbfaabfebaaabababaaaeffbfeaabbfeb),
  .run [.go [] 0] 12 (bs 132 0xbfaabfebaaababababfaebfbfeaabbfeb) 12,
  .run [.go [] 0] 12 (bs 136 0xbfaabfebaaababababfaffbfbfeaabbfeb) 12,
  .run [.go [] 0] 12 (bs 140 0xbfaabfebaaababbfaabfaffbfbfeaabbfeb) 12,
  .run [.go [] 0] 12 (bs 144 0xbfaabfebaaababbffeabfaffbfbfeaabbfeb) 12,
  .run [.go [] 0] 12 (bs 148 0xbfaabfebfeaabfebbfeabfaffbfbfeaabbfeb) 12,
  .run [.go [] 0] 12 (bs 152 0xbfaabfffafefeababbfeabfaffbfbfeaabbfeb) 12,
  .run [.go [] 0] 12 (bs 156 0xbfaabffffefefeababbfeabfaffbfbfeaabbfeb) 12,
  .far 0 (bs 149 0xf8fefff80ffe03efff8fefe0f83ff80fe0f80) [4] (bs 180 0xbfaabfebaafebbfefefeababbfeabfaffbfbfeaabbfeb),
  .run [.go [] 0] 12 (bs 184 0xbffeabfebafeffbfefefeababbfeabfaffbfbfeaabbfeb) 12,
  .far 0 (bs 177 0xf8fefff80ffe03efff8fefe0f83ff80fff83ef8fff80) [2] (bs 192 0xfebbfeabfffaaebfbfefefeababbfeabfaffbfbfeaabbfeb),
  .run [.go [] 0] 12 (bs 196 0xfebbfeabfffaaffbfbfefefeababbfeabfaffbfbfeaabbfeb) 12,
  .run [.go [] 0, .ink 1 ig38] 12 (bs 72 0xfebafeaabfebaaabab) 9,
  .run [.go [] 0] 12 (bs 76 0xfebafeaabfebaaabfeb) 12,
  .run [.go [] 0] 12 (bs 80 0xfebafeaabfebafeabfeb) 12,
  .run [.go [] 0, .ink 1 ig7] 12 (bs 62 0x3faebfbfaafffeab) 12,
  .run [.go [] 0] 12 (bs 66 0x3faebfbfaafffefeb) 12,
  .run [.go [] 0] 12 (bs 70 0x3faebfbfafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 74 0x3faebfbfafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 78 0x3faebfbfafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 82 0x3faebfbfaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 72 0xbfabfabffefeaeffab) 10,
  .run [.go [] 0] 12 (bs 76 0xbfabfabffefeaefffeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbfbffeafffaaeffaeaeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfbffeafffaaeffaffaeb) 12,
  .far 0 (bs 77 0xfbe03e3f83e03fffffe) [0] (bs 76 0xabfaaaeabfaeaaffaeb),
  .run [.go [] 0, .ink 2 ig25] 12 (bs 18 0x3eaab) 13,
  .run [.go [] 0] 12 (bs 22 0x3eafeb) 12,
  .run [.go [] 0] 12 (bs 34 0x2feaaaaeb) 11,
  .run [.go [] 0] 12 (bs 38 0x2feaabfaeb) 12,
  .run [.go [] 0] 12 (bs 42 0x2fefeaabaeb) 12,
  .run [.go [] 0] 12 (bs 46 0x2fefeafebaeb) 12,
  .far 0 (bs 39 0x3efbeffffe) [0] (bs 38 0x2aaaaebaeb),
  .run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafebaebaeb) 12,
  .run [.go [] 0, .lev 6 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg14 : List LOp := [
  .run [.go [] 0] 12 (bs 42 0x2aabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 46 0x2feaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafebaebaeb) 12,
  .run [.go [] 0, .lev 6 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg15 : List LOp := [
  .run [.go [] 0, .ink 1 ig8] 12 (bs 22 0x2fefeb) 12,
  .run [.go [] 0] 12 (bs 34 0x3faefeaeb) 11,
  .run [.go [] 0] 12 (bs 38 0x3faefffaeb) 12,
  .run [.go [] 0] 12 (bs 66 0x3faeaaaaffaeffaeb) 9,
  .run [.go [] 0, .ink 2 ig42] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg16 : List LOp := [
  .run [.go [] 0] 12 (bs 92 0xaaaeaabfebbfaaeffabfaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xaaaeaabfebbfbfaeaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 100 0xaaaeaabfebbfbfaeaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xaaaeaabfebbfbfaebfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xaaaeaabfebbfbfaebfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mg23] 12 (bs 40 0xaaaeaabfeb) 12,
  .run [.go [] 0] 12 (bs 44 0xaaaefeabfeb) 12,
  .run [.go [] 0, .ink 1 ig7] 12 (bs 34 0x3faeaabab) 11,
  .run [.go [] 0] 12 (bs 38 0x3faeaabfeb) 12,
  .run [.go [] 0] 12 (bs 42 0x3faefeabfeb) 12,
  .run [.go [] 0, .ink 1 ig7] 12 (bs 48 0xfebaaaababab) 9,
  .run [.go [] 0] 12 (bs 52 0xfebaaaababfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfebaaabfaabfeb) 12,
  .run [.go [] 0] 12 (bs 60 0xfebaaabffeabfeb) 12,
  .run [.go [] 0] 12 (bs 64 0xfebafebfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 68 0xfebafffbfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfaabffffeffbfbfeabfeb) 10,
  .run [.go [] 0] 12 (bs 92 0xbfabfaaaafeffbfbfeabfeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfabfaaafefeffbfbfeabfeb) 12,
  .run [.go [] 0, .ink 1 ig44] 12 (bs 42 0x2feafefeaab) 12,
  .run [.go [] 0] 12 (bs 46 0x2feafefeafeb) 12,
  .run [.go [] 0, .lev 2 mg0, .lev 1 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]
def lg17 : List LOp := [
  .run [.go [] 0] 12 (bs 186 0x2abfabaaabaaaebfabbfaffaaafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 190 0x2abfabaaabaaaebfabbfaffbfaaaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 194 0x2abfabaaabaaaebfabbfaffbfabfaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 198 0x2abfabaaabaaaffbfabbfaffaaaabaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 202 0x2abfabaaabaaaffbfabbfaffaaafebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 206 0x2abfabaaabaaaffbfabbfaffbfaaaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 210 0x2abfabaaabaaaffbfabbfaffbfabfaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 214 0x2abfabaaabbfaaffbfabbfaffaaaabaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 218 0x2abfabaaabbfaaffbfabbfaffaaafebaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 222 0x2abfabaaabbfaaffbfabbfaffbfaaaebaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 226 0x2abfabaaabbfaaffbfabbfaffbfabfaebaebaebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 19 mg24] 12 (bs 50 0x2abfabfeaabab) 12,
  .run [.go [] 0] 12 (bs 54 0x2abfabfeaabfeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2abfabfefeabfeb) 12,
  .run [.go [] 0, .ink 1 ig7] 12 (bs 40 0xaafefebfab) 12,
  .run [.go [] 0] 12 (bs 44 0xaafefebffeb) 12,
  .run [.go [] 0] 12 (bs 48 0xafefefffbfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfefeaeabfbfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfefeaebfbfbfeb) 12,
  .run [.go [] 0, .ink 1 ig8] 12 (bs 36 0xfeffffeab) 12,
  .run [.go [] 0] 12 (bs 40 0xfeffffefeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfaabfeaaafeaeb) 10,
  .run [.go [] 0] 12 (bs 64 0xbfaabfeaaafffaeb) 12,
  .run [.go [] 0] 12 (bs 68 0xbfaabfebfafeffaeb) 12,
  .run [.go [] 0] 12 (bs 72 0xbfaabfebffefeffaeb) 12,
  .run [.go [] 0] 12 (bs 76 0xbffebfabfbfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 80 0xbffebfbfbfbfefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig17] 12 (bs 36 0xbffffbfab) 12,
  .run [.go [] 0] 12 (bs 40 0xbffffbffeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfebafeaabbfeb) 11,
  .run [.go [] 0, .ink 1 ig13] 12 (bs 42 0x2feaafffeab) 10,
  .run [.go [] 0] 12 (bs 46 0x2feaafffefeb) 12,
  .run [.go [] 0] 12 (bs 50 0x2feafeaafeaeb) 12,
  .run [.go [] 0] 12 (bs 54 0x2feafeaafffaeb) 12,
  .run [.go [] 0] 12 (bs 58 0x2feafffafeffaeb) 12,
  .run [.go [] 0] 12 (bs 62 0x2feaffffefeffaeb) 12,
  .run [.go [] 0, .ink 2 ig8] 12 (bs 44 0xfebfeafebab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebfeafebfeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffaaaafebfeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfffabfaafebfeb) 12,
  .run [.go [] 0, .ink 1 ig14] 12 (bs 36 0xbfaaaaaab) 11,
  .run [.go [] 0] 12 (bs 40 0xbfaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 44 0xbfaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xbfaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xbfabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xbfabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xbfabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbfabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mg0, .lev 1 mg0] 12 (bs 12 0xfeb) 11,
  .run [.go [] 0] 12 (bs 32 0xbfaabfeb) 10,
  .run [.go [] 0] 12 (bs 36 0xbffeabfeb) 12]

/-! The strings -/

/-- Gap 112. -/
def grow0 : GrowC :=
  ⟨bs 57 0xbfafeaabaafeab, (gs 5), bs 79 0x7fafebfaafffbfabbfeb, bs 89 0xfbe3f83ff80fff83e0f800, false, bs 228 0x557ffdfd5d557f55fff55fff55fd5fd7f5fd57ffd57f7ffd55fd7f555,
      bs 239 0x2abffefeaeaabfaafffaafffaafeafebfafeabffeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ig0], gs 6, [.ink 1 ig1], gs 6, [.ink 1 ig2, .go [] 0, .go [] 0,
      .ink 1 ig3], gs 13]), 8, ⟨bs 38 0x2abfeaabaa, bs 42 0x2abfeaababf, bs 40 0xaaffaafeaa, bs 44 0xaaffaafeabf⟩, bs 79 0x7ebfbfefeafffeabaaab,
  ⟨[1, 1, 1, 1, 1], 0, bs 316 0xbfabbfebbfbfeabfaffaefeaeffbfbfaffaefeffaaffbfbfeaabbfebaefebfaaebfbfefeaeffaeb, (List.flatten [[.go [] 0, .go [1] 0, .ink 2 ig4], gs 6,
      [.ink 2 ig5, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .ink 1 ig6, .lev 1 mg0], gs 4, [.ink 2 ig3], gs 3, [.ink 1 ig7, .go [] 0, .go [1, 1, 1, 2, 3] 3], gs 12, [.lev 8
      mg1, .go [] 0, .go [] 0, .ink 1 ig7], gs 9, [.go [] 1, .lev 6 mg0], gs 24, [.lev 13 mg2, .go [] 0, .go [] 0, .ink 1 ig3], gs 7, [.lev 5 mg0], gs 9, [.go [1] 2, .lev 6
      mg0, .go [] 0, .go [] 0, .go [] 1, .ink 1 ig6], gs 7, [.go [] 1, .lev 5 mg0], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩,
  ⟨[1, 1, 1, 1, 1], 0, bs 314 0x2feaeffaefeffaafebfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaabfaaebfbfefeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ig4], gs 9, [.go
      [1] 0, .lev 6 mg0], gs 3, [.ink 1 ig7], gs 20, [.lev 11 mg3, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [1, 1, 1, 2, 3] 2, .ink 1 ig8], gs 14, [.lev 8 mg4],
      gs 16, [.lev 9 mg3], gs 9, [.ink 1 ig9], gs 4, [.ink 1 ig10], gs 7, [.go [] 1, .ink 2 ig11], gs 5, [.go [] 1], gs 8, [.lev 8 mg4], gs 6, [.ink 1 ig12], gs 3, [.go [1]
      2, .ink 2 ig13], gs 4, [.ink 1 ig14, .go [] 0]]), [1], bs 32 0xfffbfabf, bs 26 0x1f7ffff, 0, bs 26 0x2aaaaeb⟩⟩
theorem grow0_ok : (grow0.ok && grow0.fine) = true := by decide +kernel
theorem grow0_slow : (slowP lg0 grow0.v0.C && slowP lg1 grow0.v1.C) = true := by decide +kernel
def next0 : OneC := ⟨bs 93 0xafefebfbfefeafffeabaaab, (List.flatten [gs 24, [.lev 13 mg5], gs 17]), 8, bs 141 0x1fefefefebffefeaeffbfabfaebaebaebaeb, bs 151
    0x3efbefbefbefbeffffe3f83ff800f83ff83fff, 4, ⟨bs 159 0x2aabfabbfbffeffbfabbfeaaaaebaebaebaebaeb, (List.flatten [gs 12, [.lev 16 mg6], gs 6, [.ink 2 ig8], gs 7, [.ink
    1 ig15, .go [] 0, .go [] 0, .lev 2 mg0], gs 18, [.lev 10 mg3], gs 5, [.ink 1 ig11], gs 3, [.ink 1 ig3]]), 32, bs 23 0x2feaab, (List.flatten [gs 6, [.lev 4 mg0]]), 7⟩⟩
theorem next0_ok : nextOk grow0 next0 = true := by decide +kernel

/-- Gap 294. -/
def grow1 : GrowC :=
  ⟨bs 271 0x2afffafebfaaaafefeaafebfaafffaafebfaaaafffafebfaafffafebfaafebfafeab, (List.flatten [gs 6, [.ink 2 ig16], gs 18, [.lev 10 mg2], gs 4, [.ink 1 ig7], gs 3, [.ink
      1 ig7], gs 6, [.lev 4 mg0], gs 6, [.ink 2 ig15], gs 3, [.ink 1 ig3], gs 6]), bs 159 0x7faafffafebfaaaafefffaafebffebfbfbfefeff, bs 169
      0xf80ffe03ffbfff80fff8fe0ffefff83e0f80fff800, false, bs 76 0x5fd55fd57f5557f5555, bs 87 0x2feaafeabfafeaabaafeab, (List.flatten [gs 8, [.ink 2 ig4], gs 18]), 10, ⟨bs
      30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩, bs 29 0x1fbfbfab,
  ⟨[1, 1, 1, 1, 1], 0, bs 238 0x2abfefeffbfabbfebafffeabaabfaaeaabbfabbfebfbfeaaaefeffbfbfeb, (List.flatten [[.ink 1 ig17], gs 20, [.lev 11 mg3], gs 4, [.ink 2 ig3], gs 8,
      [.ink 1 ig15], gs 10, [.ink 2 ig18], gs 4, [.ink 1 ig3], gs 10, [.lev 6 mg0], gs 5]), [1, 0, 3, 3], bs 114 0x2abfefeffbfabbffffebfbfabbfeb, bs 114
      0x1f7c7f07ff7fff7c7f07c1fff07ff, 0, bs 114 0x2feaebfbfaaeffaeaaaefeaeffaeb⟩,
  ⟨[1, 1, 1, 1, 1], 0, bs 236 0xaaffbfbfefffaffaaffaaabaabfaaeaabbfabbfebfbfeaaaefeffbfbfeb, (List.flatten [[.ink 1 ig17], gs 20, [.lev 11 mg3], gs 4, [.ink 2 ig3], gs 8,
      [.ink 1 ig15], gs 10, [.ink 2 ig18], gs 4, [.ink 1 ig3], gs 20, [.lev 11 mg3], gs 6, [.ink 2 ig3], gs 6, [.lev 4 mg0, .go [] 0, .go [0] 2], gs 3, [.go [] 1], gs 3,
      [.go [] 1], gs 28, [.lev 20 mg9], gs 9]), [1], bs 90 0x3ffffbfbfaaefeabfaebaeb, bs 84 0x7df7df7dfff7f07c1ffc0, 2, bs 100 0xfebbfefefeababaaaebaebaeb⟩⟩
theorem grow1_ok : (grow1.ok && grow1.fine) = true := by decide +kernel
theorem grow1_slow : (slowP lg2 grow1.v0.C && slowP lg3 grow1.v1.C) = true := by decide +kernel
def next1 : OneC := ⟨bs 31 0x3fbfbfab, [.go [] 0], 8, bs 37 0x1fefefefff, bs 47 0x3e003ff83fff, 4, ⟨bs 55 0x2abfbfababbfeb, [.go [] 0, .ink 1 ig19], 2, bs 23 0x2feaab,
    (List.flatten [gs 6, [.lev 4 mg0]]), 7⟩⟩
theorem next1_ok : nextOk grow1 next1 = true := by decide +kernel

/-- Gap 341. -/
def grow2 : GrowC :=
  ⟨bs 155 0x2feaaafeaafeabfaafebfabfaaaefefebfafeab, (List.flatten [gs 8, [.ink 2 ig22], gs 5, [.ink 1 ig23], gs 9]), bs 115 0x7fafebffefefffefeffaaffbfbfeb, bs 125
      0xfbe03ff8fff80ffe000ffe003e0f800, false, bs 80 0x5755fd7f55fff55fdfd5, bs 91 0x2baafebfaafffafeffffeab, (List.flatten [gs 9, [.ink 2 ig17], gs 10]), 6, ⟨bs 14
      0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩, bs 69 0x1faffbfabbfebfaaab,
  ⟨[1, 1, 1, 1, 1, 1, 2], 2, bs 180 0xfebfeaebfabaabfefffbfebffebabbfbfeabfefeffaeb, (List.flatten [[.ink 2 ig18], gs 5, [.ink 1 ig12], gs 6, [.ink 2 ig3], gs 4, [.lev 3
      mg0], gs 4]), [1], bs 78 0x3ffefefeabfefeffaaff, bs 72 0x7c7ffc07ff1fff07ff, 0, bs 72 0xbfabaaffbfbfeabfeb⟩,
  ⟨[1, 1, 1, 1, 1], 0, bs 168 0xbfbfefeffaebfebfbfebffebabbfbfeabfefeffaeb, (List.flatten [[.ink 2 ig18], gs 5, [.ink 1 ig12], gs 4, [.go [2] 2], gs 8, [.ink 2 ig24], gs
      3]), [1], bs 94 0x3faffabfeffffebfabfbffeb, bs 88 0x7df1fc1ffc1f7f7c1ffc1f, 1, bs 96 0xbfaaefeaebbfaaefeaeffaeb⟩⟩
theorem grow2_ok : (grow2.ok && grow2.fine) = true := by decide +kernel
theorem grow2_slow : (slowP lg4 grow2.v0.C && slowP lg5 grow2.v1.C) = true := by decide +kernel

/-- Gap 363. -/
def grow3 : GrowC :=
  ⟨bs 107 0x2afffafffafeabffebfbfaafeab, (gs 3), bs 121 0x1feabffebffebfaafffafefebfbffeb, bs 131 0x3ef8fe0ffff83e03ffe0f800f80fff800, false, bs 76 0x5575557f555fff55555,
      bs 87 0x2abaaabfaaafffbfaafeab, (List.flatten [gs 6, [.ink 2 ig3], gs 26]), 14, ⟨bs 52 0xbfbfaffbfabaa, bs 56 0xbfbfaffbfababf, bs 54 0x2fefebfefefeaa, bs 58
      0x2fefebfefefeabf⟩, bs 41 0x1fafeaafeab,
  ⟨[1, 1, 1, 1, 1], 0, bs 166 0x2feaeffaebfffafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ig3], gs 6, [.ink 2 ig26], gs 3, [.go [1, 1, 2, 3] 2,
      .go [] 0, .go [] 0, .ink 2 ig11, .go [] 0, .go [] 1], gs 10, [.ink 2 ig18, .go [] 0, .go [] 0, .lev 2 mg0, .go [] 0, .go [] 0, .ink 1 ig3, .go [] 1], gs 7, [.go [] 1,
      .lev 6 mg0], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩,
  ⟨[1, 1, 1, 1, 1], 0, bs 164 0xbffebfeabfeaafeaaaeabffeabaaabaafeaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ig3], gs 6, [.ink 2 ig26], gs 5, [.go [2, 3] 2, .ink 2
      ig11], gs 7]), [1], bs 110 0x3ffffaafffebffeaabbfaafebaeb, bs 104 0x7df7df7ffdfdfff001f007ffc0, 5, bs 144 0xfebaaaabfebaaabbffeffaaaeaeaabaebaeb⟩⟩
theorem grow3_ok : (grow3.ok && grow3.fine) = true := by decide +kernel
theorem grow3_slow : (slowP lg0 grow3.v0.C && slowP lg6 grow3.v1.C) = true := by decide +kernel

/-- Gap 364. -/
def grow4 : GrowC :=
  ⟨bs 169 0xbfaaabfafeafeaafeabfafeaaabfbfebfbfeaafeab, (List.flatten [gs 5, [.ink 2 ig28], gs 8, [.ink 1 ig29], gs 14, [.lev 8 mg13], gs 3]), bs 85
      0x1febfafffbfbfefeaeaeff, bs 95 0x3e3fbf83ff80ffe003e0f800, false, bs 132 0x557f55fd57ffd7f5557f5fd7f55fff555, bs 143 0x2abfaafeabffebfafeabfafefffaaeaafeab,
      (List.flatten [gs 4, [.ink 2 ig3], gs 6, [.ink 2 ig23], gs 8, [.ink 2 ig30], gs 4]), 3, ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩, bs 47
      0x7ebfaaafebab,
  ⟨[1, 1, 1, 1, 1], 0, bs 244 0xaafebfefeffaebbfbfaffbfbfebaefeaeffaebbfafffbfefeffbfababbfeb, (List.flatten [[.go [] 0, .go [] 0, .go [1, 1] 0, .ink 1 ig31], gs 11, [.go
      [1, 1] 0], gs 8, [.lev 11 mg2], gs 6, [.ink 1 ig32], gs 18, [.lev 10 mg14], gs 5, [.ink 2 ig3, .go [] 0, .go [1, 0, 4] 2, .go [] 0, .go [] 0]]), [1], bs 72
      0xfffaafebfefeaeaeff, bs 66 0x1f1fdfc1ffc07dfff, 0, bs 66 0x2abfaffbfababbfeb⟩,
  ⟨[1, 1, 1, 1, 1], 0, bs 242 0x2abfaffbfbfebaefefebfefeffaebbfabbfebaeaafffbfefeffbfababbfeb, (List.flatten [gs 3, [.ink 1 ig31], gs 3, [.go [1] 0, .go [] 0, .go [1] 0,
      .go [] 0, .go [1, 1] 0, .ink 2 ig33], gs 3, [.ink 1 ig7], gs 5, [.ink 2 ig13], gs 8, [.ink 2 ig17, .lev 1 mg0], gs 10, [.lev 6 mg0], gs 5, [.ink 2 ig3], gs 5, [.go
      [0] 2], gs 3, [.go [] 1], gs 7, [.go [] 1, .lev 10 mg2], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩⟩
theorem grow4_ok : (grow4.ok && grow4.fine) = true := by decide +kernel
theorem grow4_slow : (slowP lg7 grow4.v0.C && slowP lg0 grow4.v1.C) = true := by decide +kernel

/-- Gap 576. -/
def grow5 : GrowC :=
  ⟨bs 201 0xabffeaabfaafeabfbfafffabfaabfafeafefeabffeffaafeab, (List.flatten [gs 6, [.ink 2 ig3], gs 8, [.lev 5 mg3], gs 7, [.ink 1 ig15], gs 4, [.lev 3 mg0, .go [] 0, .go
      [] 0, .lev 2 mg0, .go [] 0, .go [] 0, .ink 1 ig3], gs 5]), bs 111 0x7faafffbfaafeffffeabfaffaaff, bs 121 0xf8fff80fbffefef800ffff80fff800, false, bs 166
      0x15d57f5fd57ffd57f7ffd55fd7f55fdfd7ffd7f555, bs 177 0xaeabfafebfafeaabbfebabaafebfaaeaeffaabfafeab, (List.flatten [gs 4, [.ink 2 ig13], gs 28]), 15, ⟨bs 48
      0xbfbfeabfeaaa, bs 52 0xbfbfeabfeaabf, bs 50 0x2feffaaffbfaa, bs 54 0x2feffaaffbfabf⟩, bs 131 0x7ebaafebfafeababfaeaaffaeaabfeaab,
  ⟨[1, 1, 1, 1, 1], 0, bs 154 0x2aabbfebaeaffbfbfeaabbfebabaafebfeabfeb, (List.flatten [[.ink 1 ig25], gs 6, [.ink 1 ig25], gs 13, [.go [1] 1, .lev 8 mg7], gs 15, [.go [1]
      2], gs 11, [.go [] 1, .lev 15 mg7], gs 5, [.ink 2 ig3, .go [] 0, .go [] 1], gs 7, [.go [] 1, .lev 6 mg0], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0,
      bs 44 0xaaaabaebaeb⟩,
  ⟨[1, 1, 1, 1], 0, bs 156 0xaaaeffaebbfffbfbfeaabbfebabaafebfeabfeb, (List.flatten [[.ink 1 ig25, .go [] 0, .go [1] 1], gs 4, [.ink 1 ig25], gs 14, [.lev 8 mg9, .go []
      0]]), [1], bs 42 0x3ffebfaafff, bs 36 0x7c07ffc1f, 1, bs 44 0xbfaaebfbfeb⟩⟩
theorem grow5_ok : (grow5.ok && grow5.fine) = true := by decide +kernel
theorem grow5_slow : (slowP lg0 grow5.v0.C && slowP lg8 grow5.v1.C) = true := by decide +kernel

/-- Gap 597. -/
def grow6 : GrowC :=
  ⟨bs 63 0x2febfaafebfafeab, (gs 3), bs 77 0x1febfafeabfafffbffeb, bs 87 0x3ef8fefff80fff83e0f800, false, bs 52 0x5557f555fdfd5, bs 63 0x2aabfaafeffffeab, (List.flatten [gs
      9, [.ink 2 ig17], gs 10]), 6, ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩, bs 41 0x1faaaabfeab,
  ⟨[1, 1, 1, 1, 1], 0, bs 132 0xbfbfefeffaebbfafeabafeffaaaeffaeb, (List.flatten [[.go [] 0, .go [1, 2] 2, .ink 2 ig16], gs 8]), [1], bs 106 0x3ffefeafebbfefeffaafeabbfeb,
      bs 100 0x7df1fc1f7ffc07ff1fc07ffff, 0, bs 100 0xaabfbfeffbfbfeabfaaeffaeb⟩,
  ⟨[1, 1, 1, 1, 1], 0, bs 130 0x2feffbfbfebaeaafeabafeffaaaeffaeb, (List.flatten [[.go [] 0, .go [] 0, .ink 2 ig16], gs 9, [.go [1, 2] 2, .lev 6 mg0], gs 3, [.ink 1 ig7],
      gs 4, [.go [1] 2], gs 6]), [1], bs 104 0xffffebffebfafefeffbfabbfeb, bs 98 0x1f7c7f07ff01ffc1f07c007c0, 4, bs 130 0x2feaafffeaaaeaafeabbfbfefeaeffaeb⟩⟩
theorem grow6_ok : (grow6.ok && grow6.fine) = true := by decide +kernel
theorem grow6_slow : (slowP lg9 grow6.v0.C && slowP lg10 grow6.v1.C) = true := by decide +kernel

/-- Gap 689. -/
def grow7 : GrowC :=
  ⟨bs 127 0x2afeffffeaafeabfafeababbfeaafeab, (List.flatten [gs 4, [.ink 2 ig35, .go [] 0]]), bs 59 0x7faafeffffffabf, bs 69 0xfbffffffffefff800, false, bs 140
      0x5fd5557ffd7ffd57ffd57f57f55fd57f555, bs 151 0x2feaaabffebffeabffebfaaaabaaaeabfafeab, (List.flatten [gs 4, [.ink 2 ig13], gs 10, [.ink 2 ig36], gs 18]), 10, ⟨bs 32
      0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩, bs 71 0x7eaafefeaebfeaabab,
  ⟨[1, 1, 1, 1, 1], 0, bs 182 0x2abfefeffaaffbfbfebaeaabbfebaeaeaabaaaaaaaaaeb, (List.flatten [gs 8, [.lev 6 mg0], gs 6, [.lev 4 mg0, .go [] 0, .go [] 0, .go [1, 1] 0, .ink
      1 ig7, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 ig7], gs 40, [.lev 21 mg17], gs 6, [.go [1] 0], gs 3, [.go [0, 3] 2, .go [] 2], gs 8, [.ink 2 ig37, .go [] 0,
      .go [1] 2], gs 8, [.lev 6 mg0], gs 5]), [1], bs 68 0xffffeabfafeabfaeb, bs 62 0x1f7df7ffc1f7ffc0, 2, bs 78 0x3faeffaafeabaaaebaeb⟩,
  ⟨[1, 1, 1, 1], 0, bs 184 0xaaffbfbfeabfefeffaebaaaeffaebbfeaabaaaaaaaaaeb, (List.flatten [gs 8, [.lev 6 mg0], gs 5, [.go [1] 0, .lev 4 mg0], gs 3, [.ink 1 ig7], gs 4,
      [.ink 1 ig8, .go [] 0, .go [] 0, .go [1] 0, .ink 1 ig13, .go [] 0, .ink 1 ig6], gs 5, [.go [1] 0], gs 8, [.lev 8 mg7, .go [] 0, .go [0] 2, .go [] 0, .go [] 1, .ink 1
      ig7], gs 5, [.go [] 1], gs 14, [.lev 11 mg3, .go [] 0, .go [] 1, .go [] 0, .go [] 1, .ink 1 ig3], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44
      0xaaaabaebaeb⟩⟩
theorem grow7_ok : (grow7.ok && grow7.fine) = true := by decide +kernel
theorem grow7_slow : (slowP lg11 grow7.v0.C && slowP lg0 grow7.v1.C) = true := by decide +kernel

/-- Gap 690. -/
def grow8 : GrowC :=
  ⟨bs 141 0xabffeabfafeabffeabfbffffaafebfafeab, (gs 7), bs 171 0x7faafffaafebfafebfaaaefffffaaffbfbfeaabbfeb, bs 181 0xfbe3fbffe03ff8fff8000fefff83e0f83efff80fff800,
      false, bs 154 0x157f7ffd7f5fd557f55fff5fd57ffd5fd557f55, bs 165 0xabfbffebfafeaabfaafffafeabffefefefeabaaab, (gs 56), 29, ⟨bs 90 0x2abfefeaeffbfbfeabfeaaa, bs 94
      0x2abfefeaeffbfbfeabfeaabf, bs 92 0xaaffbfabbfefeffaaffbfaa, bs 96 0xaaffbfabbfefeffaaffbfabf⟩, bs 125 0x1fbffebaabfaaefefeaebfaaaebaeaab,
  ⟨[1, 1, 1, 1, 1], 0, bs 178 0x2aebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 ig0], gs 3, [.go [] 1, .go [] 0, .go [] 0, .ink 1 ig1], gs 5,
      [.ink 1 ig12], gs 6, [.ink 2 ig3], gs 5, [.go [] 1, .lev 4 mg0], gs 3, [.go [] 1, .go [] 0, .go [1] 2, .ink 1 ig17], gs 9]), [1], bs 62 0x3ffffbfabfaebaeb, bs 56
      0x7df7df7dffffc0, 2, bs 72 0xfebbfeaaaaebaebaeb⟩,
  ⟨[1, 1, 1, 1], 0, bs 180 0xbfebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 ig0], gs 3, [.go [2, 3] 2, .go [] 0]]), [1], bs 144
      0xffffeabfffaefeffafefffefeaeffbfbfaff, bs 138 0x1f01f07ff1fc1ffc1fc1ffffdfc0007ffc0, 5, bs 178 0x3faeaaaaffaeabfaeffabaabffebabbfabbfefefebfeb⟩⟩
theorem grow8_ok : (grow8.ok && grow8.fine) = true := by decide +kernel
theorem grow8_slow : (slowP lg12 grow8.v0.C && slowP lg13 grow8.v1.C) = true := by decide +kernel
def next8 : OneC := ⟨bs 221 0xafebfafeaaafebfafeaaafebfbffebaabfaaefefeaebfaaaebaeaab, (List.flatten [gs 42, [.lev 22 mg17], gs 4, [.ink 2 ig13], gs 30, [.lev 16 mg6, .go
    [] 0, .go [] 0, .ink 1 ig7], gs 7, [.ink 2 ig39, .go [] 0]]), 8, bs 103 0x7fabfafebfafeabffffbffffbf, bs 113 0xf83fffff8003ffe0f83e0fbfffff, 4, ⟨bs 121
    0xaaaaaafebfafefffbfaeaeaaafeaeb, (List.flatten [gs 7, [.ink 2 ig17, .go [] 0, .go [] 0, .lev 2 mg19], gs 3, [.ink 2 ig13]]), 2, bs 39 0x2abfaafeab, (List.flatten [gs
    6, [.ink 2 ig3]]), 7⟩⟩
theorem next8_ok : nextOk grow8 next8 = true := by decide +kernel

/-- Gap 728. -/
def grow9 : GrowC :=
  ⟨bs 141 0xabffeabfafeabffeabfbffffaafebfafeab, (gs 7), bs 171 0x7faafffaafebfafebfaaaefffffaaffbfbfeaabbfeb, bs 181 0xfbe3fbffe03ff8fff8000fefff83e0f83efff80fff800,
      false, bs 100 0x5fff57f55fd57f57f557f5555, bs 111 0x2fffabfaafeabfabffeaabaafeab, (List.flatten [gs 8, [.ink 2 ig28], gs 9, [.ink 1 ig40], gs 10]), 6, ⟨bs 14 0x2aaa,
      bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩, bs 57 0x1fafeaaaaebfeab,
  ⟨[1, 1, 1, 1, 1], 0, bs 290 0x2feffaaffaaffaefeffbfabbfebaeaebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 ig0], gs 6, [.ink 1 ig1], gs 5,
      [.ink 1 ig12], gs 6, [.ink 2 ig3], gs 6, [.lev 4 mg0], gs 6, [.ink 1 ig17], gs 5, [.go [1, 1] 0], gs 16, [.lev 12 mg20, .lev 1 mg0, .go [1, 2] 2], gs 15, [.go [] 1,
      .lev 10 mg13], gs 7, [.go [] 1, .lev 5 mg0], gs 7]), [1], bs 50 0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩,
  ⟨[1, 1, 1, 1], 0, bs 292 0xbfbfeabfeabfebbfbfefeaeffaebbfebfbfeabfafebfafeabfaebbfeabfefeffaaaeffaeb, (List.flatten [gs 4, [.ink 2 ig0], gs 3, [.go [1, 1, 1] 0, .go [] 0,
      .go [] 0, .ink 1 ig1], gs 5, [.ink 1 ig12], gs 6, [.ink 2 ig3], gs 6, [.ink 2 ig8], gs 4, [.go [1, 2] 2], gs 7, [.go [1] 3, .ink 1 ig41], gs 4, [.ink 2 ig3], gs 17,
      [.lev 10 mg21], gs 4, [.lev 3 mg0], gs 5]), [1], bs 44 0xfffbfabfaeb, bs 38 0x1f7df7ffff, 0, bs 38 0x2aaaaebaeb⟩⟩
theorem grow9_ok : (grow9.ok && grow9.fine) = true := by decide +kernel
theorem grow9_slow : (slowP lg0 grow9.v0.C && slowP lg14 grow9.v1.C) = true := by decide +kernel

/-- Gap 917. -/
def grow10 : GrowC :=
  ⟨bs 135 0x2feabfaafefebffeafffaaaaafebfafeab, (gs 11), bs 181 0x1febfaafeabfbffefeabfafffbfbfefeffbfbfeaabbfeb, bs 191 0x3ef8fefff80ffe03ff80ffe003efff83fffefffbffe0f800,
      false, bs 84 0x5fff55fdfff55fd57f555, bs 95 0x2ffffefeaeffaaaeabfafeab, (List.flatten [gs 4, [.ink 2 ig13], gs 8, [.ink 2 ig11], gs 10]), 6, ⟨bs 22 0x2aabaa, bs 26
      0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩, bs 43 0x7fffeafebab,
  ⟨[1, 1, 1, 1, 1], 0, bs 270 0x2abfefeffaebaaaeffaebbfaaeaabaaaeabfabaafffbfefeffbfbfefeffaaaeffaeb, (List.flatten [gs 3, [.ink 2 ig43], gs 5, [.ink 2 ig13], gs 10, [.lev
      6 mg0, .go [] 0, .go [] 0, .lev 2 mg22, .go [1] 0, .go [] 0, .go [1] 0], gs 5, [.ink 2 ig17], gs 5, [.ink 1 ig11], gs 10, [.lev 6 mg0, .go [] 0, .go [] 0, .lev 2 mg0,
      .go [0] 2, .go [] 0, .go [] 0]]), [1], bs 40 0xfffafefeff, bs 34 0x1f01ffc1f, 1, bs 42 0x2feabbfbfeb⟩,
  ⟨[1, 1, 1, 1, 1], 0, bs 268 0xaaffbfbfebaeaabbfebaeaaaeaabaaaeabfabaafffbfefeffbfbfefeffaaaeffaeb, (List.flatten [gs 3, [.ink 2 ig43], gs 5, [.ink 2 ig13], gs 10, [.lev 6
      mg0, .go [] 0, .go [] 0, .lev 2 mg22, .go [1] 0], gs 3, [.go [1] 0], gs 18, [.lev 13 mg2, .go [] 0, .go [1] 0], gs 4, [.ink 1 ig11], gs 4, [.lev 3 mg0, .go [] 0, .go
      [0] 2, .go [] 0, .go [] 1, .ink 1 ig7], gs 5, [.go [] 1], gs 14, [.lev 11 mg3, .go [] 0, .go [] 1, .go [] 0, .go [] 1, .ink 1 ig3], gs 7]), [1], bs 50
      0x3ffefeafebaeb, bs 44 0x7df7df7ffff, 0, bs 44 0xaaaabaebaeb⟩⟩
theorem grow10_ok : (grow10.ok && grow10.fine) = true := by decide +kernel
theorem grow10_slow : (slowP lg15 grow10.v0.C && slowP lg0 grow10.v1.C) = true := by decide +kernel

/-- Gap 1243. -/
def grow11 : GrowC :=
  ⟨bs 149 0xabffeaaafebfabfafeabfbffffaafebfafeab, (List.flatten [gs 12, [.ink 2 ig0, .go [] 0]]), bs 115 0x7faafffaaabffefeffffefffbfaff, bs 125
      0xf80f83fffe00fe0fff83e0f80fff800, false, bs 80 0x5755fd7f55fff55fdfd5, bs 91 0x2baafebfaafffafeffffeab, (List.flatten [gs 9, [.ink 2 ig17], gs 10]), 6, ⟨bs 14
      0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩, bs 69 0x1faffbfabbfebfaaab,
  ⟨[1, 1, 1, 1, 1], 0, bs 170 0x2feffbfbfebafffeabaabfbffffbfebabaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 ig6], gs 6, [.ink 2 ig8], gs 5, [.ink 1 ig7], gs 3,
      [.ink 1 ig6], gs 11, [.go [1, 1, 2] 2, .lev 7 mg3, .go [] 0]]), [1], bs 94 0x3ffeaaaafefefffeabbfeabf, bs 88 0x7dfff1fc1f07f7f7ffdfff, 0, bs 88
      0xaaaeaabfebbfaaeffaaaeb⟩,
  ⟨[1, 1, 1, 1, 1, 2], 2, bs 182 0x3faffabafeaffaaffaaabaabfbffffbfebabaafefebfeb, (List.flatten [[.go [] 0, .go [] 0, .ink 1 ig6], gs 6, [.ink 2 ig8], gs 5, [.ink 1 ig7],
      gs 3, [.ink 1 ig6], gs 12, [.lev 7 mg3], gs 23]), [1], bs 188 0xfffbfafeffafeabfbfeaefebfefeafebaebaebaebaebaeb, bs 182
      0x1f7df7df7df7df7df7dffffc07dfc1fff7ffdfffc1ffff, 0, bs 182 0x2abfabaaabaaaebfabbfaffaaaabaebaebaebaebaebaeb⟩⟩
theorem grow11_ok : (grow11.ok && grow11.fine) = true := by decide +kernel
theorem grow11_slow : (slowP lg16 grow11.v0.C && slowP lg17 grow11.v1.C) = true := by decide +kernel

/-- The strings, each with the programs of its two new stocks. -/
def grownList : List (GrowC × List LOp × List LOp) := [(grow0, lg0, lg1), (grow1, lg2, lg3), (grow2, lg4, lg5), (grow3, lg0, lg6), (grow4, lg7, lg0), (grow5, lg0, lg8),
    (grow6, lg9, lg10), (grow7, lg11, lg0), (grow8, lg12, lg13), (grow9, lg0, lg14), (grow10, lg15, lg0), (grow11, lg16, lg17)]
/-- The strings with a certificate for the next run. -/
def grownNext : List (GrowC × OneC) := [(grow0, next0), (grow1, next1), (grow8, next8)]

theorem grown_ok : ∀ x ∈ grownList, (x.1.ok && x.1.fine) = true ∧ (slowP x.2.1 x.1.v0.C && slowP x.2.2 x.1.v1.C) = true := by
  simp only [grownList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨grow0_ok, grow0_slow⟩, ⟨grow1_ok, grow1_slow⟩, ⟨grow2_ok, grow2_slow⟩, ⟨grow3_ok, grow3_slow⟩, ⟨grow4_ok, grow4_slow⟩, ⟨grow5_ok, grow5_slow⟩, ⟨grow6_ok, grow6_slow⟩, ⟨grow7_ok, grow7_slow⟩, ⟨grow8_ok, grow8_slow⟩, ⟨grow9_ok, grow9_slow⟩, ⟨grow10_ok, grow10_slow⟩, ⟨grow11_ok, grow11_slow⟩⟩

theorem grownNext_ok : ∀ x ∈ grownNext, nextOk x.1 x.2 = true := by
  simp only [grownNext, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨next0_ok, next1_ok, next8_ok⟩

/-- **The run of a block of n words, n ≥ 3000, becomes a stock of n / 2 - 1400 words or more, and this stock lasts.**  N: the packets that the tape behind the first level answers, about n / 2.
as, b: what the last window of the conversion asks for (`window`). -/
theorem grown_stock {x : GrowC × List LOp × List LOp} (hx : x ∈ grownList) {n N : Nat} (hn : 3000 ≤ n)
    (hN : 4 * fill n + 3 * (2 * x.1.k) + 12 * (x.1.turn n).sent ≤ 12 * N) {Y Z : Tape} (hY : Trips N (app x.1.S1 Y) Z) :
    ∃ m k i X' N' as b e, n ≤ 2 * m + 2800 ∧ Trips N' X' Z ∧ runS b as (U k ++ x.1.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {Y' B : Tape}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (c + g * r) (app e Y') B →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (x.1.packets n + t) (app x.1.F (rep (6 * n + 7) [true] (app (x.1.c :: x.1.G) Y))) (f (app X (rep (m' + w) wL B))) := by
  obtain ⟨h1, h2⟩ := grown_ok x hx
  simp only [Bool.and_eq_true, GrowC.fine, decide_eq_true_eq] at h1 h2
  obtain ⟨h1, ⟨h3, h4⟩, h5⟩ := h1
  have a : x.1.need (x.1.turn n) ≤ 4000 := by unfold GrowC.turn; split <;> assumption
  have b : ∃ l, slowP l (x.1.turn n).C = true := by
    unfold GrowC.turn; split
    · exact ⟨_, h2.1⟩
    · exact ⟨_, h2.2⟩
  obtain ⟨l, b⟩ := b
  have f : 6 * n ≤ 4 * fill n + 29 := by unfold fill; omega
  obtain ⟨m, k, i, X', N', c1, c2, c3, c4, c5, X, n0, w, c, p, q, g, d1, d2, H⟩ := grown_lasts h1 b (by omega) (by omega) hN hY
  obtain ⟨as, b, e, e1, e2⟩ := window h5 c2 c3 c4
  exact ⟨m, k, i, X', N', as, b, e, by omega, c5, e1, e2, X, n0, w, c, p, q, g, d1, d2, fun e3 => H e1 e3⟩

end H60438

#print axioms H60438.grown_stock
#print axioms H60438.grownNext_ok
-- gaps: 112, 294, 341, 363, 364, 576, 597, 689, 690, 728, 917, 1243
