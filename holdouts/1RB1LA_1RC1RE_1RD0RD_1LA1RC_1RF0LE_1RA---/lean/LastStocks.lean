import Pattern

/-!
# The last kinds of stocks of the old row: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

The whole old row was followed gap by gap, with repeats shortened (`py/after/whole_row.cpp`).  About 420 gaps get a new stock, and all but a few of these stocks come to the slow rounds of StockLife.lean.
Here are the others.  The programs are written by `planOf` and `startP`; Lean checks them.

* `one_slow`: the string `oneS` leads to the rounds of Steady.lean, which make no new digit.  But six digits stand in front of the stock by then, and they let only one packet of 4096 through.
  6 r words last for more than 45,056 r packets.
* `two_kept`: behind the string `twoS` the stock ends up inside the marker of a digit.  It keeps its length.  One packet of four, counted at that digit, crosses it.
* `pass_all`: with `passS` next to the stock every packet crosses it, and it keeps its length.  This came up for some block lengths only.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/

def mo0 : Mark := ⟨bs 50 0x2abfefefeabaa, bs 54 0x2abfefefeababf, bs 52 0xaaffbfbfafeaa, bs 56 0xaaffbfbfafeabf⟩
def mo1 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
def mo2 : Mark := ⟨bs 30 0x2abfeaaa, bs 34 0x2abfeaabf, bs 32 0xaaffbfaa, bs 36 0xaaffbfabf⟩
def mo3 : Mark := ⟨bs 48 0xbfabbfeaabaa, bs 52 0xbfabbfeaababf, bs 50 0x2feaeffaafeaa, bs 54 0x2feaeffaafeabf⟩
def mo4 : Mark := ⟨bs 22 0x2aabaa, bs 26 0x2aababf, bs 24 0xaafeaa, bs 28 0xaafeabf⟩
def mo5 : Mark := ⟨bs 48 0xaaffbfbfeaaa, bs 52 0xaaffbfbfeaabf, bs 50 0x2abfefeffbfaa, bs 54 0x2abfefeffbfabf⟩
def io0 : List Bool := bs 26 0x2feaeff
def io1 : List Bool := bs 28 0xbfbfaff
def io2 : List Bool := bs 18 0x2feff
def io3 : List Bool := bs 16 0xaaff
def io4 : List Bool := bs 70 0x2aabbfaaefebfefeff
def io5 : List Bool := bs 76 0xbfbfeabfefeffaaaeff
def io6 : List Bool := bs 70 0x2abfefeaeffbfbfaff
def io7 : List Bool := bs 32 0xaaffaaff
def io8 : List Bool := bs 36 0xbfbfefeff
def io9 : List Bool := bs 52 0xaaffbfbfefeff
def io10 : List Bool := bs 50 0x2abfaffaaaeff
def io11 : List Bool := bs 26 0x2abfaff
def io12 : List Bool := bs 34 0x2abfefeff
def io13 : List Bool := bs 24 0xaaaeff
def io14 : List Bool := bs 50 0x2abfefeffaaff
def io15 : List Bool := bs 120 0xaaffbfbfaaeffbfbfeabfefeffaaff

/-! ## The first one -/

/-- The string left of the gap. -/
def oneS : List Bool := bs 286 0x2abfeabfebbfabbfefefebfebbfbfeabfefeffaaaeffaebaaaeffaebfffafeaaaeaafeab

/-- It makes a stock after 481 packets. -/
def oneP : Plan := ⟨(List.flatten [gs 4, [.ink 2 io0, .go [1, 1] 0], gs 3, [.go [1] 0], gs 20, [.lev 14 mo0], gs 3, [.ink 1 io1], gs 10, [.lev 6 mo1], gs 5, [.go [1, 1,
    1] 0, .ink 2 io2, .go [] 0, .go [] 0, .ink 1 io3], gs 3, [.go [1, 1] 0, .go [0, 3] 2], gs 6, [.ink 2 io4], gs 5]), .turn [1] (bs 132
    0xfffabfbffebfeababbfeaabbfbfabfaeb) (bs 126 0x1f7df7ffff7f7ffc7f7f07c07c7f07ff) 0 (bs 126 0x2fffaeafeaaaeaeffaaaeaeaaaaebaeb)⟩

theorem oneP_ok : oneP.ok oneS = true ∧ oneP.packets = 481 ∧ levs oneP.prog = 2 := by decide +kernel

/-- From the new stock to the steady rounds. -/
def oneL : List LOp := [
  .run [.go [] 0] 12 (bs 130 0x2fffaeafeaaaeaeffaaaeaeaabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 134 0x2fffaeafeaaaeaeffaaaeaefeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 138 0x2fffaeafeaaaeaeffaaaeaefeafebaebaeb) 12,
  .run [.go [] 0, .lev 6 mo1] 12 (bs 92 0xbffebabfaaababbfeaabfeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbffebabfaaababbfefeabfeb) 12,
  .run [.go [] 0, .ink 1 io3] 12 (bs 78 0x2fffaeafeaaaffaebfab) 12,
  .run [.go [] 0] 12 (bs 82 0x2fffaeafeaaaffaebffeb) 12,
  .run [.go [] 0] 12 (bs 86 0x2fffaeafebfaafffffbfeb) 12,
  .run [.go [] 0] 12 (bs 90 0x2fffaeafebfafeaaabfbfeb) 12,
  .run [.go [] 0] 12 (bs 94 0x2fffaeafebfafeaabfbfbfeb) 12,
  .run [.go [] 0, .ink 1 io2] 12 (bs 74 0x2fffaeafebfafefeaab) 12,
  .run [.go [] 0] 12 (bs 78 0x2fffaeafebfafefeafeb) 12,
  .run [.go [] 0, .lev 2 mo1] 12 (bs 56 0xbffffaabfafeab) 12,
  .run [.go [] 0] 12 (bs 60 0xbffffaabfafefeb) 12,
  .run [.go [] 0] 12 (bs 64 0xbffffaabffefeaeb) 12,
  .run [.go [] 0] 12 (bs 68 0xbffffaabffefffaeb) 12,
  .run [.go [] 0, .ink 2 io13] 12 (bs 44 0xfebaaaaaaab) 11,
  .run [.go [] 0] 12 (bs 48 0xfebaaaaaafeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfebaaabfaaaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xfebaaabfabfaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xfebaabfaaaabaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xfebaabfaaafebaeb) 12,
  .run [.go [] 0] 12 (bs 68 0xfebaabfbfaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 72 0xfebaabfbfabfaebaeb) 12,
  .run [.go [] 0, .lev 5 mo1] 12 (bs 32 0xfebfeaab) 12,
  .run [.go [] 0] 12 (bs 36 0xfebfeafeb) 12,
  .run [.go [] 0] 12 (bs 40 0xfffaaaaaeb) 12,
  .run [.go [] 0] 12 (bs 44 0xfffaaabfaeb) 12,
  .run [.go [] 0] 12 (bs 48 0xfffafeaabaeb) 12,
  .run [.go [] 0] 12 (bs 52 0xfffafeafebaeb) 12,
  .run [.go [] 0] 12 (bs 56 0xffffeaaaaebaeb) 12,
  .run [.go [] 0] 12 (bs 60 0xffffeaabfaebaeb) 12,
  .run [.go [] 0] 12 (bs 64 0xffffefeaabaebaeb) 12,
  .run [.go [] 0] 12 (bs 68 0xffffefeafebaebaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xfebaaafebbfeaaaaebaebaeb) 9,
  .run [.go [] 0] 12 (bs 100 0xfebaaafebbfeaabfaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xfebaaafebbfefeaabaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xfebaaafebbfefeafebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xfebbfafeffbfeaaaaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 116 0xfebbfafeffbfeaabfaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 120 0xfebbfafeffbfefeaabaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 124 0xfebbfafeffbfefeafebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 152 0xfebaaaababbfaaebfbfeaaaaebaebaebaebaeb) 9,
  .run [.go [] 0] 12 (bs 156 0xfebaaaababbfaaebfbfeaabfaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 160 0xfebaaaababbfaaebfbfefeaabaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 164 0xfebaaaababbfaaebfbfefeafebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 168 0xfebaaaababbfaaffbfbfeaaaaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 172 0xfebaaaababbfaaffbfbfeaabfaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 176 0xfebaaaababbfaaffbfbfefeaabaebaebaebaebaebaeb) 12,
  .run [.go [] 0] 12 (bs 180 0xfebaaaababbfaaffbfbfefeafebaebaebaebaebaebaeb) 12,
  .run [.go [] 0, .lev 14 mo5] 12 (bs 52 0xfebafeaababab) 12,
  .run [.go [] 0] 12 (bs 56 0xfebafeaababfeb) 12,
  .run [.go [] 0] 12 (bs 60 0xfebafeabfaabfeb) 12,
  .run [.go [] 0] 12 (bs 64 0xfebafeabffeabfeb) 12,
  .run [.go [] 0] 12 (bs 84 0xbfaabfffaaebfbfeabfeb) 10,
  .run [.go [] 0] 12 (bs 88 0xbfaabfffaaffbfbfeabfeb) 12,
  .far 0 (bs 81 0xf8fff80ffe3ffefe0f80) [4] (bs 112 0xbfaabfebaaababaaffbfbfeabfeb),
  .run [.go [] 0, .ink 1 io14] 12 (bs 60 0xbfaabfebaaabfeb) 12]

theorem oneL_ok : lprog oneL oneP.endC 40 = some (botC, 28, 4, 1) := by decide +kernel

/-- **6 r words last for more than 45,056 r packets.**  l is the counter behind `oneS`, and its first block becomes a stock of 6 r + m + 40 words.  The tape behind it has to answer the crossings.
At the end m + 28 words are left. -/
theorem one_slow (r m : Nat) {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool} {L B : Tape}
    (he : endP oneP (6 * r + (m + 14 + 14) + 12) as b l = some (C, e, l')) (hB : Fars (1 + 2 * r) (app e (encN l' L)) B) :
    ∃ t f, 45056 * r + 481 ≤ t ∧ Row 6 f ∧ Trips t (app oneS (encN l L)) (f (app botC (rep (m + 14 + 14) wL B))) := by
  obtain rfl := endP_C he
  obtain ⟨h1, h2, h3⟩ := oneP_ok
  obtain ⟨f1, r1, k1⟩ := endP_trips h1 he L
  obtain ⟨B1, b1, b2⟩ := Fars.split hB
  obtain ⟨f2, r2, k2⟩ := lprog_cost _ oneL_ok (6 * r + m) b1
  obtain ⟨f3, r3, k3⟩ := steady (m + 14) r b2
  rw [show 6 * r + m + 40 = 6 * r + (m + 14 + 14) + 12 by omega, show 6 * r + m + 28 = 6 * r + (m + 14 + 14) by omega] at k2
  obtain ⟨f4, r4, k4⟩ := r2.trips k3
  obtain ⟨f5, r5, k5⟩ := r1.trips (Trips.add k2 k4)
  rw [h2] at k1
  refine ⟨_, f5 ∘ f4 ∘ f3, ?_, ?_, Trips.add k1 k5⟩
  · rw [h3]; omega
  · have := r5.comp (r4.comp r3)
    rwa [h3] at this

/-! ## The second one: a digit with the stock inside its marker

SecondStock.lean has the same digit for the small stock behind the second stock of the real run.  That file cannot be imported here (two names are the same), so the four strings are repeated. -/

def sm0 : List Bool := bs 18 0x2feaa
def sm1 : List Bool := bs 22 0x2feabf
def sm2 : List Bool := bs 8 0xaa
def sm3 : List Bool := bs 4 0xf
def smY : List Bool := bs 21 0xfbffe

theorem sm_ok : runS 0 [] sm0 pk .E = some (U 1 ++ sm1) ∧ isA (lrun trans 20000 0 sm1 pk .E) (cA ++ smY) = true ∧
    isR (lrun trans 20000 0 (Wr 1) smY .C) ((U 2 ++ (sm2 ++ Wn 1)) ++ [true]) = true ∧
    runS 0 [] sm2 pk .E = some (U 1 ++ (sm3 ++ Wn 1)) ∧ runS 0 [] (sm3 ++ Wn 2) pk .E = some (U 2 ++ sm0) := by decide +kernel

/-- One packet under a block of n + 1 words. -/
theorem W.under {S S' : List Bool} {g : Nat} {T T' : Tape} (h : V (app S T) (app (U g ++ S') T')) (n : Nat) :
    W (rep (n + 1) uL (app S T)) (rep (n + g) uL (app S' T')) := by
  have k := V.blk n h
  rw [← app_app, app_U, ← rep_add] at k
  exact ⟨_, rfl, k⟩

/-- Four packets: one crosses the stock, the block of the digit gets two words, the stock keeps its length. -/
theorem kept_one (n j : Nat) {B B' : Tape} (h : Far B B') :
    Trips 4 (rep (n + 1) uL (app sm0 (rep (j + 1) wL B))) (rep (n + 3) uL (app sm0 (rep (j + 1) wL B'))) := by
  obtain ⟨h0, h1, h1', h2, h3⟩ := sm_ok
  have k0 := W.under (carry h0 (Y := rep (j + 1) wL B) rfl) n
  have k1 := W.under (cross_sound h1 h1' j h) n
  have k2 := W.under (carry h2 (Y := app (Wn 1) (rep (j + 1) wL B')) rfl) (n + 1)
  have k3 := W.under (carry h3 (Y := rep (j + 1) wL B') rfl) (n + 1)
  have e : app (Wn 1) (app (Wn 1) (rep (j + 1) wL B')) = app (Wn 2) (rep (j + 1) wL B') := by simp only [app_Wn, ← rep_add]; congr 1; omega
  rw [← app_app (v := sm2)] at k1
  have k2 : W (rep (n + 2) uL (app sm2 (app (Wn 1) (rep (j + 1) wL B')))) (rep (n + 2) uL (app (sm3 ++ Wn 2) (rep (j + 1) wL B'))) := by
    rw [← app_app (v := sm3) (w := Wn 2), ← e, app_app (v := sm3)]; exact k2
  rw [Nat.add_comm 1 j] at k1
  exact ⟨_, k0, _, k1, _, k2, _, k3, rfl⟩

theorem kept (j : Nat) : ∀ (r n : Nat) {B B' : Tape}, Fars r B B' →
    Trips (4 * r) (rep (n + 1) uL (app sm0 (rep (j + 1) wL B))) (rep (n + 2 * r + 1) uL (app sm0 (rep (j + 1) wL B')))
  | 0, _, _, _, h => by cases h; rfl
  | r + 1, n, B, B', h => by
    obtain ⟨B1, h1, h2⟩ := h
    have := Trips.add (kept_one n j h1) (kept j r (n + 2) h2)
    rwa [show 4 + 4 * r = 4 * (r + 1) by omega, show n + 2 + 2 * r + 1 = n + 2 * (r + 1) + 1 by omega] at this

/-- The string left of the gap. -/
def twoS : List Bool := bs 576
    0xaafebfebbfbfebaeaababbfeabfeaabbfebaaffbfbfebaeabfeabfebaefeffbfbfaaeaeffbfabbfebaeaeaabaafebfaafffaafefffaabfafebfaaafeabffeabfbffffaafebfafeab

/-- It makes a stock after 1,907 packets. -/
def twoP : Plan := ⟨(List.flatten [gs 12, [.ink 2 io5], gs 6, [.ink 1 io6], gs 5, [.ink 1 io7], gs 10, [.ink 2 io8], gs 10, [.ink 2 io8], gs 11, [.go [1] 0, .lev 7 mo2],
    gs 4, [.ink 2 io0], gs 5, [.go [1] 0, .go [] 0, .go [] 0, .go [1, 1] 0, .go [] 0, .go [1, 1, 1, 1] 0, .ink 2 io9], gs 5, [.ink 2 io7], gs 4, [.ink 1 io3], gs 3, [.ink
    1 io3], gs 4, [.ink 1 io2, .go [] 0, .go [] 0, .ink 1 io0, .go [] 0, .go [] 0, .ink 2 io10, .go [] 0, .go [1] 0, .ink 1 io1], gs 17, [.go [1] 0, .lev 10 mo3], gs 10,
    [.lev 6 mo4, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 io11], gs 5, [.go [1, 1, 1] 0, .ink 2 io12], gs 7, [.go [] 1, .go [1] 3], gs 3]), .turn [1] (bs 146
    0x3ffeabfaaffbfbfaaeffbfbfeabfefeffaaff) (bs 140 0x7c7ffc07ff1fff01ffc7f07c1ffc7ffdfff) 0 (bs 140 0xaaaeabfefefeabbfefeffaaffbfbfeabfeb)⟩

theorem twoP_ok : twoP.ok twoS = true ∧ twoP.packets = 1907 ∧ levs twoP.prog = 3 := by decide +kernel

def twoL : List LOp := [
  .run [.go [] 0, .ink 1 io15] 12 (bs 10 0x3eb) 13,
  .run [.go [] 0] 12 (bs 30 0x2feaaaeb) 10]

theorem twoL_ok : lprog twoL twoP.endC 40 = some (U 2 ++ sm0, 39, 0, 0) := by decide +kernel

/-- **The stock is kept.**  l is the counter behind `twoS`, and its first block becomes a stock of m + 40 words.  For every r whose crossings the tape behind it answers, at least 256 r packets later there are
still m + 39 words. -/
theorem two_kept (r m : Nat) {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool} {L B : Tape}
    (he : endP twoP (m + 40) as b l = some (C, e, l')) (hB : Fars r (app e (encN l' L)) B) :
    ∃ t f, 256 * r + 1907 ≤ t ∧ Row 3 f ∧ Trips t (app twoS (encN l L)) (f (rep (2 * r + 2) uL (app sm0 (rep (m + 39) wL B)))) := by
  obtain rfl := endP_C he
  obtain ⟨h1, h2, h3⟩ := twoP_ok
  obtain ⟨f1, r1, k1⟩ := endP_trips h1 he L
  obtain ⟨f2, r2, k2⟩ := lprog_cost _ twoL_ok m (B := app e (encN l' L)) rfl
  have k3 := kept (m + 38) r 1 hB
  rw [← app_app, app_U] at k2
  obtain ⟨f4, r4, k4⟩ := r2.trips k3
  obtain ⟨f5, r5, k5⟩ := r1.trips (Trips.add k2 k4)
  rw [h2] at k1
  have k6 := Trips.add k1 k5
  rw [show 1 + 2 * r + 1 = 2 * r + 2 by omega] at k6
  refine ⟨_, f5 ∘ f4, ?_, ?_, k6⟩
  · rw [h3]; omega
  · have := r5.comp r4
    rwa [h3] at this

/-! ## The third one: every packet is passed on -/

def passS : List Bool := bs 16 0xbfeb

theorem passS_ok : lprog (startP 1 passS) passS 20 = some (passS, 20, 0, 1) ∧ lcost (startP 1 passS) = 1 := by decide +kernel

/-- r packets cross the stock.  It keeps its length, and no digit is made. -/
theorem pass_all (m : Nat) : ∀ (r : Nat) {B B' : Tape}, Fars r B B' →
    ∃ f, Row 0 f ∧ Trips r (app passS (rep (m + 20) wL B)) (f (app passS (rep (m + 20) wL B')))
  | 0, _, _, h => by cases h; exact ⟨id, .nil, rfl⟩
  | r + 1, B, B', h => by
    obtain ⟨B1, h1, h2⟩ := h
    obtain ⟨f1, r1, k1⟩ := lprog_cost _ passS_ok.1 m ⟨_, h1, rfl⟩
    obtain ⟨f2, r2, k2⟩ := pass_all m r h2
    obtain ⟨f3, r3, k3⟩ := r1.trips k2
    refine ⟨_, r3.comp r2, ?_⟩
    have := Trips.add k1 k3
    rwa [passS_ok.2, Nat.pow_zero, Nat.one_mul, Nat.add_comm] at this

end H60438

#print axioms H60438.one_slow
#print axioms H60438.two_kept
#print axioms H60438.pass_all
