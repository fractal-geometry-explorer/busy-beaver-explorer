import AnyStock

/-!
# The machine's second stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written; the strings are read off an exact run, and Lean checks every use of them.  `second_stock` (LongRun.lean) ends with a stock of
2,287,789 = 11 * 207980 + 9 words, the string `e2` and the counter `gamma` on its left.  `second_answers`: that tape answers all the
207,980 packets that cross the stock in the rounds of the first kind.  Behind the stock a few digits form, and behind them a smaller stock
of 762,592 words, which sits inside the marker of a digit.
-/

namespace H60438

open TM TM.MR It

set_option maxRecDepth 40000

/-- The string left of the second stock. -/
def e2 : List Bool :=
  [true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
   true, true, true, true, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true,
   true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, false,
   true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true,
   false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
   true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
   true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
   true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true,
   false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
   true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false,
   true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
   true, true, false, true, false, true, false, true, false, true, false, true, false, true]

/-- The counter left of the second stock. -/
def gamma : List It :=
  [.lev 3 1143890, .ink 0, .lev 1 285963, .lev 3 71490, .ink 0, .lev 0 17865, .lev 2 4466, .ink 0, .lev 0 1109, .lev 0 277,
   .ink 0, .lev 2 62, .lev 0 15, .zone 5 1572808 3]

/-- The string left of the second stock from its 30th crossing on. -/
def passX : List Bool := [true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true]
/-- The string left of the small stock. -/
def passY : List Bool := [true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false,
    true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- The markers of the two digits, and the two inert strings, in between. -/
def mkZ : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true], [true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true],
    [true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]⟩
def mkY : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true], [true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]⟩
def inZ : List Bool := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true]
def inY' : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true]
/-- What a crossing leaves right of the small stock. -/
def inY : List Bool := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, false]

/-- The marker that holds a small stock, at its four digits. -/
def inW0 : List Bool := [false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true]
def inW1 : List Bool := [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true]
def inW2 : List Bool := [false, true, false, true, false, true, false, true]
def inW3 : List Bool := [true, true, true, true]
/-- The string at which the small stock begins. -/
def startIn : List Bool := [true, true, false, true, false, true, false, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true]

/-- The end of the small stock that forms behind the second stock. -/
def endIn : EndData where
  words := 0
  progA := [.go [] 0]
  strA := [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true]
  restF := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true]
  progC := [.go [] 0, .go [] 0]
  used := 1
  fin := U 3 ++ inW0

theorem endIn_ok : endIn.okFrom startIn = true := by decide +kernel

theorem in0 : runS 0 [] inW0 pk .E = some (U 1 ++ inW1) := by decide +kernel
theorem in1 : isA (lrun trans 20000 0 inW1 pk .E) (cA ++ inY) = true ∧
    isR (lrun trans 20000 0 (Wr 1) inY .C) ((U 2 ++ (inW2 ++ Wn 1)) ++ [true]) = true := by decide +kernel
theorem in2 : runS 0 [] inW2 pk .E = some (U 1 ++ (inW3 ++ Wn 1)) := by decide +kernel
theorem in3 : runS 0 [] (inW3 ++ Wn 2) pk .E = some (U 2 ++ inW0) := by decide +kernel

/-- One packet under a block of n + 1 words. -/
theorem W.blk {S S' : List Bool} {g : Nat} {T T' : Tape} (h : V (app S T) (app (U g ++ S') T')) (n : Nat) :
    W (rep (n + 1) uL (app S T)) (rep (n + g) uL (app S' T')) := by
  have k := V.blk n h
  rw [← app_app, app_U, ← rep_add] at k
  exact ⟨_, rfl, k⟩

/-- **A digit with a stock inside its marker**: of four packets one crosses the small stock, and the stock keeps its length. -/
theorem lev_in (n j : Nat) {B B' : Tape} (h : Far B B') :
    Trips 4 (rep (n + 1) uL (app inW0 (rep (j + 1) wL B))) (rep (n + 3) uL (app inW0 (rep (j + 1) wL B'))) := by
  have k0 := W.blk (carry in0 (Y := rep (j + 1) wL B) rfl) n
  have k1 := W.blk (cross_sound in1.1 in1.2 j h) n
  have k2 := W.blk (carry in2 (Y := app (Wn 1) (rep (j + 1) wL B')) rfl) (n + 1)
  have k3 := W.blk (carry in3 (Y := rep (j + 1) wL B') rfl) (n + 1)
  have e : app (Wn 1) (app (Wn 1) (rep (j + 1) wL B')) = app (Wn 2) (rep (j + 1) wL B') := by simp only [app_Wn, ← rep_add]; congr 1; omega
  rw [← app_app (v := inW2)] at k1
  have k2 : W (rep (n + 2) uL (app inW2 (app (Wn 1) (rep (j + 1) wL B')))) (rep (n + 2) uL (app (inW3 ++ Wn 2) (rep (j + 1) wL B'))) := by
    rw [← app_app (v := inW3) (w := Wn 2), ← e, app_app (v := inW3)]; exact k2
  rw [Nat.add_comm 1 j] at k1
  exact ⟨_, k0, _, k1, _, k2, _, k3, rfl⟩

theorem Ans.lev_in (j : Nat) : ∀ {k : Nat} (n : Nat) {B : Tape}, FAns k B → Ans (4 * k) (rep (n + 1) uL (app inW0 (rep (j + 1) wL B)))
  | 0, n, B, _ => ⟨_, rfl⟩
  | k + 1, n, B, ⟨B', B1, h1, h2⟩ => by
    rw [Nat.mul_succ, Nat.add_comm]
    exact Ans.add (H60438.lev_in n j h1) (Ans.lev_in j (n + 2) ⟨B', h2⟩)

theorem Ans.row {l : Nat} {f : Tape → Tape} (hf : Row l f) {k : Nat} {T : Tape} : Ans k T → Ans (4 ^ l * k) (f T)
  | ⟨_, h⟩ => by obtain ⟨f', _, h'⟩ := hf.trips h; exact ⟨_, h'⟩

/-- Takes k words u and the string M off the front. -/
def cut (k : Nat) (M : List Bool) (p : List Bool × List It) : Option (List Bool × List It) := (splitPre (U k ++ M) p.1).map fun S => (S, p.2)

theorem cut_sound {k : Nat} {M : List Bool} {p q : List Bool × List It} (h : cut k M p = some q) (L : Tape) :
    app p.1 (encN p.2 L) = rep k uL (app M (app q.1 (encN q.2 L))) := by
  obtain ⟨S, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [splitPre_sound _ _ _ h1, ← app_app, ← app_app, app_U]

/-- The whole computation: 29 crossings, the string `passX`, 13 trips, a digit with 15 words, 4 trips, an inert string, 16 trips, a digit
with 10 words, 3 trips, an inert string, and then the small stock, whose own left string `passY` hands every packet on to a counter that
takes 3,248 of them. -/
def chain2 : Option (List It) :=
  (iter farC 29 e2 gamma).bind fun p => (cut 0 passX p).bind fun p => (iter tripC 13 p.1 p.2).bind fun p =>
  (cut 15 mkZ.m0 p).bind fun p => (iter tripC 4 p.1 p.2).bind fun p => (cut 2 inZ p).bind fun p =>
  (iter tripC 16 p.1 p.2).bind fun p => (cut 10 mkY.m0 p).bind fun p => (iter tripC 3 p.1 p.2).bind fun p =>
  (cut 1 inY' p).bind fun p => if p.1 = startIn then
    (endE endIn 762592 [1] 0 p.2).bind fun p => if p.1 = passY then itN 3248 p.2 else none
  else none

theorem marks_ok : mkZ.ok = true ∧ mkY.ok = true ∧ inkOk inZ = true ∧ inkOk inY' = true ∧
    runG .C 0 [1] passX cA .A = some (tl ++ passX) ∧ runG .C 0 [1] passY cA .A = some (tl ++ passY) := by decide +kernel

/-- **If the computation succeeds, the tape left of the second stock answers all its 207,980 crossings.** -/
theorem second_answers (h : chain2.isSome = true) (L : Tape) : FAns 207980 (app e2 (encN gamma L)) := by
  obtain ⟨c, h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := marks_ok
  obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p3, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p4, h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p5, h5, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p6, h6, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p7, h7, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p8, h8, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p9, h9, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p10, h10, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hs
    obtain ⟨p11, h11, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hy
      -- from the counter outwards
      have b1 : Ans 3248 (encN p11.2 L) := ⟨_, itN_trips _ _ _ h L⟩
      have b2 : FAns 3248 (app p11.1 (encN p11.2 L)) := by rw [hy]; exact FAns.pass a6 b1
      obtain ⟨t, f, ht, hf, k⟩ := endE_sound endIn_ok (e := p11.1) (l' := p11.2) h11 L
      have b3 : Ans 12992 (app endIn.fin (rep 762592 wL (app p11.1 (encN p11.2 L)))) := by
        have := Ans.lev_in 762591 2 b2
        rw [show endIn.fin = U 3 ++ inW0 from rfl, ← app_app, app_U]; exact this
      have b4 : Ans 12989 (app p10.1 (encN p10.2 L)) := by
        rw [hs]
        have e : 4 ^ (levs endIn.progA + levs endIn.progC) = 1 := by decide
        have := Ans.row hf b3
        rw [e, Nat.one_mul] at this
        exact Ans.mono (by omega) (Ans.add k this)
      have b5 : Ans 12992 (app p8.1 (encN p8.2 L)) := by
        have := Ans.ink a4 0 b4
        rw [← cut_sound h10 L] at this
        exact Ans.add (trips_iter L 3 h9) this
      have b6 : Ans 51981 (app p6.1 (encN p6.2 L)) := by
        have := Ans.lev a2 9 b5
        rw [← cut_sound h8 L] at this
        exact Ans.mono (by omega) (Ans.add (trips_iter L 16 h7) this)
      have b7 : Ans 51985 (app p4.1 (encN p4.2 L)) := by
        have := Ans.ink a3 1 b6
        rw [← cut_sound h6 L] at this
        exact Ans.add (trips_iter L 4 h5) this
      have b8 : Ans 207951 (app p2.1 (encN p2.2 L)) := by
        have := Ans.lev a1 14 b7
        rw [← cut_sound h4 L] at this
        exact Ans.mono (by omega) (Ans.add (trips_iter L 13 h3) this)
      have b9 := FAns.pass a5 b8
      rw [show app passX (app p2.1 (encN p2.2 L)) = app p1.1 (encN p1.2 L) from (cut_sound h2 L).symm] at b9
      exact FAns.add (fars_iter L 29 h1) b9
    · cases h
  · cases h

/-- A checkpoint with v new levels and a stock over a tape that answers: how many steps the stock is good for. -/
theorem run_on {v q s1 : Nat} {f : Tape → Tape} {B : Tape} (r1 : Row v f) (hB : FAns (q + 1) B)
    (k1 : steps s1 init = some (ckpt (f (app (BL 0) (rep (11 * (q + 1) + 9) wL B))))) :
    ∃ s c, 4 ^ (v + 2 * q) ≤ s ∧ steps s init = some c := by
  obtain ⟨B', hB⟩ := hB
  obtain ⟨t, f2, g2, -, k2⟩ := roundsA (q + 1) 0 hB
  rw [Nat.zero_add] at k2
  obtain ⟨f3, -, k3⟩ := r1.trips k2
  obtain ⟨s2, hs, k4⟩ := Trips.steps k3
  refine ⟨s1 + s2, _, ?_, steps_seq trans k1 k4⟩
  rw [show 2 * (q + 1) = 2 * q + 2 by omega, Nat.pow_add] at g2
  have h2 := Nat.mul_le_mul_left (4 ^ v) (show 4 ^ (2 * q) ≤ t by omega)
  rw [← Nat.pow_add] at h2
  exact Nat.le_trans h2 (Nat.le_trans hs (Nat.le_add_left _ _))

end H60438

#print axioms H60438.second_answers
