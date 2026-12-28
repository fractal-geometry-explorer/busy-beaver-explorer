import Steady

/-!
# Strings made of the machine's own pieces: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  Steady.lean has a string left of a gap whose stock is used up at a steady rate.  The machine does not write any string it likes.  What it leaves right behind a string K is a fixed start,
and every digit that it sweeps on the way to the next gap leaves one of two short inert strings (`x4`, `x6`).

* `swept_calm`: what the sweep leaves of a digit, 4 or 6 cells behind its neighbour, becomes the inert string `x4` or `x6` and makes no stock.
* `slow_life`: if a program leads from the string right of a stock to one of the two slow rounds, the stock lasts: r rounds take at most 7 words for every new level, for every r.
* `piece_life`: a string S with a plan and such a program (`okRun`) turns the block behind it into a stock that lasts.  The strings themselves are in PieceRuns.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- What the sweep leaves of a digit, 4 and 6 cells behind its neighbour. -/
def m4 : List Bool := bs 26 0x2aafeab
def m6 : List Bool := bs 28 0xbfafeab

/-- What becomes of `m4` and `m6`. -/
def x4 : List Bool := bs 38 0x2feaeffaeb
def x6 : List Bool := bs 36 0xaaaeffaeb

/-- The inert strings that a program leaves, one behind the other. -/
def inks : List Op → List Bool
  | [] => []
  | .ink k I :: p => U k ++ I ++ inks p
  | _ :: p => inks p

/-- **A swept digit makes no stock.**  One inert piece is left of it, always the same. -/
theorem swept_calm : exec (planOf 400 m4).prog m4 = some [] ∧ inks (planOf 400 m4).prog = x4 ∧ levs (planOf 400 m4).prog = 0 ∧
    exec (planOf 400 m6).prog m6 = some [] ∧ inks (planOf 400 m6).prog = x6 ∧ levs (planOf 400 m6).prog = 0 := by decide +kernel

/-! ## Slow rounds -/

/-- The program l leads from C to one of the two slow rounds, if the stock has 1000 words for it. -/
def slowP (l : List LOp) (C : List Bool) : Bool := match lprog l C 1000 with
  | some (S, _) => S == BL 0 || S == botB
  | none => false

/-- **Such a stock lasts.**  After n words for the start, r rounds take q r words and make p r new levels, and q ≤ 7 p: so at most 7 words for every level, and every level makes the
next one four times as long. -/
theorem slow_life {l : List LOp} {C : List Bool} (h : slowP l C = true) : ∃ (X : List Bool) (n w v c p q e : Nat), 0 < p ∧ q ≤ 7 * p ∧
    ∀ (r m : Nat) {B B' : Tape}, Fars (c + e * r) B B' → ∃ t f, 4 ^ (p * r) ≤ 256 * t + 1 ∧ Row (v + p * r) f ∧
      Trips t (app C (rep (q * r + m + n) wL B)) (f (app X (rep (m + w) wL B'))) := by
  unfold slowP at h
  split at h
  · rename_i S x e
    obtain ⟨w, v, c⟩ := x
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain rfl := eq_of_beq h
      refine ⟨BL 0, 1009, w + 9, v, c, 2, 11, 1, by omega, by omega, fun r m B B' hB => ?_⟩
      obtain ⟨t, f, g, r1, k1⟩ := lifeA e r m (by rwa [Nat.one_mul] at hB)
      refine ⟨t, f, by omega, r1, ?_⟩
      rwa [show 11 * r + (m + 9) + 1000 = 11 * r + m + 1009 by omega, Nat.add_assoc m w 9] at k1
    · obtain rfl := eq_of_beq h
      exact ⟨botB, 1000, w, v, c, 4, 27, 5, by omega, by omega, fun r m B B' hB => lifeB e r m hB⟩
  · cases h

/-! ## From the gap to the rounds -/

theorem endP_C {P : Plan} {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool} (he : endP P m as b l = some (C, e, l')) : C = P.endC := by
  unfold endP at he
  unfold Plan.endC
  split at he
  · rename_i hf
    rw [hf]
    obtain ⟨l1, -, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨l2, -, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨l3, -, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨e1, -, he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨l4, -, he⟩ := Option.map_eq_some_iff.mp he
    exact (congrArg Prod.fst he).symm
  · cases he

/-- A string, its plan, and the program from the right end of the new stock to the rounds.  The plan ends with a stock: only then `endC` is not empty. -/
abbrev Run := List Bool × Plan × List LOp

def okRun (x : Run) : Bool := x.2.1.ok x.1 && (slowP x.2.2 x.2.1.endC && x.2.1.endC != [])

/-- **From the gap to the slow rounds.**  A string S stands left of a gap, a counter l behind it, and the block at the start of l becomes a stock (`endP`).  The stock then lasts:
r rounds make p r new levels and take q r words, q ≤ 7 p, for every r for which the stock is long enough and the tape behind it answers the crossings (`Fars`). -/
theorem piece_life {x : Run} (hx : okRun x = true) : ∃ (X : List Bool) (n w v c p q k : Nat), 0 < p ∧ q ≤ 7 * p ∧
    ∀ (r m : Nat) {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool} {L B : Tape},
      endP x.2.1 (q * r + m + n) as b l = some (C, e, l') → Fars (c + k * r) (app e (encN l' L)) B →
      ∃ t f, 4 ^ (p * r) ≤ 256 * t + 1 ∧ Row (v + p * r) f ∧ Trips t (app x.1 (encN l L)) (f (app X (rep (m + w) wL B))) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hx
  replace h2 := (Bool.and_eq_true_iff.mp h2).1
  obtain ⟨X, n, w, v, c, p, q, k, hp, hq, H⟩ := slow_life h2
  refine ⟨X, n, w, levs x.2.1.prog + v, c, p, q, k, hp, hq, fun r m as b l l' C e L B he hB => ?_⟩
  obtain rfl := endP_C he
  obtain ⟨f1, r1, k1⟩ := endP_trips h1 he L
  obtain ⟨t, f, g, r2, k2⟩ := H r m hB
  obtain ⟨f3, r3, k3⟩ := r1.trips k2
  refine ⟨_, _, ?_, Nat.add_assoc _ v (p * r) ▸ r3.comp r2, Trips.add k1 k3⟩
  have := Nat.mul_le_mul (Nat.one_le_pow (levs x.2.1.prog) 4 (by omega)) (Nat.le_refl t)
  omega

end H60438

#print axioms H60438.swept_calm
#print axioms H60438.piece_life
