import Build
import WallData
import TM.SameTable

/-!
# The machine never halts, and neither does the other holdout with the same table

`wall` is an automaton that reads the word of `Words.lean` from the far end of the tape.  `wall_ok` (compiled
evaluation) says that it passes the check of `Cert.lean`, so the machine never halts from any word it accepts, and that
it accepts one word of the run from blank tape started in state A and one of the run started in state F.  Those runs
are the two holdouts 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA and (in a mirror)
1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD.
-/

set_option autoImplicit false

namespace H49956

open TM

/-- A digit of `wallData`. -/
def digit (c : UInt8) : Nat :=
  let c := c.toNat
  if c == 95 then 63 else if c == 45 then 62 else if c < 58 then c - 48 else if c < 91 then c - 55 else c - 61

/-- Read `wallData`: seven characters for a state, line ends skipped. -/
def decode (s : String) : Dfa := Id.run do
  let mut t := #[]
  let mut acc := #[]
  let mut k := 0
  let mut v := 0
  for c in s.toUTF8 do
    if c != 10 then
      if k == 6 then
        acc := acc.push (c == 49); k := 0
      else
        v := 64 * v + digit c
        if k == 2 || k == 5 then
          t := t.push v; v := 0
        k := k + 1
  return ⟨t, acc⟩

def wall : Dfa := decode wallData

/-- The word on the tape after 22047 steps. -/
def word₀ : List Bool := "110110110110110110110110110111001110001110001100111000111000110011100011100000111100001110000010101010111010111011101110111010101011".toList.map (· == '1')

/-- The word on the tape after 10804 steps, started in state F. -/
def word₁ : List Bool := "11011011011011011011011011011100101001101111011000001100000011001111110100000010001000111111111111111011".toList.map (· == '1')

/-- The certificate, by compiled evaluation: the set is closed and holds the words of both starts. -/
theorem wall_ok : (Dfa.closed wall (Dfa.build wall) &&
    (wall.ok (wall.run 0 word₀) && wall.ok (wall.run 0 word₁))) = true := by native_decide

/-- The cells of a word. -/
def bits : List Bool → List Bool
  | [] => []
  | x :: w => x :: true :: bits w

theorem eR_app (w : List Bool) : eR w = app (bits w) blank := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [eR, bits, ih]

/-- Equality of two list configurations up to blanks at the ends. -/
def same (c d : FCfg St) : Bool :=
  let z (a b : List Bool) := (List.range (max a.length b.length)).all fun i => a.getD i false == b.getD i false
  c.st == d.st && z c.l d.l && z c.r d.r

theorem app_get (w : List Bool) (i : Nat) : app w blank i = w.getD i false := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => cases i <;> simp [cons, ih]

theorem same_ok {c d : FCfg St} (h : same c d = true) : c.toCfg = d.toCfg := by
  simp only [same, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  have key : ∀ a b : List Bool, (∀ i, i < max a.length b.length → a.getD i false = b.getD i false) →
      app a blank = app b blank := by
    intro a b h
    funext i
    rw [app_get, app_get]
    by_cases hi : i < max a.length b.length
    · exact h i hi
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)]
  simp only [FCfg.toCfg, h₁, key _ _ h₂, key _ _ h₃]

/-- `conf w` as lists, for a word `w` that ends in 1. -/
def start (w : List Bool) : FCfg St := ⟨[], bits (false :: w.reverse), .C⟩

theorem start_eq {w v : List Bool} (h : w.reverse = true :: v) : (start w).toCfg = conf w := by
  have e : conf w = ev w.reverse := by unfold conf; rw [h]
  rw [e, ev, eR_app]; rfl

/-- `n` steps from blank tape in state `q` lead to the word `w`. -/
def leads (q : St) (n : Nat) (w : List Bool) : Bool :=
  w.reverse.head? == some true &&
    match fsteps n (FCfg.blank q) with | some c => same c (start w) | none => false

theorem reaches {q : St} {n : Nat} {w : List Bool} (h : leads q n w = true) :
    steps n (blankCfg q) = some (conf w) := by
  simp only [leads, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  cases e : fsteps n (FCfg.blank q) with
  | none => rw [e] at h₂; cases h₂
  | some c =>
    rw [e] at h₂
    cases r : w.reverse with
    | nil => rw [r] at h₁; cases h₁
    | cons x v =>
      rw [r] at h₁; cases h₁
      rw [← start_eq r, ← same_ok h₂]
      exact blank_reaches trans e

/-- A run that reaches a word of the closed set never halts. -/
theorem never {q : St} {n : Nat} {w : List Bool} (h : leads q n w = true) (hw : wall.Mem w) :
    ¬ Halts trans (blankCfg q) := by
  have H := wall_ok
  simp only [Bool.and_eq_true] at H
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun m => n ≤ m)
    (fun k => ⟨k + n, by omega, by omega⟩) fun m hm => ?_)
  obtain ⟨c, hc⟩ := Dfa.runs H.1 hw (m - n)
  exact ⟨c, by rw [show m = n + (m - n) by omega]; exact steps_seq trans (reaches h) hc⟩

/-- **1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA never halts from blank tape.** -/
theorem never_halts : ¬ HaltsFromBlank := by
  have H := wall_ok
  simp only [Bool.and_eq_true] at H
  exact never (q := .A) (n := 22047) (w := word₀) (by decide +kernel) H.2.1

/-- The same table started in state F. -/
theorem never_halts_F : ¬ Halts trans (blankCfg .F) := by
  have H := wall_ok
  simp only [Bool.and_eq_true] at H
  exact never (q := .F) (n := 10804) (w := word₁) (by decide +kernel) H.2.2

/-- The transition table of 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD. -/
def trans' : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .C)
  | .B, false => some (true, .L, .A)
  | .B, true => none
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .L, .A)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .L, .E)
  | .E, false => some (false, .R, .F)
  | .E, true => some (true, .R, .E)
  | .F, false => some (true, .L, .B)
  | .F, true => some (true, .R, .D)

/-- The renaming of the states; left and right are exchanged as well. -/
def ren : St → St
  | .A => .C | .B => .D | .C => .E | .D => .F | .E => .B | .F => .A

/-- **1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD never halts from blank tape.** -/
theorem never_halts' : ¬ Halts trans' (blankCfg .A) := fun h =>
  never_halts_F ((halts_mirror trans trans' ren (by intro q b; cases q <;> cases b <;> rfl) .F).1 h)

end H49956

#print axioms H49956.never_halts
#print axioms H49956.never_halts'
