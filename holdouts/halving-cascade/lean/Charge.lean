import TidyNine

/-!
# A conserved charge: why one irregular place in the signal need not die out

The walls of a row learn only a word of two letters, `b` (written `true`) and `a` (`false`).  Give `b` the charge 1, `a` the charge −1, a wall `11`
the charge −1, the walls `00` and `1111` the charge 1, and count modulo 3.  A pair `01` of ground turns the letters round, so each charge gets
a sign: the parity of what stands to the right.  **For every row of such walls, of any length, and every word of letters: what comes out on the right has the
charge of what went in (up to the sign of the row) plus the change of the charge of the walls** (`charge`), as long as the walls keep some ground
between them (`Run`; two walls that meet can break it).

The tidy signal `bbbaaa…` has charge 0 in every period.  So a disturbance of the signal whose charge is not 0 modulo 3 cannot vanish in a row
of walls that ends up as it was: something of charge not 0 comes out at the far end (`charge_comes_out`).  Only neutral disturbances can be tidied away.
-/

namespace Tidy

open TM

/-- The three kinds of wall. -/
inductive Wall
  | ones | zeros | four
  deriving DecidableEq

namespace Wall

/-- The cells, with the piece of ground that makes a whole number of pairs on both sides: `11`, `00`, `1111`. -/
def cells : Wall → List Bool
  | ones => [false, true, true, false, true]
  | zeros => [false, true, false, false, true]
  | four => [false, true, true, true, true, false, true]

/-- What a letter does: pairs of ground on the left (2 before), the wall, pairs on the right (1 before), letters handed on. -/
def tab : Wall → Bool → Nat × Wall × Nat × List Bool
  | ones, true => (2, zeros, 1, [])
  | ones, false => (1, ones, 2, [false, false])
  | zeros, true => (2, ones, 1, [false])
  | zeros, false => (2, four, 0, [])
  | four, true => (3, ones, 1, [])
  | four, false => (1, ones, 3, [false, false, true])

end Wall

/-- A row of walls: pairs of ground, a wall and its two pairs of ground, and so on; at the end pairs of ground. -/
inductive Walls
  | fin (n : Nat)
  | wall (m : Nat) (k : Wall) (r : Walls)

namespace Walls

/-- One pair of ground at the front is replaced by `c` pairs. -/
def grow (c : Nat) : Walls → Option Walls
  | fin (n + 1) => some (fin (n + c))
  | wall (m + 1) k r => some (wall (m + c) k r)
  | _ => none

/-- Ground turns a letter round, pair by pair. -/
def turn (n : Nat) (x : Bool) : Bool := x ^^ (n % 2 == 1)

/-- `Run r xs r' ys`: the row `r` takes the letters `xs`, is then `r'`, and has handed on the letters `ys`. -/
inductive Run : Walls → List Bool → Walls → List Bool → Prop
  | nil (r : Walls) : Run r [] r []
  | fin {n : Nat} {x : Bool} {xs ys : List Bool} {r' : Walls} (t : Run (fin n) xs r' ys) : Run (fin n) (x :: xs) r' (turn n x :: ys)
  | wall {m : Nat} {k : Wall} {r r₁ r₂ r' : Walls} {x : Bool} {xs ys zs : List Bool}
      (h : Run r (k.tab (turn m x)).2.2.2 r₁ ys) (g : grow (k.tab (turn m x)).2.2.1 r₁ = some r₂)
      (t : Run (wall (m + (k.tab (turn m x)).1) (k.tab (turn m x)).2.1 r₂) xs r' zs) :
      Run (wall (m + 2) k r) (x :: xs) r' (ys ++ zs)

/-! ## The charge -/

/-- The charge of a word: the number of `b` less the number of `a`. -/
def chi : List Bool → Int
  | [] => 0
  | true :: xs => 1 + chi xs
  | false :: xs => -1 + chi xs

/-- The charge of a wall. -/
def _root_.Tidy.Wall.q : Wall → Int
  | .ones => -1
  | _ => 1

/-- Does the row turn the charge of the letters round? -/
def odd : Walls → Bool
  | fin n => n % 2 == 1
  | wall m k r => (m % 2 == 1) ^^ (k == .four) ^^ odd r

/-- `v` with the sign `s`. -/
def sg (s : Bool) (v : Int) : Int := if s then -v else v

/-- The charge of the walls of a row, each with the sign of what stands to its right. -/
def P : Walls → Int
  | fin _ => 0
  | wall _ k r => sg r.odd k.q + P r

theorem chi_append (xs ys : List Bool) : chi (xs ++ ys) = chi xs + chi ys := by
  induction xs with
  | nil => simp [chi]
  | cons x xs ih => cases x <;> simp only [List.cons_append, chi, ih] <;> omega

theorem par (m c : Nat) : ((m + c) % 2 == 1) = ((m % 2 == 1) ^^ (c % 2 == 1)) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rcases Nat.mod_two_eq_zero_or_one c with h' | h' <;>
    simp [Nat.add_mod, h, h']

theorem grow_charge {c : Nat} {r r' : Walls} (h : grow c r = some r') : P r' = P r ∧ r'.odd = (r.odd ^^ !(c % 2 == 1)) := by
  cases r with
  | fin n =>
    cases n with
    | zero => simp [grow] at h
    | succ n =>
      simp only [grow, Option.some.injEq] at h; subst h
      refine ⟨rfl, ?_⟩
      simp only [odd, par]; cases (n % 2 == 1) <;> cases (c % 2 == 1) <;> rfl
  | wall m k r =>
    cases m with
    | zero => simp [grow] at h
    | succ m =>
      simp only [grow, Option.some.injEq] at h; subst h
      refine ⟨rfl, ?_⟩
      simp only [odd, par]; cases (m % 2 == 1) <;> cases (c % 2 == 1) <;> cases (k == Wall.four) <;> cases r.odd <;> rfl

/-- **The charge is conserved modulo 3**, for every row and every word of letters. -/
theorem charge {r r' : Walls} {xs ys : List Bool} (h : Run r xs r' ys) :
    r'.odd = r.odd ∧ ∃ z : Int, chi ys = sg r.odd (chi xs) + (P r' - P r) + 3 * z := by
  induction h with
  | nil r => exact ⟨rfl, 0, by cases r.odd <;> simp [sg, chi]⟩
  | @fin n x xs ys r' _ ih =>
    obtain ⟨h₁, z, hz⟩ := ih
    refine ⟨h₁, z, ?_⟩
    simp only [odd, P] at hz ⊢
    cases x <;> cases hn : (n % 2 == 1) <;> simp only [hn, turn, sg, chi, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at hz ⊢ <;> omega
  | @wall m k r r₁ r₂ r' x xs ys zs _ g _ ih₁ ih₂ =>
    obtain ⟨h₁, z₁, hz₁⟩ := ih₁
    obtain ⟨h₂, z₂, hz₂⟩ := ih₂
    obtain ⟨gP, go⟩ := grow_charge g
    rw [h₁] at go
    rw [chi_append, hz₁, hz₂, h₂]
    simp only [odd, P, gP, go, par]
    generalize r.odd = s
    generalize P r = p at *
    generalize P r₁ = p₁ at *
    generalize P r' = p' at *
    cases k <;> cases x <;> cases hm : (m % 2 == 1) <;> cases s <;>
      (refine ⟨by simp [Wall.tab, turn, hm] <;> rfl, ?_⟩
       simp only [Wall.tab, turn, hm, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false]
       simp [Wall.q, sg, chi]
       first
       | exact ⟨z₁ + z₂, by omega⟩
       | exact ⟨z₁ + z₂ + 1, by omega⟩
       | exact ⟨z₁ + z₂ - 1, by omega⟩)

/-- **A charged disturbance comes out.**  If the walls have the same charge before and after, a word whose charge is not a multiple of 3 makes the
row hand on a word whose charge is not a multiple of 3.  So what comes out is not a whole number of periods `bbbaaa`. -/
theorem charge_comes_out {r r' : Walls} {xs ys : List Bool} (h : Run r xs r' ys) (hP : P r' = P r) (hx : ¬ (3 : Int) ∣ chi xs) :
    ¬ (3 : Int) ∣ chi ys := by
  obtain ⟨-, z, hz⟩ := charge h
  cases hs : r.odd <;> simp only [hs, sg, hP, ite_true, ite_false, Bool.false_eq_true] at hz <;> omega

/-- Two words that bring a row from the same state into the same state: the charges that come out differ by as much as those that went in. -/
theorem charge_diff {r r' : Walls} {xs xs' ys ys' : List Bool} (h : Run r xs r' ys) (h' : Run r xs' r' ys') :
    ∃ z : Int, chi ys - chi ys' = sg r.odd (chi xs - chi xs') + 3 * z := by
  obtain ⟨-, z, hz⟩ := charge h
  obtain ⟨-, z', hz'⟩ := charge h'
  refine ⟨z - z', ?_⟩
  cases hs : r.odd <;> simp only [hs, sg, ite_true, ite_false, Bool.false_eq_true] at hz hz' ⊢ <;> omega

/-! ## The machine does it -/

/-- One pair of ground. -/
def pair : List Bool := [false, true]

/-- The tape of a row, `T` behind it. -/
def tape (T : Tape) : Walls → Tape
  | fin n => rep n pair T
  | wall m k r => rep m pair (app (k.cells ++ rep' 2) (tape T r))
where
  /-- `n` pairs as a word. -/
  rep' : Nat → List Bool
    | 0 => []
    | n + 1 => pair ++ rep' n

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (b a f : Q)

/-- A letter as a state. -/
def st (x : Bool) : Q := if x then b else a

/-- The finite check: ground turns letters round, and each wall does what the table says. -/
def wallsOk : Bool :=
  [true, false].all fun x => decide (feed δ f 40 pair [st b a x] = some (pair, [st b a !x])) &&
    [Wall.ones, .zeros, .four].all fun k =>
      decide (feed δ f 200 (tape.rep' 2 ++ k.cells ++ tape.rep' 2) [st b a x]
        = some (tape.rep' (k.tab x).1 ++ (k.tab x).2.1.cells ++ tape.rep' (1 + (k.tab x).2.2.1), (k.tab x).2.2.2.map (st b a)))

variable {δ b a f}

omit [DecidableEq Q] in
theorem seq_one {x : Q} {T T' : Tape} (h : Seq δ f [x] T T') : Ans δ f x T T' := by
  cases h with
  | cons h t => cases t; exact h

theorem app_rep' (n : Nat) (T : Tape) : app (tape.rep' n) T = rep n pair T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tape.rep', app_append, ih]; rfl

theorem rep_add' (m n : Nat) (T : Tape) : rep (m + n) pair T = rep m pair (rep n pair T) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; show app pair _ = app pair _; rw [ih]

theorem turn_succ (n : Nat) (x : Bool) : turn (n + 1) x = turn n (!x) := by
  simp only [turn, par]; cases x <;> cases (n % 2 == 1) <;> rfl

theorem pairs_ans (hw : wallsOk δ b a f = true) (n : Nat) {x : Bool} {T T' : Tape} (h : Ans δ f (st b a (turn n x)) T T') :
    Ans δ f (st b a x) (rep n pair T) (rep n pair T') := by
  induction n generalizing x with
  | zero => simpa [turn] using h
  | succ n ih =>
    rw [turn_succ] at h
    have hp : feed δ f 40 pair [st b a x] = some (pair, [st b a !x]) := by
      simp only [wallsOk, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq] at hw
      cases x
      · exact hw.2.1.1
      · exact hw.1.1
    exact seq_one (feed_sound hp (.cons (ih h) (.nil _)))

theorem wall_ok (hw : wallsOk δ b a f = true) (k : Wall) (x : Bool) :
    feed δ f 200 (tape.rep' 2 ++ k.cells ++ tape.rep' 2) [st b a x]
      = some (tape.rep' (k.tab x).1 ++ (k.tab x).2.1.cells ++ tape.rep' (1 + (k.tab x).2.2.1), (k.tab x).2.2.2.map (st b a)) := by
  simp only [wallsOk, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq] at hw
  cases x <;> cases k
  · exact hw.2.1.2.1
  · exact hw.2.1.2.2.1
  · exact hw.2.1.2.2.2.1
  · exact hw.1.2.1
  · exact hw.1.2.2.1
  · exact hw.1.2.2.2.1

theorem grow_tape {c : Nat} {r r' : Walls} (h : grow c r = some r') (T : Tape) :
    rep (1 + c) pair (tape T r) = rep 2 pair (tape T r') := by
  cases r with
  | fin n =>
    cases n with
    | zero => simp [grow] at h
    | succ n =>
      simp only [grow, Option.some.injEq] at h; subst h
      simp only [tape, ← rep_add']; congr 1; omega
  | wall m k r =>
    cases m with
    | zero => simp [grow] at h
    | succ m =>
      simp only [grow, Option.some.injEq] at h; subst h
      simp only [tape, ← rep_add']; congr 1; omega

/-- **The machine runs through the row as `Run` says**, whatever stands behind it, if that answers the letters handed on. -/
theorem run_sound (hw : wallsOk δ b a f = true) {r r' : Walls} {xs ys : List Bool} (h : Run r xs r' ys) :
    ∀ {T T' : Tape}, Seq δ f (ys.map (st b a)) T T' → Seq δ f (xs.map (st b a)) (tape T r) (tape T' r') := by
  induction h with
  | nil r => intro T T' hT; cases hT; exact .nil _
  | @fin n x xs ys r' _ ih =>
    intro T T' hT
    cases hT with
    | cons h t => exact .cons (pairs_ans hw n h) (ih t)
  | @wall m k r r₁ r₂ r' x xs ys zs _ g _ ih₁ ih₂ =>
    intro T T' hT
    rw [List.map_append] at hT
    obtain ⟨T₁, h₁, h₂⟩ := hT.split
    have e := pairs_ans hw m (seq_one (feed_sound (wall_ok hw k (turn m x)) (ih₁ h₁)))
    refine .cons ?_ (ih₂ h₂)
    simp only [tape, app_append, app_rep', rep_add', ← grow_tape g] at e ⊢
    exact e

end Walls

/-! ## The nine machines -/

open Core Nine Walls

theorem H5380_walls : wallsOk H5380 .E .C .D = true := by decide +kernel
theorem H173888_walls : wallsOk H173888 .F .D .E = true := by decide +kernel
theorem H129932_walls : wallsOk H129932 .B .A .F = true := by decide +kernel
theorem H25733_walls : wallsOk (mir H25733) .C .B .A = true := by decide +kernel
theorem H111043_walls : wallsOk H111043 .A .F .E = true := by decide +kernel
theorem H78071_walls : wallsOk H78071 .E .D .C = true := by decide +kernel
theorem H51276_walls : wallsOk H51276 .B .A .F = true := by decide +kernel
theorem H144929_walls : wallsOk (mir H144929) .D .C .B = true := by decide +kernel

#print axioms charge
#print axioms run_sound
#print axioms H144929_walls

end Tidy
