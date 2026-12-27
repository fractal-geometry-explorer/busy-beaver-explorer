import RightEnd
import Trip

/-!
# One visit to the whole tape

The tape to the right of the head is a row of tokens and walls, then some cells that are no piece, then blank tape.  `trip` follows
the rules of `Trip.lean`; where a row ends too early for them, or a bad meeting stands in front of `mirrored`, `wallH` or `wallJ`,
the machine itself is run on the cells from there to the end of the tape (`runEnd` of `RightEnd.lean`).  So no table of endings is
needed.  `parse` cuts the cells into pieces again.  It needs no proof, since `cut` compares the cells.

`whole_visit`: if `visitRow` gives an answer, the machine does the same, whatever is on the left of the head.
-/

namespace H124153

open TM Piece

def Piece.cells : Piece → List Bool
  | tok j => tk j
  | U => wall
  | N w => [false, true, false, false] ++ pw (3 * w) [true, false]
  | G w => [false, true, false, true, true, false, true, false] ++ pw (3 * w) [true, false]
  | H => wallH
  | J w => wall ++ pw w w6 ++ [false]

def Row.cells : Row → List Bool
  | [] => []
  | p :: R => p.cells ++ Row.cells R

theorem Piece.cells_on (p : Piece) (R : Tape) : app p.cells R = p.on R := by
  cases p <;> simp only [Piece.cells, Piece.on, ahead, mirrored, wallJ, ← app_app, app_pw']

theorem Row.cells_on (R : Row) (T : Tape) : app R.cells T = R.on T := by
  induction R with
  | nil => rfl
  | cons p R ih => rw [Row.cells, ← app_app, ih, p.cells_on]; rfl

/-- How often the cells begin with `a b`, and what comes then. -/
def count (a b : Bool) : List Bool → Nat × List Bool
  | c :: d :: s => if c == a && d == b then ((count a b s).1 + 1, (count a b s).2) else (0, c :: d :: s)
  | s => (0, s)

/-- The first piece, and the cells behind it. -/
def piece (s : List Bool) : Option (Piece × List Bool) :=
  match count false true s with
  | (1, false :: false :: s) =>
    match count true false s with
    | (n, false :: s) => if n % 3 == 0 then some (N (n / 3), false :: s) else none
    | _ => none
  | (2, true :: false :: true :: true :: false :: s) => some (H, s)
  | (2, true :: false :: true :: false :: s) =>
    match count true false s with
    | (n, false :: s) => if n % 3 == 0 then some (G (n / 3), false :: s) else none
    | _ => none
  | (2, true :: false :: s) =>
    match count false true s with
    | (n + 1, false :: false :: r) => some (if (n + 1) % 3 == 0 then (J ((n + 1) / 3), false :: r) else (U, s))
    | _ => match s with
      | false :: _ => some (U, s)
      | _ => none
  | (n, false :: false :: s) => if n % 3 == 2 then some (tok (n / 3), false :: s) else none
  | _ => none

/-- The pieces of the cells, and the cells that are left. -/
def parse : Nat → List Bool → Row × List Bool
  | 0, s => ([], s)
  | f + 1, s => if s.all (· == false) then ([], []) else
    match piece s with
    | some (p, s) => (p :: (parse f s).1, (parse f s).2)
    | none => ([], s)

/-- The same for cells with blank tape behind, checked. -/
def cut (s : List Bool) : Option (Row × List Bool) :=
  let a := parse s.length (s ++ List.replicate 8 false)
  if same s (a.1.cells ++ a.2) then some a else none

theorem cut_sound {s : List Bool} {a : Row × List Bool} (h : cut s = some a) : app s blank = a.1.on (app a.2 blank) := by
  unfold cut at h
  dsimp only at h
  split at h
  · rename_i e
    cases h
    rw [same_tape e, ← app_app, Row.cells_on]
  · cases h

/-- Blank tape behind the given cells.  The machine is run for at most `n` steps in one place. -/
def blankEnd (n : Nat) : Ending (List Bool) where
  tape s := app s blank
  visit R s := (runEnd n cT (R.cells ++ s) .A).bind fun Q => cut ([false, true, false] ++ Q)
  behind R s := (runEnd n cN (R.cells ++ s) .A).bind fun Q => match Q with
    | true :: false :: true :: false :: V => cut V
    | _ => none

theorem blankEnd_sound (n : Nat) : (blankEnd n).Sound where
  visit := by
    intro R s a h
    obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, h1⟩ := runEnd_sound _ _ _ _ _ hQ
    refine ⟨app Q blank, ⟨m, fun L => ?_⟩, ?_⟩
    · have := h1 L
      rwa [← app_app, Row.cells_on] at this
    · exact (cut_sound h).symm.trans (app_app _ _ _).symm
  behind := by
    intro R s a h
    obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, h1⟩ := runEnd_sound _ _ _ _ _ hQ
    split at h
    · refine ⟨m, fun L => ?_⟩
      have := h1 L
      rw [← app_app, Row.cells_on] at this
      refine this.trans ?_
      show _ = some (lcfg L (app cN (a.1.on (app a.2 blank))) St.A)
      rw [← cut_sound h]; rfl
    · cases h

/-- One visit to the tape: at most `n` steps in one place at the end. -/
def visitRow (n : Nat) (a : Row × List Bool) : Option (Row × List Bool) := trip (blankEnd n) (a.1.length + 400) a.1 a.2

/-- The tape right of the head. -/
def right (a : Row × List Bool) : Tape := a.1.on (app a.2 blank)

/-- **One visit to the whole tape right of the head**, the right end and every bad meeting included. -/
theorem whole_visit {n : Nat} {a b : Row × List Bool} (h : visitRow n a = some b) : Next (right a) (right b) :=
  trip_sound (blankEnd_sound n) h

def visitsRow (n : Nat) : Nat → Row × List Bool → Option (Row × List Bool)
  | 0, a => some a
  | k + 1, a => (visitRow n a).bind (visitsRow n k)

theorem whole_visits {n : Nat} (k : Nat) : ∀ {a b : Row × List Bool}, visitsRow n k a = some b → Nexts k (right a) (right b) := by
  induction k with
  | zero => intro a b h; cases h; exact .zero _
  | succ k ih =>
    intro a b h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    exact .succ (whole_visit hc) (ih h)

#print axioms whole_visits

end H124153
