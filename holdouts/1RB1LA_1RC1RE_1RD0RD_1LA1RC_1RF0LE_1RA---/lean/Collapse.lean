import Induct
import ColMoves

/-!
# What a collapse of 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA--- does to the row on its right

Hand-written on top of `Induct.lean` and `ColMoves.lean`.  A left end that is used up sends a packet back in state E,
just right of `0 1 1 1`.  `collapse`: then the head sweeps the whole row to the right, turns on the blank tape and
erases the row on its way back.  Of a block of k words only a gap of zeros is left whose length gives k, and of each
marker a fixed mark; for every number of markers and all block lengths.  `counter_collapse` is the same from the
start of the packet, for a counter all of whose digits are 3.  `counter_collapse_K`: the inert strings K and I5 turn
the sweep, and only the part of the counter left of them is erased.
-/

namespace H60438

open TM

set_option maxRecDepth 8000

def z1 (n : Nat) (R : Tape) : Tape := rep n [false] R
def o1 (n : Nat) (L : Tape) : Tape := rep n [true] L

theorem rep_one6 (b : Bool) (n : Nat) (X : Tape) : rep n [b, b, b, b, b, b] X = rep (6 * n) [b] X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show app [b, b, b, b, b, b] (rep n [b, b, b, b, b, b] X) = _
    rw [ih]; rfl

/-- A row right of the head after the packet has passed: swept markers and blocks of n + 3 words, nearest the left
end first, then a tape E. -/
def rowE : List Nat → Tape → Tape
  | [], E => E
  | n :: r, E => app phiS (rep (n + 3) vR (rowE r E))

/-- The swept top marker (set T), its block of N + 2 words and the tail. -/
def topR (N : Nat) : Tape := app phiT (rep (N + 2) vR (app [true, true, true, true, true, true, true] blank))

/-- What a collapse leaves of a row: a mark and a gap for each marker and block, then a tape M. -/
def marksE : List Nat → Tape → Tape
  | [], M => M
  | n :: r, M => app [true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true]
      (z1 (6 * n + 5) (marksE r M))

/-- What it leaves of the top marker and its block. -/
def topM (N : Nat) : Tape := app [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
      (z1 (6 * N + 13) (app [true, true, true, true, true, true, true] blank))

theorem z1_add (a b : Nat) (R : Tape) : z1 a (z1 b R) = z1 (a + b) R := (rep_add a b _ R).symm
theorem o1_add (a b : Nat) (R : Tape) : o1 a (o1 b R) = o1 (a + b) R := (rep_add a b _ R).symm

theorem blank12 : app [true, true, true, true, true, true, true] blank =
    app [true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] blank := by
  have h : app (List.replicate 12 false) blank = blank := by
    have : ∀ n, app (List.replicate n false) blank = blank := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => show cons false (app (List.replicate n false) blank) = blank; rw [ih, cons_false_blank]
    exact this 12
  show _ = app [true, true, true, true, true, true, true] (app (List.replicate 12 false) blank)
  rw [h]

theorem blank1 : app [true, true, true, true, true, true, true, false] blank = app [true, true, true, true, true, true, true] blank := by
  show app [true, true, true, true, true, true, true] (cons false blank) = _
  rw [cons_false_blank]

/-- The erasing over one marker: `k` ones, then the mark. -/
theorem colBack_S (k : Nat) (X Z : Tape) :
    steps (k + 9 + 214) ⟨o1 (k + 9) (app [false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X), cons true (z1 9 Z), .E⟩ =
      some ⟨X, cons true (z1 9 (app [true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true]
        (z1 (k + 2) Z))), .E⟩ := by
  have h1 := erase (k + 9) (app [false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X) (z1 9 Z)
  have h2 := mark_S X (z1 k Z)
  have e : rep (k + 9) [false] (z1 9 Z) = z1 18 (z1 k Z) := by
    show z1 (k + 9) (z1 9 Z) = _
    rw [z1_add, z1_add]; congr 1; omega
  have e2 : z1 (k + 2) Z = z1 2 (z1 k Z) := by rw [z1_add]; congr 1; omega
  rw [e] at h1; rw [e2]
  exact steps_seq trans h1 h2

theorem colBack_T (k : Nat) (X Z : Tape) :
    steps (k + 13 + 144) ⟨o1 (k + 13) (app [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X), cons true (z1 5 Z), .E⟩ =
      some ⟨X, cons true (z1 9 (app [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
        (z1 (k + 10) Z))), .E⟩ := by
  have h1 := erase (k + 13) (app [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X) (z1 5 Z)
  have h2 := mark_T X (z1 k Z)
  have e : rep (k + 13) [false] (z1 5 Z) = z1 18 (z1 k Z) := by
    show z1 (k + 13) (z1 5 Z) = _
    rw [z1_add, z1_add]; congr 1; omega
  have e2 : z1 (k + 10) Z = z1 10 (z1 k Z) := by rw [z1_add]; congr 1; omega
  rw [e] at h1; rw [e2]
  exact steps_seq trans h1 h2

/-- At E the sweep turns: the head comes back to where it was let out, the ones it made are gone, and M is left of E. -/
def Turns (E M : Tape) : Prop := ∀ X : Tape, ∃ s,
    steps s ⟨app [true, true, true, false, true] X, E, .E⟩ = some ⟨X, cons true (z1 9 M), .E⟩

/-- The sweep turns on the blank tape right of the top block. -/
theorem turns_top (N : Nat) : Turns (topR N) (topM N) := by
  intro X
  have h1 := turn_T (N + 1) (cons true X) blank
  have h2 := colBack_T (6 * N + 3) X (app [true, true, true, true, true, true, true] blank)
  have e1 : topR N = app phiT (rep (N + 1 + 1) vR (app [true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] blank)) := by
    rw [← blank12]; rfl
  have e2 : o1 (6 * N + 3 + 13) (app [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X) =
      app [true, true, true, true, true, true, true, true, true] (rep (N + 1) [true, true, true, true, true, true] (app [true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X)) := by
    rw [rep_one6]
    show _ = o1 9 (o1 (6 * (N + 1)) (o1 1 _))
    rw [o1_add, o1_add]
    exact congrArg (fun k => o1 k _) (by omega)
  rw [e2] at h2
  rw [e1]
  have h1' : steps _ ⟨app [true, true, true, false, true] X, app phiT (rep (N + 1 + 1) vR (app [true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] blank)), .E⟩ =
    some ⟨app [true, true, true, true, true, true, true, true, true] (rep (N + 1) [true, true, true, true, true, true] (app [true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X)),
      cons true (z1 5 (app [true, true, true, true, true, true, true, false] blank)), .E⟩ := h1
  rw [blank1] at h1'
  exact ⟨_, steps_seq trans h1' h2⟩

/-- What the swept forms of the inert strings K and I5 begin with. -/
def KP : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, false, false, false, false, false]
/-- What is there after the sweep has turned. -/
def KM : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true]

/-- The sweep turns at these strings, and does not see what is right of their first 26 cells. -/
theorem turns_K (R : Tape) : Turns (app KP R) (app KM R) := fun X => ⟨_, turn_K X R⟩

/-- **The collapse of a row** up to a place where the sweep turns, from the moment the used-up left end lets the head
out in state E: the head is back at the left end, the row is gone, and the marks and gaps are left.  Any number of
markers, any block lengths. -/
theorem collapse (E M : Tape) (hT : Turns E M) : ∀ ns : List Nat, Turns (rowE ns E) (marksE ns M) := by
  intro ns
  induction ns with
  | nil => exact hT
  | cons n r ih =>
    intro X
    have h1 := sweep_S (n + 2) (cons true X) (rowE r E)
    let Y : Tape := app [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X
    obtain ⟨s, h2⟩ := ih (o1 (6 * n + 11) Y)
    have h3 := colBack_S (6 * n + 3) X (marksE r M)
    have e1 : app [true, true, true, false] (rep (n + 2) [true, true, true, true, true, true] Y) = app [true, true, true, false, true] (o1 (6 * n + 11) Y) := by
      rw [rep_one6]
      show app [true, true, true, false] (o1 (6 * (n + 2)) Y) = app [true, true, true, false] (o1 1 (o1 (6 * n + 11) Y))
      rw [o1_add]
      exact congrArg (fun k => app [true, true, true, false] (o1 k Y)) (by omega)
    have h1' : steps _ ⟨app [true, true, true, false, true] X, rowE (n :: r) E, .E⟩ =
      some ⟨app [true, true, true, false] (rep (n + 2) [true, true, true, true, true, true] Y), rowE r E, .E⟩ := h1
    rw [e1] at h1'
    have e2 : o1 (6 * n + 3 + 9) (app [false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X) = o1 (6 * n + 11) Y := by
      show _ = o1 (6 * n + 11) (o1 1 _)
      rw [o1_add]
      exact congrArg (fun k => o1 k _) (by omega)
    rw [e2] at h3
    exact ⟨_, steps_seq trans (steps_seq trans h1' h2) h3⟩

/-- Right of the head after a packet has passed a row of markers at digit 3: the row, as `rowE` lists it. -/
def rows : List Nat → List Nat → List Nat
  | [], acc => acc
  | n :: r, acc => rows r (n :: acc)

/-- A row of markers at digit 3 left of the head, nearest first, over a left end L; blocks of n + 2 words. -/
def threes : List Nat → Tape → Tape
  | [], L => L
  | n :: r, L => rep (n + 1) uL (app (SL 3) (app uL (threes r L)))

/-- A packet passes a row whose digits are all 3. -/
theorem pass_threes : ∀ (ls acc : List Nat) (E L : Tape), ∃ s,
    steps s ⟨threes ls L, app pk (rowE acc E), .E⟩ = some ⟨L, app pk (rowE (rows ls acc) E), .E⟩ := by
  intro ls
  induction ls with
  | nil => intro acc E L; exact ⟨0, rfl⟩
  | cons n r ih =>
    intro acc E L
    obtain ⟨s, h⟩ := ih (n :: acc) E L
    exact ⟨_, steps_seq trans (pass_row (n + 1) (threes r L) (rowE acc E)) h⟩

/-- **The collapse of a counter.**  All digits are 3 up to a place E where the sweep turns, and the left end L lets the
packet out again in state E.  Then the counter left of E is erased up to the marks and gaps, whatever its length. -/
theorem counter_collapse_to (L X E M : Tape) (hL : ∀ R, ∃ s, steps s ⟨L, app pk R, .E⟩ = some ⟨app [true, true, true, false, true] X, R, .E⟩)
    (hT : Turns E M) (ls : List Nat) : ∃ s,
    steps s ⟨threes ls L, app pk E, .E⟩ = some ⟨X, cons true (z1 9 (marksE (rows ls []) M)), .E⟩ := by
  obtain ⟨a, h1⟩ := pass_threes ls [] E L
  obtain ⟨b, h2⟩ := hL (rowE (rows ls []) E)
  obtain ⟨c, h3⟩ := collapse E M hT (rows ls []) X
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-- The whole counter, when no string stops the sweep: everything up to the blank tape is erased. -/
theorem counter_collapse (L X : Tape) (hL : ∀ R, ∃ s, steps s ⟨L, app pk R, .E⟩ = some ⟨app [true, true, true, false, true] X, R, .E⟩)
    (ls : List Nat) (N : Nat) : ∃ s,
    steps s ⟨threes ls L, app pk (topR N), .E⟩ = some ⟨X, cons true (z1 9 (marksE (rows ls []) (topM N))), .E⟩ :=
  counter_collapse_to L X _ _ hL (turns_top N) ls

/-- The same with a string K or I5 in the row: the part left of it is erased, and all of the tape R right of it, with
any counters on it, is as before. -/
theorem counter_collapse_K (L X : Tape) (hL : ∀ R, ∃ s, steps s ⟨L, app pk R, .E⟩ = some ⟨app [true, true, true, false, true] X, R, .E⟩)
    (ls : List Nat) (R : Tape) : ∃ s,
    steps s ⟨threes ls L, app pk (app KP R), .E⟩ = some ⟨X, cons true (z1 9 (marksE (rows ls []) (app KM R))), .E⟩ :=
  counter_collapse_to L X _ _ hL (turns_K R) ls

#print axioms counter_collapse
#print axioms counter_collapse_K

end H60438
