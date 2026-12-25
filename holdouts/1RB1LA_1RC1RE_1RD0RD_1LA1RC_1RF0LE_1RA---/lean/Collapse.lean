import Induct
import ColMoves

/-!
# What a collapse of 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA--- does to the row on its right

Hand-written on top of `Induct.lean` and `ColMoves.lean`.  A left end that is used up sends a packet back in state E,
just right of `0 1 1 1`.  `collapse`: then the head sweeps the whole row to the right, turns on the blank tape and
erases the row on its way back.  Of a block of k words only a gap of zeros is left whose length gives k, and of each
marker a fixed mark; for every number of markers and all block lengths.  `counter_collapse` is the same from the
start of the packet, for a counter all of whose digits are 3.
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

/-- The row right of the head after the packet has passed: swept markers and blocks of n + 3 words, nearest the left
end first, then the swept top marker (set T), its block of N + 2 words and the tail. -/
def rowR : List Nat → Nat → Tape
  | [], N => app phiT (rep (N + 2) vR (app [true, true, true, true, true, true, true] blank))
  | n :: r, N => app phiS (rep (n + 3) vR (rowR r N))

/-- What a collapse leaves of that row: a mark and a gap for each marker and block. -/
def marks : List Nat → Nat → Tape
  | [], N => app [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
      (z1 (6 * N + 13) (app [true, true, true, true, true, true, true] blank))
  | n :: r, N => app [true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true]
      (z1 (6 * n + 5) (marks r N))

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

/-- **The collapse of a row**, from the moment the used-up left end lets the head out in state E: the head is back at
the left end, the row is gone, and the marks and gaps are left.  Any number of markers, any block lengths. -/
theorem collapse : ∀ (ns : List Nat) (N : Nat) (X : Tape), ∃ s,
    steps s ⟨app [true, true, true, false, true] X, rowR ns N, .E⟩ = some ⟨X, cons true (z1 9 (marks ns N)), .E⟩ := by
  intro ns
  induction ns with
  | nil =>
    intro N X
    have h1 := turn_T (N + 1) (cons true X) blank
    have h2 := colBack_T (6 * N + 3) X (app [true, true, true, true, true, true, true] blank)
    have e1 : rowR [] N = app phiT (rep (N + 1 + 1) vR (app [true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] blank)) := by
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
  | cons n r ih =>
    intro N X
    have h1 := sweep_S (n + 2) (cons true X) (rowR r N)
    let Y : Tape := app [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X
    obtain ⟨s, h2⟩ := ih N (o1 (6 * n + 11) Y)
    have h3 := colBack_S (6 * n + 3) X (marks r N)
    have e1 : app [true, true, true, false] (rep (n + 2) [true, true, true, true, true, true] Y) = app [true, true, true, false, true] (o1 (6 * n + 11) Y) := by
      rw [rep_one6]
      show app [true, true, true, false] (o1 (6 * (n + 2)) Y) = app [true, true, true, false] (o1 1 (o1 (6 * n + 11) Y))
      rw [o1_add]
      exact congrArg (fun k => app [true, true, true, false] (o1 k Y)) (by omega)
    have h1' : steps _ ⟨app [true, true, true, false, true] X, rowR (n :: r) N, .E⟩ =
      some ⟨app [true, true, true, false] (rep (n + 2) [true, true, true, true, true, true] Y), rowR r N, .E⟩ := h1
    rw [e1] at h1'
    have e2 : o1 (6 * n + 3 + 9) (app [false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true] X) = o1 (6 * n + 11) Y := by
      show _ = o1 (6 * n + 11) (o1 1 _)
      rw [o1_add]
      exact congrArg (fun k => o1 k _) (by omega)
    rw [e2] at h3
    exact ⟨_, steps_seq trans (steps_seq trans h1' h2) h3⟩

/-- Right of the head after a packet has passed a row of markers at digit 3: the row, as `rowR` lists it. -/
def rows : List Nat → List Nat → List Nat
  | [], acc => acc
  | n :: r, acc => rows r (n :: acc)

/-- A row of markers at digit 3 left of the head, nearest first, over a left end L; blocks of n + 2 words. -/
def threes : List Nat → Tape → Tape
  | [], L => L
  | n :: r, L => rep (n + 1) uL (app (SL 3) (app uL (threes r L)))

/-- A packet passes a row whose digits are all 3. -/
theorem pass_threes : ∀ (ls acc : List Nat) (N : Nat) (L : Tape), ∃ s,
    steps s ⟨threes ls L, app pk (rowR acc N), .E⟩ = some ⟨L, app pk (rowR (rows ls acc) N), .E⟩ := by
  intro ls
  induction ls with
  | nil => intro acc N L; exact ⟨0, rfl⟩
  | cons n r ih =>
    intro acc N L
    obtain ⟨s, h⟩ := ih (n :: acc) N L
    exact ⟨_, steps_seq trans (pass_row (n + 1) (threes r L) (rowR acc N)) h⟩

/-- **The collapse of a counter.**  All digits are 3, and the left end L lets the packet out again in state E.  Then
the whole counter is erased up to the marks and gaps, whatever its length. -/
theorem counter_collapse (L X : Tape) (hL : ∀ R, ∃ s, steps s ⟨L, app pk R, .E⟩ = some ⟨app [true, true, true, false, true] X, R, .E⟩)
    (ls : List Nat) (N : Nat) : ∃ s,
    steps s ⟨threes ls L, app pk (rowR [] N), .E⟩ = some ⟨X, cons true (z1 9 (marks (rows ls []) N)), .E⟩ := by
  obtain ⟨a, h1⟩ := pass_threes ls [] N L
  obtain ⟨b, h2⟩ := hL (rowR (rows ls []) N)
  obtain ⟨c, h3⟩ := collapse (rows ls []) N X
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

#print axioms counter_collapse

end H60438
