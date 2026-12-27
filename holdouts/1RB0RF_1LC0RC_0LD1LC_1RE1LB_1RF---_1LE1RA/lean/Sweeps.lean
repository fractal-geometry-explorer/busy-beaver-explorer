import Machine
import TM.MapOrbit

/-!
# The two moves of the machine between visits to the left end

With the head in C at the left end of the written cells, every second cell to its right is 1, and the other cells are
the letters of a word.  From there the head either crosses the whole word and comes back (`cross`), or turns at the
first odd run of `10` (`round`).  Both rules are proved for every word.
-/

set_option autoImplicit false

namespace H49956

open TM

/-- Left half-tape of letters, nearest first: `true` is `11`, `false` is `10`. -/
def eL : List Bool → Tape
  | [] => blank
  | x :: w => cons true (cons x (eL w))

/-- Right half-tape of letters: `true` is `11`, `false` is `01`. -/
def eR : List Bool → Tape
  | [] => blank
  | x :: w => cons x (cons true (eR w))

/-- The two kinds of configuration with the head at the left end of the tape. -/
def ev (Y : List Bool) : Config := ⟨blank, eR (false :: Y), .C⟩
def one (Y : List Bool) : Config := ⟨blank, cons false (eR (true :: Y)), .C⟩

/-- The left sweep over the letters `L` (nearest first); `Y` is what it has written, last letter first.
`none` on the second component never occurs for the words used here. -/
def swL : Bool → List Bool → List Bool → Bool × List Bool
  | false, [], Y => (true, Y)
  | false, true :: L, Y => swL false L (false :: Y)
  | false, [false], Y => (false, Y)
  | false, false :: x :: L, Y => swL true (x :: L) (true :: Y)
  | true, true :: L, Y => swL true L (true :: Y)
  | true, [false], Y => (true, Y)
  | true, false :: x :: L, Y => swL false (x :: L) (false :: Y)
  | true, [], Y => (false, Y)

def fin (p : Bool × List Bool) : Config := if p.1 then ev p.2 else one p.2

def aconf (L Y : List Bool) : Config := ⟨eL L, eR Y, .C⟩
def bconf (L Y : List Bool) : Config := ⟨tail (eL L), cons true (eR Y), .C⟩

/-- A word of the left stack: it ends with `false`. -/
def Based (L : List Bool) : Prop := ∃ L₀, L = L₀ ++ [false]

theorem Based.ne {L : List Bool} (h : Based L) : L ≠ [] := by
  obtain ⟨L₀, rfl⟩ := h; simp

theorem Based.tl {x : Bool} {L : List Bool} (h : Based (x :: L)) : L = [] ∧ x = false ∨ Based L := by
  obtain ⟨L₀, h⟩ := h
  cases L₀ with
  | nil => simp at h; exact .inl ⟨h.2, h.1⟩
  | cons y L₀ => simp at h; exact .inr ⟨L₀, h.2⟩

abbrev Star := TM.Star trans
abbrev Plus := TM.Plus trans

theorem sweep_left (L : List Bool) (hL : Based L) : ∀ Y,
    Star (aconf L (false :: Y)) (fin (swL false L (false :: Y))) ∧
    Star (bconf L (true :: Y)) (fin (swL true L (true :: Y))) := by
  induction L with
  | nil => exact absurd rfl hL.ne
  | cons x L ih =>
    intro Y
    rcases hL.tl with ⟨rfl, rfl⟩ | hL'
    · constructor
      · exact star_of (n := 3) rfl rfl rfl
      · exact star_of (n := 1) rfl rfl rfl
    · obtain ⟨y, L, rfl⟩ : ∃ y L', L = y :: L' := by
        cases L with
        | nil => exact absurd rfl hL'.ne
        | cons y L => exact ⟨y, L, rfl⟩
      have ih := ih hL'
      cases x
      · constructor
        · exact (star_of (n := 3) (d' := bconf (y :: L) (true :: false :: Y)) rfl rfl rfl).trans (ih _).2
        · exact (star_of (n := 1) (d' := aconf (y :: L) (false :: true :: Y)) rfl rfl rfl).trans (ih _).1
      · constructor
        · exact (star_of (n := 4) (d' := aconf (y :: L) (false :: false :: Y)) rfl rfl rfl).trans (ih _).1
        · exact (star_of (n := 2) (d' := bconf (y :: L) (true :: true :: Y)) rfl rfl rfl).trans (ih _).2


/-! ### The right sweep of a crossing -/

def xconf (L W : List Bool) : Config := ⟨eL L, cons true (eR W), .A⟩

theorem cross_right (W : List Bool) : ∀ L, Star (xconf L W) (xconf ((W.map not).reverse ++ L) []) := by
  induction W with
  | nil => intro L; exact Star.refl _
  | cons x W ih =>
    intro L
    have h : Star (xconf L (x :: W)) (xconf ((!x) :: L) W) := by
      cases x
      · exact star_of (n := 4) rfl rfl rfl
      · exact star_of (n := 2) rfl rfl rfl
    simpa using h.trans (ih _)

/-- **One crossing.**  `Y` is the word without its first letter, which is always `false`. -/
theorem cross (Y : List Bool) :
    Plus (one (false :: Y)) (fin (swL true (true :: ((Y.map not).reverse ++ [true, true, false])) [true])) := by
  have h₀ : Plus (one (false :: Y)) (xconf [true, true, false] Y) :=
    plus_of (k := 8) rfl rfl (by simp only [xconf, eL, cons_false_blank]; rfl)
  have h₂ : ∀ L, Star (xconf L []) (bconf (true :: L) [true]) := fun L => star_of (n := 7) rfl rfl rfl
  have hb : Based (true :: ((Y.map not).reverse ++ [true, true, false])) :=
    ⟨true :: ((Y.map not).reverse ++ [true, true]), by simp⟩
  exact (h₀.trans_star (cross_right Y _)).trans_star ((h₂ _).trans ((sweep_left _ hb []).2))

/-! ### One round -/

def mconf (L W : List Bool) : Config := ⟨eL L, eR W, .A⟩

/-- What the head may pass on its way right: ones, and pairs of `false`. -/
inductive Pass : List Bool → Prop
  | nil : Pass []
  | one {W} : Pass W → Pass (true :: W)
  | two {W} : Pass W → Pass (false :: false :: W)

theorem scan {P : List Bool} (hP : Pass P) : ∀ L W, Star (mconf L (P ++ W)) (mconf ((P.map not).reverse ++ L) W) := by
  induction hP with
  | nil => intro L W; exact Star.refl _
  | one _ ih =>
    intro L W
    have h : ∀ W, Star (mconf L (true :: W)) (mconf (false :: L) W) := fun W => star_of (n := 2) rfl rfl rfl
    simpa using (h _).trans (ih _ W)
  | two _ ih =>
    intro L W
    have h : ∀ W, Star (mconf L (false :: false :: W)) (mconf (true :: true :: L) W) := fun W =>
      star_of (n := 6) rfl rfl rfl
    simpa using (h _).trans (ih _ W)

/-- `(10)^i` in front of a right half-tape. -/
def oz : Nat → Tape → Tape
  | 0, R => R
  | i + 1, R => cons true (cons false (oz i R))

/-- `(11)^i` in front of a left half-tape. -/
def ww : Nat → Tape → Tape
  | 0, M => M
  | i + 1, M => cons true (cons true (ww i M))

theorem ww_comm (i : Nat) (M : Tape) : ww i (cons true M) = cons true (ww i M) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [ww]; rw [ih]

theorem ww_ww (i : Nat) (M : Tape) : ww i (cons true (cons true M)) = ww (i + 1) M := by
  rw [ww_comm, ww_comm]; rfl

theorem ww_eL (i : Nat) (L : List Bool) : ww i (eL L) = eL (List.replicate i true ++ L) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [ww, ih, List.replicate_succ, List.cons_append, eL]

theorem back (x : Nat) : ∀ M i R, Star ⟨ww x M, cons true (oz (i + 1) R), .B⟩ ⟨M, cons true (oz (i + x + 1) R), .B⟩ := by
  induction x with
  | zero => intro M i R; exact Star.refl _
  | succ x ih =>
    intro M i R
    have h := ih M (i + 1) R
    rw [show i + 1 + x = i + (x + 1) by omega] at h
    exact (star_of (n := 4) rfl rfl rfl).trans h

theorem forth (k : Nat) : ∀ M R,
    Star ⟨cons true M, cons false (oz (2 * k) R), .A⟩ ⟨cons true (ww (2 * k) M), cons false R, .A⟩ := by
  induction k with
  | zero => intro M R; exact Star.refl _
  | succ k ih =>
    intro M R
    have h := ih (ww 2 M) R
    have e : ww (2 * k) (ww 2 M) = ww (2 * (k + 1)) M := by
      simp only [ww]; rw [ww_ww, ww_ww]; rfl
    rw [e] at h
    exact (star_of (n := 6) rfl rfl rfl).trans h

/-- **The hit.**  The head meets a one where it needed a `false`, with `2k` letters `true` on top of the left stack:
these letters, the `false` below them and the top of the next item become one item, and the left sweep starts. -/
theorem hit (k : Nat) (N W : List Bool) :
    Star (mconf (List.replicate (2 * k) true ++ false :: N) (false :: true :: W))
      (aconf (List.replicate (2 * k) true ++ true :: true :: N) (false :: W)) := by
  have h₁ : Star (mconf (List.replicate (2 * k) true ++ false :: N) (false :: true :: W))
      ⟨ww (2 * k) (cons false (eL N)), cons true (oz 1 (cons true (cons true (eR W)))), .B⟩ := by
    refine star_of (n := 5) rfl rfl ?_
    show _ = _
    have : eL (List.replicate (2 * k) true ++ false :: N) = cons true (ww (2 * k) (cons false (eL N))) := by
      rw [← ww_eL, ← ww_comm]; rfl
    simp only [mconf, this]; rfl
  have h₂ := back (2 * k) (cons false (eL N)) 0 (cons true (cons true (eR W)))
  simp only [Nat.zero_add] at h₂
  have h₃ : Star ⟨cons false (eL N), cons true (oz (2 * k + 1) (cons true (cons true (eR W)))), .B⟩
      ⟨cons true (cons true (cons true (eL N))), cons false (oz (2 * k) (cons true (cons true (eR W)))), .A⟩ :=
    star_of (n := 6) rfl rfl rfl
  have h₄ := forth k (cons true (cons true (eL N))) (cons true (cons true (eR W)))
  have e : aconf (List.replicate (2 * k) true ++ true :: true :: N) (false :: W) =
      ⟨cons true (cons true (ww (2 * k) (cons true (cons true (eL N))))), cons false (cons true (eR W)), .C⟩ := by
    unfold aconf; rw [← ww_eL]; simp only [eL, eR]
    rw [ww_ww, ww_ww, ww_ww]; rfl
  rw [e]
  exact ((h₁.trans h₂).trans (h₃.trans h₄)).trans (star_of (n := 3) rfl rfl rfl)

theorem ev_start (Y : List Bool) : Plus (ev Y) (mconf [true, false] Y) :=
  plus_of (k := 4) rfl rfl (by simp only [mconf, eL, cons_false_blank]; rfl)

/-- **One round.**  `Y = P (false true W)`, the head passes `P` and hits.  -/
theorem round {P W N : List Bool} {k : Nat} (hP : Pass P)
    (hk : (P.map not).reverse ++ [true, false] = List.replicate (2 * k) true ++ false :: N) (hN : Based N) :
    Plus (ev (P ++ false :: true :: W))
      (fin (swL false (List.replicate (2 * k) true ++ true :: true :: N) (false :: W))) := by
  have h := (ev_start (P ++ false :: true :: W)).trans_star (scan hP _ _)
  rw [hk] at h
  obtain ⟨N₀, rfl⟩ := hN
  exact (h.trans_star (hit k _ W)).trans_star
    (sweep_left _ ⟨List.replicate (2 * k) true ++ true :: true :: N₀, by simp⟩ W).1

end H49956
