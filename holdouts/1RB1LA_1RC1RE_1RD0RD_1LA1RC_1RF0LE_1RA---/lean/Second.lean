import Induct

/-!
# Rows of the second counter of 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

In the second counter every other block is followed by the inert string
K = a^2 u 1^4 u 1^6 u a 1^6 a 1^8 u^2 a^4 u a u a 1^8 a^2 u 1^6 and one word u before the next marker.
A row is now a list of items: a marker of set S with its block, or K with its word.  `nxtI` is the counter rule,
`rowI_step` proves it for every row: the packet passes K with one word of the block on its left and the way back
rebuilds K (`pass_K`, `back_K` in `Counter.lean`).
-/

namespace H60438

open TM

/-- The inert string K as it lies left of the head, and its swept form (it has runs of zeros). -/
def KL : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
def YK : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false]

inductive Item where
  | lev (d n : Nat)
  | ink
  deriving DecidableEq, Repr

open Item

/-- A row left of the head, nearest item first. -/
def encI : List Item → Tape → Tape
  | [], L => L
  | lev d n :: r, L => rep n uL (app (SL d) (encI r L))
  | ink :: r, L => app uL (app KL (encI r L))

/-- The counter rule for a packet arriving at a row. -/
def nxtI : List Item → Option (List Item)
  | [] => none
  | ink :: _ => none
  | lev 0 n :: r => some (lev 1 (n + 1) :: r)
  | lev 1 n :: r => some (lev 2 (n + 2) :: r)
  | lev 2 n :: r => some (lev 3 (n + 1) :: r)
  | lev 3 _ :: [] => none
  | lev 3 n :: lev 0 0 :: r => some (lev 0 (n + 2) :: lev 1 0 :: r)
  | lev 3 n :: lev 1 0 :: r => some (lev 0 (n + 2) :: lev 2 1 :: r)
  | lev 3 _ :: lev (_ + 2) 0 :: _ => none
  | lev 3 n :: lev d (m + 1) :: r => (nxtI (lev d m :: r)).map (fun r' => lev 0 (n + 2) :: r')
  | lev 3 _ :: ink :: [] => none
  | lev 3 _ :: ink :: ink :: _ => none
  | lev 3 _ :: ink :: lev _ 0 :: _ => none
  | lev 3 n :: ink :: lev d (m + 1) :: r => (nxtI (lev d m :: r)).map (fun r' => lev 0 (n + 2) :: ink :: r')
  | lev (_ + 4) _ :: _ => none
termination_by l => l.length

theorem passK_row (L R : Tape) :
    steps (498) ⟨app KL (app uL L), app pk R, .E⟩ = some ⟨L, app pk (app YK R), .E⟩ := pass_K L R

theorem backK_row (L R : Tape) :
    steps (256) ⟨L, app YK R, .D⟩ = some ⟨app uL (app KL L), R, .D⟩ := back_K L R

/-- The counter rule for a packet arriving at any row of the second counter. -/
theorem rowI_step : ∀ (k : Nat) (ls ls' : List Item), ls.length ≤ k → nxtI ls = some ls' →
    ∀ (L R : Tape), ∃ s, steps s ⟨encI ls L, app pk R, .E⟩ = some ⟨encI ls' L, R, .D⟩ := by
  intro k
  induction k with
  | zero =>
    intro ls ls' hk h
    cases ls with
    | nil => simp [nxtI] at h
    | cons a t => simp at hk
  | succ k ih =>
    intro ls ls' hk h L R
    match ls, h, hk with
    | [], h, _ => simp [nxtI] at h
    | ink :: _, h, _ => simp [nxtI] at h
    | lev 0 n :: r, h, _ => simp [nxtI] at h; subst h; exact ⟨_, turn0_row n (encI r L) R⟩
    | lev 1 n :: r, h, _ => simp [nxtI] at h; subst h; exact ⟨_, turn1_row n (encI r L) R⟩
    | lev 2 n :: r, h, _ => simp [nxtI] at h; subst h; exact ⟨_, turn2_row n (encI r L) R⟩
    | lev 3 n :: [], h, _ => simp [nxtI] at h
    | lev 3 n :: lev 0 0 :: r, h, _ => simp [nxtI] at h; subst h; exact ⟨_, pass_e0_row n (encI r L) R⟩
    | lev 3 n :: lev 1 0 :: r, h, _ => simp [nxtI] at h; subst h; exact ⟨_, pass_e1_row n (encI r L) R⟩
    | lev 3 n :: lev (d + 2) 0 :: r, h, _ => simp [nxtI] at h
    | lev 3 n :: lev d (m + 1) :: r, h, hk =>
      simp [nxtI] at h
      obtain ⟨r', hr', rfl⟩ := h
      have hlen : (lev d m :: r).length ≤ k := by simp at hk ⊢; omega
      obtain ⟨s, hs⟩ := ih (lev d m :: r) r' hlen hr' L (app phiS (rep (n + 2) vR R))
      have h1 := pass_row n (encI (lev d m :: r) L) R
      have h3 := back_row (n + 2) (encI r' L) R
      exact ⟨_, steps_seq trans (steps_seq trans h1 hs) h3⟩
    | lev 3 n :: ink :: [], h, _ => simp [nxtI] at h
    | lev 3 n :: ink :: ink :: _, h, _ => simp [nxtI] at h
    | lev 3 n :: ink :: lev d 0 :: _, h, _ => simp [nxtI] at h
    | lev 3 n :: ink :: lev d (m + 1) :: r, h, hk =>
      simp [nxtI] at h
      obtain ⟨r', hr', rfl⟩ := h
      have hlen : (lev d m :: r).length ≤ k := by simp at hk ⊢; omega
      have h1 := pass_row n (app KL (encI (lev d (m + 1) :: r) L)) R
      have h2 := passK_row (encI (lev d m :: r) L) (app phiS (rep (n + 2) vR R))
      obtain ⟨s, hs⟩ := ih (lev d m :: r) r' hlen hr' L (app YK (app phiS (rep (n + 2) vR R)))
      have h3 := backK_row (encI r' L) (app phiS (rep (n + 2) vR R))
      have h4 := back_row (n + 2) (encI (ink :: r') L) R
      exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) hs) h3) h4⟩
    | lev (_ + 4) _ :: _, h, _ => simp [nxtI] at h

/-- Example: a marker at 3, then K, then a marker at 3 and a marker at 1 (nearest first): the carry goes through K. -/
example (L R : Tape) : ∃ s, steps s ⟨encI [lev 3 5, ink, lev 3 4, lev 1 7] L, app pk R, .E⟩ =
    some ⟨encI [lev 0 7, ink, lev 0 5, lev 2 8] L, R, .D⟩ :=
  rowI_step _ _ _ (Nat.le_refl _) (by simp [nxtI]) L R

end H60438
