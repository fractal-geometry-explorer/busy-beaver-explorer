import Counter

/-!
# The base-4 counter of 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA--- for any number of markers

Hand-written on top of `Counter.lean`.  A row of lower markers (set S) and blocks is a list of pairs
(digit, block length), nearest the head first.  `nxt` is the counter rule for a packet arriving at the row;
`row_step` proves it for every row, `trip_carry` for a whole trip with the top marker (set T) at digit 3.
-/

namespace H60438

open TM

/-- u = 101011, as it lies left of the head (nearest cell first). -/
def uL : List Bool := [true, true, false, true, false, true]
/-- v = 111110, a swept u, right of the head. -/
def vR : List Bool := [true, true, true, true, true, false]
/-- The packet `E> 1000111110`. -/
def pk : List Bool := [true, false, false, false, true, true, true, true, true, false]

/-- The markers of set S at digits 0..3, as they lie left of the head. -/
def SL : Nat → List Bool
  | 0 => [false, true, false, true, false, true, false, true, false, true, false, true, false, true]
  | 1 => [true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]
  | 2 => [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]
  | _ => [true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]

/-- The swept image of digit 0 of set S: 1^14. -/
def phiS : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, true]

/-- A row of markers and blocks left of the head: (digit, block length), nearest first. -/
def enc : List (Nat × Nat) → Tape → Tape
  | [], L => L
  | (d, n) :: r, L => rep n uL (app (SL d) (enc r L))

/-- The counter rule for a packet arriving at a row (the packet carries one word of the block it came through). -/
def nxt : List (Nat × Nat) → Option (List (Nat × Nat))
  | [] => none
  | (0, n) :: r => some ((1, n + 1) :: r)
  | (1, n) :: r => some ((2, n + 2) :: r)
  | (2, n) :: r => some ((3, n + 1) :: r)
  | (3, _) :: [] => none
  | (3, n) :: (0, 0) :: r => some ((0, n + 2) :: (1, 0) :: r)
  | (3, n) :: (1, 0) :: r => some ((0, n + 2) :: (2, 1) :: r)
  | (3, _) :: (_, 0) :: _ => none
  | (3, n) :: (d, m + 1) :: r => (nxt ((d, m) :: r)).map (fun r' => (0, n + 2) :: r')
  | (_ + 4, _) :: _ => none
termination_by l => l.length

theorem turn0_row (n : Nat) (L R : Tape) :
    steps (26 * n + 12) ⟨rep n uL (app (SL 0) L), app pk R, .E⟩ = some ⟨rep (n + 1) uL (app (SL 1) L), R, .D⟩ := by
  have h := level_turn0 n L R
  have e := rep_rotate n [true] [true, false, true, false, true, true] uL rfl
    (app [true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true] L)
  have e' : rep (n + 1) uL (app (SL 1) L) = app uL (app [true] (rep n [true, false, true, false, true, true]
    (app [true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true] L))) := by
    rw [e]; rfl
  rw [e']; exact h

theorem turn1_row (n : Nat) (L R : Tape) :
    steps (26 * n + 98) ⟨rep n uL (app (SL 1) L), app pk R, .E⟩ = some ⟨rep (n + 2) uL (app (SL 2) L), R, .D⟩ := by
  have h := level_turn1 n L R
  have e := rep_rotate n [true] [true, false, true, false, true, true] uL rfl
    (app [true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true] L)
  have e2 := rep_app_comm n uL (app (SL 2) L)
  have e' : rep (n + 2) uL (app (SL 2) L) = app uL (app [true] (rep n [true, false, true, false, true, true]
    (app [true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true] L))) := by
    rw [e]
    show app uL (rep (n + 1) uL (app (SL 2) L)) = app uL (rep n uL (app uL (app (SL 2) L)))
    rw [e2]
  rw [e']; exact h

theorem turn2_row (n : Nat) (L R : Tape) :
    steps (26 * n + 12) ⟨rep n uL (app (SL 2) L), app pk R, .E⟩ = some ⟨rep (n + 1) uL (app (SL 3) L), R, .D⟩ := by
  have h := level_turn2 n L R
  have e := rep_rotate n [true] [true, false, true, false, true, true] uL rfl
    (app [true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true] L)
  have e' : rep (n + 1) uL (app (SL 3) L) = app uL (app [true] (rep n [true, false, true, false, true, true]
    (app [true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true] L))) := by
    rw [e]; rfl
  rw [e']; exact h

theorem pass_row (n : Nat) (L R : Tape) :
    steps (20 * n + 98) ⟨rep n uL (app (SL 3) (app uL L)), app pk R, .E⟩ =
      some ⟨L, app pk (app phiS (rep (n + 2) vR R)), .E⟩ := by
  have h := level_pass n L R
  have e := rep_rotate n [true, true, true, true, true] [false, true, true, true, true, true] vR rfl
    (app [false, true, true, true, true, true, false] R)
  have e1 := rep_app_comm n vR (app vR R)
  have e2 := rep_app_comm (n + 1) vR R
  have e' : app pk (app phiS (rep (n + 2) vR R)) = app pk (app phiS (app [true, true, true, true, true]
      (rep n [false, true, true, true, true, true] (app [false, true, true, true, true, true, false] R)))) := by
    rw [e]
    show app pk (app phiS (rep (n + 2) vR R)) = app pk (app phiS (rep n vR (app vR (app vR R))))
    rw [e1, e2]
  rw [e']; exact h

theorem back_row (n : Nat) (L R : Tape) :
    steps (6 * n + 14) ⟨L, app phiS (rep n vR R), .D⟩ = some ⟨rep n uL (app (SL 0) L), R, .D⟩ :=
  level_back n L R

theorem pass_e0_row (n : Nat) (L R : Tape) :
    steps (26 * n + 110) ⟨rep n uL (app (SL 3) (app (SL 0) L)), app pk R, .E⟩ =
      some ⟨rep (n + 2) uL (app (SL 0) (app (SL 1) L)), R, .D⟩ := by
  have h := level_pass_e0 n L R
  have e := rep_rotate n [true] [true, false, true, false, true, true] uL rfl
    (app [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true] L)
  have e2 := rep_app_comm n uL (app (SL 0) (app (SL 1) L))
  have e' : rep (n + 2) uL (app (SL 0) (app (SL 1) L)) = app uL (app [true] (rep n [true, false, true, false, true, true]
    (app [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true] L))) := by
    rw [e]
    show app uL (rep (n + 1) uL (app (SL 0) (app (SL 1) L))) = app uL (rep n uL (app uL (app (SL 0) (app (SL 1) L))))
    rw [e2]
  rw [e']; exact h

theorem pass_e1_row (n : Nat) (L R : Tape) :
    steps (26 * n + 196) ⟨rep n uL (app (SL 3) (app (SL 1) L)), app pk R, .E⟩ =
      some ⟨rep (n + 2) uL (app (SL 0) (rep 1 uL (app (SL 2) L))), R, .D⟩ := by
  have h := level_pass_e1 n L R
  have e := rep_rotate n [true] [true, false, true, false, true, true] uL rfl
    (app [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true] L)
  have e2 := rep_app_comm n uL (app (SL 0) (rep 1 uL (app (SL 2) L)))
  have e' : rep (n + 2) uL (app (SL 0) (rep 1 uL (app (SL 2) L))) = app uL (app [true] (rep n [true, false, true, false, true, true]
    (app [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true] L))) := by
    rw [e]
    show app uL (rep (n + 1) uL (app (SL 0) (rep 1 uL (app (SL 2) L)))) = app uL (rep n uL (app uL (app (SL 0) (rep 1 uL (app (SL 2) L)))))
    rw [e2]
  rw [e']; exact h

/-- The counter rule for a packet arriving at any row of markers of set S. -/
theorem row_step : ∀ (k : Nat) (ls ls' : List (Nat × Nat)), ls.length ≤ k → nxt ls = some ls' →
    ∀ (L R : Tape), ∃ s, steps s ⟨enc ls L, app pk R, .E⟩ = some ⟨enc ls' L, R, .D⟩ := by
  intro k
  induction k with
  | zero =>
    intro ls ls' hk h
    cases ls with
    | nil => simp [nxt] at h
    | cons a t => simp at hk
  | succ k ih =>
    intro ls ls' hk h L R
    match ls, h, hk with
    | [], h, _ => simp [nxt] at h
    | (0, n) :: r, h, _ =>
      simp [nxt] at h; subst h; exact ⟨_, turn0_row n (enc r L) R⟩
    | (1, n) :: r, h, _ =>
      simp [nxt] at h; subst h; exact ⟨_, turn1_row n (enc r L) R⟩
    | (2, n) :: r, h, _ =>
      simp [nxt] at h; subst h; exact ⟨_, turn2_row n (enc r L) R⟩
    | (3, n) :: [], h, _ => simp [nxt] at h
    | (3, n) :: (0, 0) :: r, h, _ =>
      simp [nxt] at h; subst h; exact ⟨_, pass_e0_row n (enc r L) R⟩
    | (3, n) :: (1, 0) :: r, h, _ =>
      simp [nxt] at h; subst h; exact ⟨_, pass_e1_row n (enc r L) R⟩
    | (3, n) :: (d + 2, 0) :: r, h, _ => simp [nxt] at h
    | (3, n) :: (d, m + 1) :: r, h, hk =>
      simp [nxt] at h
      obtain ⟨r', hr', rfl⟩ := h
      have hlen : ((d, m) :: r).length ≤ k := by simp at hk ⊢; omega
      obtain ⟨s, hs⟩ := ih ((d, m) :: r) r' hlen hr' L (app phiS (rep (n + 2) vR R))
      have h1 := pass_row n (enc ((d, m) :: r) L) R
      have h3 := back_row (n + 2) (enc r' L) R
      exact ⟨_, steps_seq trans (steps_seq trans h1 hs) h3⟩
    | (_ + 4, _) :: _, h, _ => simp [nxt] at h

/-- The top marker (set T) at digits 0 and 3, as they lie left of the head. -/
def T0L : List Bool := [false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]
def T3L : List Bool := [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
/-- The swept image of digit 0 of set T: 1^8 111110 1^8. -/
def phiT : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true]
/-- The tail `a 1^7` left of the head at a checkpoint. -/
def tailL : List Bool := [true, true, true, true, true, true, true, false, true]

/-- A whole trip with the top marker at digit 3, over any row of lower markers: from a checkpoint to the next one.
The top digit becomes 0 and its block gains a word; the row below follows the counter rule `nxt` (its first block
is written with the word the packet takes).  Four blank cells are used on the right. -/
theorem trip_carry (N d m : Nat) (r ls' : List (Nat × Nat)) (h : nxt ((d, m) :: r) = some ls') (L R : Tape) :
    ∃ s, steps s ⟨app tailL (rep (N + 1) uL (app T3L (enc ((d, m + 1) :: r) L))),
        app [true, true, false, false, false, false] R, .A⟩ =
      some ⟨app tailL (rep (N + 2) uL (app T0L (enc ls' L))), app [true, true] R, .A⟩ := by
  have h1 := top_pass_T N (enc ((d, m) :: r) L) R
  have e := rep_rotate (N + 1) [true, true, true, true, true] [false, true, true, true, true, true] vR rfl
    (app [false, true, true, true, true, true, true, true, false, false, false, false] R)
  have e1 := rep_app_comm (N + 1) vR (app [true, true, true, true, true, true, true, false, false, false, false] R)
  have h1' : steps (20 * N + 197) ⟨app tailL (rep (N + 1) uL (app T3L (enc ((d, m + 1) :: r) L))),
        app [true, true, false, false, false, false] R, .A⟩ =
      some ⟨enc ((d, m) :: r) L, app pk (app phiT (rep (N + 2) vR
        (app [true, true, true, true, true, true, true, false, false, false, false] R))), .E⟩ := by
    have e' : app pk (app phiT (rep (N + 2) vR (app [true, true, true, true, true, true, true, false, false, false, false] R))) =
        app pk (app phiT (app [true, true, true, true, true] (rep (N + 1) [false, true, true, true, true, true]
          (app [false, true, true, true, true, true, true, true, false, false, false, false] R)))) := by
      rw [e]
      show app pk (app phiT (rep (N + 2) vR (app [true, true, true, true, true, true, true, false, false, false, false] R))) =
        app pk (app phiT (rep (N + 1) vR (app vR (app [true, true, true, true, true, true, true, false, false, false, false] R))))
      rw [e1]
    rw [e']; exact h1
  obtain ⟨s, hs⟩ := row_step _ ((d, m) :: r) ls' (Nat.le_refl _) h L
    (app phiT (rep (N + 2) vR (app [true, true, true, true, true, true, true, false, false, false, false] R)))
  have h3 := top_back_T (N + 1) (enc ls' L) R
  exact ⟨_, steps_seq trans (steps_seq trans h1' hs) h3⟩

/-- Example: three lower markers at digits 3, 3, 1 (nearest first) under a top marker at 3 become 0, 0, 2. -/
example (L R : Tape) : ∃ s, steps s ⟨app tailL (rep 6 uL (app T3L (enc [(3, 5), (3, 4), (1, 7)] L))),
    app [true, true, false, false, false, false] R, .A⟩ =
    some ⟨app tailL (rep 7 uL (app T0L (enc [(0, 6), (0, 5), (2, 8)] L))), app [true, true] R, .A⟩ :=
  trip_carry 5 3 4 [(3, 4), (1, 7)] _ (by simp [nxt]) L R

end H60438

namespace H60438
open TM
/-- The stock: k markers at digit 0 with empty blocks are the word a^(7k). -/
theorem enc_stock (k : Nat) (L : Tape) : enc (List.replicate k (0, 0)) L = rep k (SL 0) L := by
  induction k with
  | zero => rfl
  | succ k ih => show app (SL 0) (enc (List.replicate k (0, 0)) L) = app (SL 0) (rep k (SL 0) L); rw [ih]

/-- Example of a carry out of the lowest marker into the stock: under a top marker at 3, one lower marker at 3
with a stock of three more a^7 on its left.  One a^7 becomes a marker at digit 1 with an empty block. -/
example (L R : Tape) : ∃ s, steps s ⟨app tailL (rep 6 uL (app T3L (enc [(3, 5), (0, 0), (0, 0), (0, 0)] L))),
    app [true, true, false, false, false, false] R, .A⟩ =
    some ⟨app tailL (rep 7 uL (app T0L (enc [(0, 6), (1, 0), (0, 0), (0, 0)] L))), app [true, true] R, .A⟩ :=
  trip_carry 5 3 4 [(0, 0), (0, 0), (0, 0)] _ (by simp [nxt]) L R
end H60438

namespace H60438
open TM

/-- The top marker at digits 3 and 0 followed (leftwards) by the fixed string J of the first counter, and the
swept form of J with the top marker at 0 (it has runs of zeros). -/
def T3JL : List Bool := [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]
def T0JL : List Bool := [false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]
def YJ : List Bool := [true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true]

/-- The counter rule always leaves at least one word in the first block of the row. -/
theorem nxt_pos : ∀ (ls ls' : List (Nat × Nat)), nxt ls = some ls' → ∃ d b rest, ls' = (d, b + 1) :: rest := by
  intro ls ls' h
  match ls, h with
  | [], h => simp [nxt] at h
  | (0, n) :: r, h => simp [nxt] at h; exact ⟨1, n, r, h.symm⟩
  | (1, n) :: r, h => simp [nxt] at h; exact ⟨2, n + 1, r, h.symm⟩
  | (2, n) :: r, h => simp [nxt] at h; exact ⟨3, n, r, h.symm⟩
  | (3, n) :: [], h => simp [nxt] at h
  | (3, n) :: (0, 0) :: r, h => simp [nxt] at h; exact ⟨0, n + 1, _, h.symm⟩
  | (3, n) :: (1, 0) :: r, h => simp [nxt] at h; exact ⟨0, n + 1, _, h.symm⟩
  | (3, n) :: (d + 2, 0) :: r, h => simp [nxt] at h
  | (3, n) :: (d, m + 1) :: r, h =>
    simp [nxt] at h
    obtain ⟨r', _, rfl⟩ := h
    exact ⟨0, n + 1, r', rfl⟩
  | (_ + 4, _) :: _, h => simp [nxt] at h

/-- The first counter as it is on the tape of the run (with the string J below the top marker): a whole trip
with the top marker at digit 3 over any row of lower markers, from a checkpoint to the next.  The row may end in
stock (markers at digit 0 with empty blocks, `enc_stock`). -/
theorem trip_carry_J (N d m : Nat) (r ls' : List (Nat × Nat)) (h : nxt ((d, m) :: r) = some ls') (L R : Tape) :
    ∃ s, steps s ⟨app tailL (rep (N + 1) uL (app T3JL (enc ((d, m + 1) :: r) L))),
        app [true, true, false, false, false, false] R, .A⟩ =
      some ⟨app tailL (rep (N + 2) uL (app T0JL (enc ls' L))), app [true, true] R, .A⟩ := by
  have h1 := top_pass_JT N (enc ((d, m) :: r) L) R
  have e := rep_rotate (N + 1) [true, true, true, true, true] [false, true, true, true, true, true] vR rfl
    (app [false, true, true, true, true, true, true, true, false, false, false, false] R)
  have e1 := rep_app_comm (N + 1) vR (app [true, true, true, true, true, true, true, false, false, false, false] R)
  have h1' : steps (20 * N + 425) ⟨app tailL (rep (N + 1) uL (app T3JL (enc ((d, m + 1) :: r) L))),
        app [true, true, false, false, false, false] R, .A⟩ =
      some ⟨enc ((d, m) :: r) L, app pk (app YJ (rep (N + 2) vR (app [true, true, true, true, true, true, true, false, false, false, false] R))), .E⟩ := by
    have e' : app pk (app YJ (rep (N + 2) vR (app [true, true, true, true, true, true, true, false, false, false, false] R))) =
        app pk (app YJ (app [true, true, true, true, true] (rep (N + 1) [false, true, true, true, true, true]
          (app [false, true, true, true, true, true, true, true, false, false, false, false] R)))) := by
      rw [e]
      show app pk (app YJ (rep (N + 2) vR (app [true, true, true, true, true, true, true, false, false, false, false] R))) =
        app pk (app YJ (rep (N + 1) vR (app vR (app [true, true, true, true, true, true, true, false, false, false, false] R))))
      rw [e1]
    rw [e']; exact h1
  obtain ⟨s, hs⟩ := row_step _ ((d, m) :: r) ls' (Nat.le_refl _) h L (app YJ (rep (N + 2) vR (app [true, true, true, true, true, true, true, false, false, false, false] R)))
  obtain ⟨d', b, rest, rfl⟩ := nxt_pos _ _ h
  have h3 := top_back_JT (N + 1) (enc ((d', b) :: rest) L) R
  exact ⟨_, steps_seq trans (steps_seq trans h1' hs) h3⟩

end H60438
