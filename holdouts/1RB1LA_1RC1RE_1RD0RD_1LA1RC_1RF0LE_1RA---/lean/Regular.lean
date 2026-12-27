import Induct
import RegMoves

/-!
# A left end that never runs out: tapes on which 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA--- never halts

Hand-written on top of `Induct.lean` and `RegMoves.lean`.  `LE i j` is the regular left end: tip i on blank tape and j
copies of `u Q`.  `left_step`: a packet that reaches it always comes back, and the left end is regular again, longer.
`row_regular`: the same for every row of markers and blocks to the right of it.  `regular_never_halts`: so every tape
of the first counter's form with a regular left end runs forever.
-/

namespace H60438

open TM

/-- The regular left end: j copies of `Q u` (nearest first), then tip i on blank tape. -/
def LE (i : Nat) : Nat → Tape
  | 0 => app (XT i) blank
  | j + 1 => app QL (app uL (LE i j))

theorem app_zeros : ∀ (l : List Bool), l.all (· == false) = true → app l blank = blank
  | [], _ => rfl
  | false :: l, h => by
    show cons false (app l blank) = blank
    rw [app_zeros l (by simpa using h), cons_false_blank]
  | true :: l, h => by simp at h

theorem tip0 (R : Tape) : ∃ s, steps s ⟨app (XT 0) blank, app pk R, .E⟩ = some ⟨app uL (app QL (app uL (app (XT 1) blank))), R, .D⟩ := by
  have h := tip_0 blank R
  have a : app zb0 blank = blank := app_zeros _ rfl
  have b : app zc0 blank = blank := app_zeros _ rfl
  have h' : steps _ ⟨app (XT 0) (app zb0 blank), app pk R, .E⟩ = some ⟨app uL (app QL (app uL (app (XT 1) (app zc0 blank)))), R, .D⟩ := h
  rw [a, b] at h'; exact ⟨_, h'⟩

theorem tip1 (R : Tape) : ∃ s, steps s ⟨app (XT 1) blank, app pk R, .E⟩ = some ⟨app uL (app (XT 2) blank), R, .D⟩ := by
  have h := tip_1 blank R
  have a : app zb1 blank = blank := app_zeros _ rfl
  have b : app zc1 blank = blank := app_zeros _ rfl
  have h' : steps _ ⟨app (XT 1) (app zb1 blank), app pk R, .E⟩ = some ⟨app uL (app (XT 2) (app zc1 blank)), R, .D⟩ := h
  rw [a, b] at h'; exact ⟨_, h'⟩

theorem tip2 (R : Tape) : ∃ s, steps s ⟨app (XT 2) blank, app pk R, .E⟩ = some ⟨app uL (app (XT 3) blank), R, .D⟩ := by
  have h := tip_2 blank R
  have a : app zb2 blank = blank := app_zeros _ rfl
  have b : app zc2 blank = blank := app_zeros _ rfl
  have h' : steps _ ⟨app (XT 2) (app zb2 blank), app pk R, .E⟩ = some ⟨app uL (app (XT 3) (app zc2 blank)), R, .D⟩ := h
  rw [a, b] at h'; exact ⟨_, h'⟩

theorem tip3 (R : Tape) : ∃ s, steps s ⟨app (XT 3) blank, app pk R, .E⟩ = some ⟨app uL (app (XT 4) blank), R, .D⟩ := by
  have h := tip_3 blank R
  have a : app zb3 blank = blank := app_zeros _ rfl
  have b : app zc3 blank = blank := app_zeros _ rfl
  have h' : steps _ ⟨app (XT 3) (app zb3 blank), app pk R, .E⟩ = some ⟨app uL (app (XT 4) (app zc3 blank)), R, .D⟩ := h
  rw [a, b] at h'; exact ⟨_, h'⟩

theorem tip4 (R : Tape) : ∃ s, steps s ⟨app (XT 4) blank, app pk R, .E⟩ = some ⟨app uL (app (XT 0) blank), R, .D⟩ := by
  have h := tip_4 blank R
  have a : app zb4 blank = blank := app_zeros _ rfl
  have b : app zc4 blank = blank := app_zeros _ rfl
  have h' : steps _ ⟨app (XT 4) (app zb4 blank), app pk R, .E⟩ = some ⟨app uL (app (XT 0) (app zc4 blank)), R, .D⟩ := h
  rw [a, b] at h'; exact ⟨_, h'⟩

/-- A packet that reaches a regular left end comes back with a word u, and the left end is regular again. -/
theorem left_step : ∀ (j i : Nat), i < 5 → ∀ R : Tape, ∃ s i' j', i' < 5 ∧
    steps s ⟨LE i j, app pk R, .E⟩ = some ⟨app uL (LE i' j'), R, .D⟩ := by
  intro j
  induction j with
  | zero =>
    intro i hi R
    match i, hi with
    | 0, _ => obtain ⟨s, h⟩ := tip0 R; exact ⟨s, 1, 1, by omega, h⟩
    | 1, _ => obtain ⟨s, h⟩ := tip1 R; exact ⟨s, 2, 0, by omega, h⟩
    | 2, _ => obtain ⟨s, h⟩ := tip2 R; exact ⟨s, 3, 0, by omega, h⟩
    | 3, _ => obtain ⟨s, h⟩ := tip3 R; exact ⟨s, 4, 0, by omega, h⟩
    | 4, _ => obtain ⟨s, h⟩ := tip4 R; exact ⟨s, 0, 0, by omega, h⟩
    | n + 5, h => omega
  | succ j ih =>
    intro i hi R
    obtain ⟨s, i', j', hi', h⟩ := ih i hi (app QY R)
    have h1 : steps _ ⟨app QL (app uL (LE i j)), app pk R, .E⟩ = some ⟨LE i j, app pk (app QY R), .E⟩ := reg_pass (LE i j) R
    have h3 : steps _ ⟨app uL (LE i' j'), app QY R, .D⟩ = some ⟨app uL (app QL (app uL (LE i' j'))), R, .D⟩ :=
      reg_back (app uL (LE i' j')) R
    exact ⟨_, i', j' + 1, hi', steps_seq trans (steps_seq trans h1 h) h3⟩

/-- Rows on which the counter runs: digits below 4, no empty block. -/
def good : List (Nat × Nat) → Prop
  | [] => True
  | (d, n) :: r => d < 4 ∧ 0 < n ∧ good r

/-- The tape left of the head: a row of markers and blocks, one word u, and a regular left end. -/
def regL (ls : List (Nat × Nat)) (i j : Nat) : Tape := enc ls (app uL (LE i j))

/-- Taking one word u from the first block of a row (or the word next to the left end). -/
def arr : List (Nat × Nat) → Nat → Nat → Tape
  | [], i, j => LE i j
  | (d, n) :: r, i, j => rep (n - 1) uL (app (SL d) (regL r i j))

theorem regL_arr (ls : List (Nat × Nat)) (h : good ls) (i j : Nat) : regL ls i j = app uL (arr ls i j) := by
  match ls, h with
  | [], _ => rfl
  | (d, n + 1) :: r, _ => rfl
  | (d, 0) :: r, h => exact absurd h.2.1 (Nat.lt_irrefl 0)

/-- A packet that arrives at any good row over a regular left end comes back, and the tape has the same form. -/
theorem row_regular : ∀ (ls : List (Nat × Nat)), good ls → ∀ (i j : Nat), i < 5 → ∀ R : Tape,
    ∃ s ls' i' j', good ls' ∧ i' < 5 ∧ steps s ⟨arr ls i j, app pk R, .E⟩ = some ⟨regL ls' i' j', R, .D⟩ := by
  intro ls
  induction ls with
  | nil =>
    intro _ i j hi R
    obtain ⟨s, i', j', hi', h⟩ := left_step j i hi R
    exact ⟨s, [], i', j', trivial, hi', h⟩
  | cons a r ih =>
    intro hg i j hi R
    match a, hg with
    | (0, n + 1), hg => exact ⟨_, (1, n + 1) :: r, i, j, ⟨by omega, by omega, hg.2.2⟩, hi, turn0_row n (regL r i j) R⟩
    | (1, n + 1), hg => exact ⟨_, (2, n + 2) :: r, i, j, ⟨by omega, by omega, hg.2.2⟩, hi, turn1_row n (regL r i j) R⟩
    | (2, n + 1), hg => exact ⟨_, (3, n + 1) :: r, i, j, ⟨by omega, by omega, hg.2.2⟩, hi, turn2_row n (regL r i j) R⟩
    | (3, n + 1), hg =>
      obtain ⟨s, ls', i', j', hg', hi', h⟩ := ih hg.2.2 i j hi (app phiS (rep (n + 2) vR R))
      have h1 := pass_row n (arr r i j) R
      rw [← regL_arr r hg.2.2 i j] at h1
      have h3 := back_row (n + 2) (regL ls' i' j') R
      exact ⟨_, (0, n + 2) :: ls', i', j', ⟨by omega, by omega, hg'⟩, hi', steps_seq trans (steps_seq trans h1 h) h3⟩
    | (d + 4, _), hg => exact absurd hg.1 (by omega)
    | (_, 0), hg => exact absurd hg.2.1 (Nat.lt_irrefl 0)

/-- The top marker (set T) at its four digits. -/
def TL : Nat → List Bool
  | 0 => T0L
  | 1 => [true, true, true, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]
  | 2 => [false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]
  | _ => T3L

/-- A checkpoint of the counter over a regular left end: top digit d, top block of N + 3 words, row ls. -/
def top (d N : Nat) (ls : List (Nat × Nat)) (i j : Nat) : Config :=
  ⟨app tailL (rep (N + 3) uL (app (TL d) (regL ls i j))), app [true, true] blank, .A⟩

theorem right_blank : app [true, true, false, false, false, false] blank = app [true, true] blank := by
  show cons true (cons true (app [false, false, false, false] blank)) = _
  rw [app_zeros _ rfl]; rfl

/-- A tape that ends in `[true] ++ rep` in the rotated phase is the block in phase u. -/
theorem rot (n : Nat) (X : Tape) :
    app [true, true, true, true, true, true, true, false, true] (app [true] (rep n [true, false, true, false, true, true] X)) =
      app tailL (rep n uL (app [true] X)) := by
  rw [rep_rotate n [true] [true, false, true, false, true, true] uL rfl X]; rfl

theorem top0 (N : Nat) (L : Tape) : steps (26 * N + 122)
    ⟨app tailL (rep (N + 3) uL (app (TL 0) L)), app [true, true] blank, .A⟩ =
    some ⟨app tailL (rep (N + 3) uL (app (TL 1) L)), app [true, true] blank, .A⟩ := by
  have h := trip_T0 N L blank
  have e := rot (N + 3) (app ((TL 1).drop 1) L)
  have h' : steps (26 * N + 122) ⟨app tailL (rep (N + 3) uL (app (TL 0) L)), app [true, true, false, false, false, false] blank, .A⟩ =
    some ⟨app [true, true, true, true, true, true, true, false, true] (app [true] (rep (N + 3) [true, false, true, false, true, true] (app ((TL 1).drop 1) L))), app [true, true] blank, .A⟩ := h
  rw [e, right_blank] at h'; exact h'

theorem top1 (N : Nat) (L : Tape) : steps (26 * N + 212)
    ⟨app tailL (rep (N + 3) uL (app (TL 1) L)), app [true, true] blank, .A⟩ =
    some ⟨app tailL (rep (N + 4) uL (app (TL 2) L)), app [true, true] blank, .A⟩ := by
  have h := trip_T1 N L blank
  have e := rot (N + 3) (app (uL.drop 1) (app (TL 2) L))
  have e2 := rep_app_comm (N + 3) uL (app (TL 2) L)
  have h' : steps (26 * N + 212) ⟨app tailL (rep (N + 3) uL (app (TL 1) L)), app [true, true, false, false, false, false] blank, .A⟩ =
    some ⟨app [true, true, true, true, true, true, true, false, true] (app [true] (rep (N + 3) [true, false, true, false, true, true] (app (uL.drop 1) (app (TL 2) L)))), app [true, true] blank, .A⟩ := h
  rw [e, right_blank] at h'
  have e3 : app tailL (rep (N + 4) uL (app (TL 2) L)) = app tailL (rep (N + 3) uL (app [true] (app (uL.drop 1) (app (TL 2) L)))) := by
    show app tailL (rep (N + 3 + 1) uL (app (TL 2) L)) = _
    rw [← e2]; rfl
  rw [e3]; exact h'

theorem top2 (N : Nat) (L : Tape) : steps (26 * N + 122)
    ⟨app tailL (rep (N + 3) uL (app (TL 2) L)), app [true, true] blank, .A⟩ =
    some ⟨app tailL (rep (N + 3) uL (app (TL 3) L)), app [true, true] blank, .A⟩ := by
  have h := trip_T2 N L blank
  have e := rot (N + 3) (app ((TL 3).drop 1) L)
  have h' : steps (26 * N + 122) ⟨app tailL (rep (N + 3) uL (app (TL 2) L)), app [true, true, false, false, false, false] blank, .A⟩ =
    some ⟨app [true, true, true, true, true, true, true, false, true] (app [true] (rep (N + 3) [true, false, true, false, true, true] (app ((TL 3).drop 1) L))), app [true, true] blank, .A⟩ := h
  rw [e, right_blank] at h'; exact h'

/-- The carry out of the top marker over a good row and a regular left end. -/
theorem top3 (N : Nat) (ls : List (Nat × Nat)) (hg : good ls) (i j : Nat) (hi : i < 5) :
    ∃ s ls' i' j', good ls' ∧ i' < 5 ∧ steps (s + 1) (top 3 N ls i j) = some (top 0 (N + 1) ls' i' j') := by
  let R0 : Tape := app [true, true, true, true, true, true, true, false, false, false, false] blank
  have h1 := top_pass_T (N + 2) (arr ls i j) blank
  have e := rep_rotate (N + 3) [true, true, true, true, true] [false, true, true, true, true, true] vR rfl
    (app [false, true, true, true, true, true, true, true, false, false, false, false] blank)
  have e1 := rep_app_comm (N + 3) vR R0
  have e' : app pk (app phiT (rep (N + 4) vR R0)) =
      app pk (app phiT (app [true, true, true, true, true] (rep (N + 3) [false, true, true, true, true, true]
        (app [false, true, true, true, true, true, true, true, false, false, false, false] blank)))) := by
    rw [e]
    show app pk (app phiT (rep (N + 4) vR R0)) = app pk (app phiT (rep (N + 3) vR (app vR R0)))
    rw [e1]
  have h1' : steps (20 * (N + 2) + 197) (top 3 N ls i j) = some ⟨arr ls i j, app pk (app phiT (rep (N + 4) vR R0)), .E⟩ := by
    rw [e']; unfold top; rw [regL_arr ls hg i j, ← right_blank]; exact h1
  obtain ⟨s, ls', i', j', hg', hi', h⟩ := row_regular ls hg i j hi (app phiT (rep (N + 4) vR R0))
  have h3 := top_back_T (N + 3) (regL ls' i' j') blank
  obtain ⟨k, h3'⟩ : ∃ k, steps k ⟨regL ls' i' j', app phiT (rep (N + 4) vR R0), .D⟩ = some (top 0 (N + 1) ls' i' j') := ⟨_, h3⟩
  have hh := steps_seq trans (steps_seq trans h1' h) h3'
  exact ⟨20 * (N + 2) + 196 + s + k, ls', i', j', hg', hi', steps_congr trans (by omega) hh⟩

/-- An invariant that is reached again after at least one step, for ever, excludes halting. -/
theorem never_of_invariant (P : Config → Prop) (h : ∀ c, P c → ∃ s c', P c' ∧ steps (s + 1) c = some c') :
    ∀ c, P c → ¬ Halts trans c := by
  intro c hc
  have far : ∀ n, ∃ m c', n ≤ m ∧ P c' ∧ steps m c = some c' := by
    intro n
    induction n with
    | zero => exact ⟨0, c, Nat.le_refl _, hc, rfl⟩
    | succ n ih =>
      obtain ⟨m, c1, hm, h1, h2⟩ := ih
      obtain ⟨s, c2, h3, h4⟩ := h c1 h1
      exact ⟨m + (s + 1), c2, by omega, h3, steps_seq trans h2 h4⟩
  apply not_halts_of_forall
  intro n
  obtain ⟨m, c', hm, _, h2⟩ := far n
  have : n + (m - n) = m := by omega
  rw [← this] at h2
  exact steps_le trans h2

/-- **Every tape of the counter's form with a regular left end runs forever**: any digits, any block lengths
(at least one word, three in the top block), any number of markers, any length of the left end. -/
theorem regular_never_halts (d N : Nat) (ls : List (Nat × Nat)) (i j : Nat) (hd : d < 4) (hg : good ls) (hi : i < 5) :
    ¬ Halts trans (top d N ls i j) := by
  apply never_of_invariant (fun c => ∃ d N ls i j, d < 4 ∧ good ls ∧ i < 5 ∧ c = top d N ls i j)
  · rintro c ⟨d, N, ls, i, j, hd, hg, hi, rfl⟩
    match d, hd with
    | 0, _ => exact ⟨26 * N + 121, _, ⟨1, N, ls, i, j, by omega, hg, hi, rfl⟩, top0 N _⟩
    | 1, _ => exact ⟨26 * N + 211, _, ⟨2, N + 1, ls, i, j, by omega, hg, hi, rfl⟩, top1 N _⟩
    | 2, _ => exact ⟨26 * N + 121, _, ⟨3, N, ls, i, j, by omega, hg, hi, rfl⟩, top2 N _⟩
    | 3, _ =>
      obtain ⟨s, ls', i', j', hg', hi', h⟩ := top3 N ls hg i j hi
      exact ⟨s, _, ⟨0, N + 1, ls', i', j', by omega, hg', hi', rfl⟩, h⟩
    | d + 4, h => omega
  · exact ⟨d, N, ls, i, j, hd, hg, hi, rfl⟩

end H60438
