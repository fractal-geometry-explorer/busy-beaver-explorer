import PassForm

/-!
# Tapes as lists of runs, for the chain from blank tape

`den d` is the tape `w₁^n₁ w₂^n₂ ... 0^inf` for `d = [(w₁, n₁), (w₂, n₂), ...]` (nearest run first).  Two such tapes
are equal when their cells agree up to trailing zeros (`den_congr`), which `decide` checks by evaluation.  This is how
the links of the chain in `Run*.lean` are glued: each link ends on a tape written one way and the next starts on the
same tape written another way (`glue`).
-/

namespace H68492.Run

open TM

/-- The tape of a list of runs. -/
def den : List (List Bool × Nat) → Tape
  | [] => blank
  | (w, n) :: d => rep n w (den d)

/-- Its cells. -/
def flat : List (List Bool × Nat) → List Bool
  | [] => []
  | (w, n) :: d => (List.replicate n w).flatten ++ flat d

/-- Drop trailing zeros. -/
def trim (l : List Bool) : List Bool := (l.reverse.dropWhile (· == false)).reverse

theorem rep_eq_app (n : Nat) (w : List Bool) (s : Tape) : rep n w s = app (List.replicate n w).flatten s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, List.replicate_succ, List.flatten_cons, app_app]

theorem den_eq (d : List (List Bool × Nat)) : den d = app (flat d) blank := by
  induction d with
  | nil => rfl
  | cons p d ih => obtain ⟨w, n⟩ := p; rw [den, flat, ih, rep_eq_app, app_app]

theorem app_append_false (l : List Bool) : app (l ++ [false]) blank = app l blank := by
  rw [← app_app]; show app l (cons false blank) = app l blank; rw [cons_false_blank]

theorem app_trim_aux : ∀ (r : List Bool), app (r.reverse) blank = app ((r.dropWhile (· == false)).reverse) blank
  | [] => rfl
  | false :: r => by
    rw [List.reverse_cons, app_append_false, app_trim_aux r]; rfl
  | true :: r => rfl

theorem app_trim (l : List Bool) : app l blank = app (trim l) blank := by
  have := app_trim_aux l.reverse
  rwa [List.reverse_reverse] at this

/-- Two lists of runs with the same cells, up to trailing zeros, give the same tape. -/
theorem den_congr {d₁ d₂ : List (List Bool × Nat)} (h : trim (flat d₁) = trim (flat d₂)) : den d₁ = den d₂ := by
  rw [den_eq, den_eq, app_trim, h, ← app_trim]

theorem chain {a b c : Config} (h1 : ∃ t, steps t a = some b) (h2 : ∃ t, steps t b = some c) :
    ∃ t, steps t a = some c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, steps_seq trans h1 h2⟩

/-- **Gluing.** A link whose two ends are written as other lists of runs than the chain's tapes. -/
theorem glue {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : List (List Bool × Nat)} {q q' : St} {n : Nat}
    (h : steps n ⟨den a₁, den a₂, q⟩ = some ⟨den b₁, den b₂, q'⟩)
    (e₁ : den a₁ = den c₁) (e₂ : den a₂ = den c₂) (e₃ : den b₁ = den d₁) (e₄ : den b₂ = den d₂) :
    ∃ t, steps t ⟨den c₁, den c₂, q⟩ = some ⟨den d₁, den d₂, q'⟩ := by
  rw [e₁, e₂, e₃, e₄] at h
  exact ⟨n, h⟩

/-- `glue` for a link given as an existence statement. -/
theorem glueE {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : List (List Bool × Nat)} {q q' : St}
    (h : ∃ n, steps n ⟨den a₁, den a₂, q⟩ = some ⟨den b₁, den b₂, q'⟩)
    (e₁ : den a₁ = den c₁) (e₂ : den a₂ = den c₂) (e₃ : den b₁ = den d₁) (e₄ : den b₂ = den d₂) :
    ∃ t, steps t ⟨den c₁, den c₂, q⟩ = some ⟨den d₁, den d₂, q'⟩ := by
  obtain ⟨n, h⟩ := h; exact glue h e₁ e₂ e₃ e₄

/-! The repeated rounds and the main loop, on lists of runs. -/

abbrev F : List Bool := [false]
abbrev T : List Bool := [true]
abbrev wa : List Bool := [true, false]
abbrev wb : List Bool := [true, true, false]

theorem eats_den (Ll Rl : List (List Bool × Nat)) (j k r Y : Nat) : ∃ t,
    steps t ⟨den ((T, k) :: Ll), den ((F, 1) :: (wa, r + 2 * j + 1) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, Y) :: Rl), .B⟩ =
      some ⟨den ((T, k + j) :: Ll), den ((F, 1) :: (wa, r + 1) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, Y + j) :: Rl), .B⟩ :=
  eats (den Ll) (den Rl) j k r Y

theorem unwinds_den (Ll Rl : List (List Bool × Nat)) (X i k Y : Nat) : ∃ t,
    steps t ⟨den ((T, k + 3 * i) :: Ll), den ((T, 1) :: (wa, X + 3) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, Y) :: Rl), .C⟩ =
      some ⟨den ((T, k) :: Ll), den ((T, 1) :: (wa, X + 3) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, Y + i) :: Rl), .C⟩ :=
  unwinds (den Ll) (den Rl) X i k Y

theorem unwsX1_den (Ll Rl : List (List Bool × Nat)) (i k Y : Nat) : ∃ t,
    steps t ⟨den ((T, k + 3 * i) :: Ll), den ((T, 1) :: (wa, 1) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, Y) :: Rl), .C⟩ =
      some ⟨den ((T, k) :: Ll), den ((T, 1) :: (wa, 1) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, Y + i) :: Rl), .C⟩ :=
  unwsX1 (den Ll) (den Rl) i k Y

theorem main_loops_den (Wl : List (List Bool × Nat)) (m i z : Nat) : ∃ t,
    steps t ⟨den [], den ((F, 1) :: (F, 1) :: (wa, 6 * i + 10) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, i + 1) ::
      (wa, z + 2 * m) :: (F, 1) :: (T, 1) :: (F, 1) :: Wl), .B⟩ =
      some ⟨den [], den ((F, 1) :: (F, 1) :: (wa, 6 * (i + m) + 10) :: (F, 1) :: (T, 1) :: (F, 1) :: (wb, i + m + 1) ::
      (wa, z) :: (F, 1) :: (T, 1) :: (F, 1) :: Wl), .B⟩ :=
  main_loops m i z (den Wl)

end H68492.Run
