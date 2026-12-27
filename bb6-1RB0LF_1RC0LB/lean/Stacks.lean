import Macro

/-!
# The two-stack form, for long runs

From one F pass to the next the macro machine works at one place of its word.  Here a configuration is kept at that
place: C has crossed the segments `S` (closed blocks, the last one first) and `u` (still open), and the word `W` lies
ahead.  `srun` is the loop of `c/fastrun.c` on these stacks: it either crosses a gap of 2 cells, or turns, erases a
block and starts the next pass, and so never scans the crossed part again.  Together with the stacks it adds up a
lower bound for the machine's steps.  `srun_sound` proves that the machine follows it.
-/

namespace BB6e

open TM

/-- The word ahead, as one chain: segments with their gaps, and the last segment. -/
inductive Word where
  | last (mt : Nat)
  | seg (m g : Nat) (W : Word)
  deriving DecidableEq, Repr, Inhabited

def Word.ws : Word → List (Nat × Nat)
  | .last _ => []
  | .seg m g W => (m, g) :: W.ws

def Word.mt : Word → Nat
  | .last mt => mt
  | .seg _ _ W => W.mt

/-- The configuration of the machine: C behind the open segment `u`. -/
def senc (u : Nat) (S : List Nat) (W : Word) : Config := cscan S u W.ws W.mt

/-- Steps counted so far, and the stacks. -/
structure SC where
  c : Nat
  u : Nat
  S : List Nat
  W : Word
  deriving DecidableEq, Repr, Inhabited

/-- `t` rounds of the loop; `none` if it gets stuck. -/
def srun : Nat → Nat → Nat → List Nat → Word → Option SC
  | 0, c, u, S, W => some ⟨c, u, S, W⟩
  | t + 1, c, u, S, .last mt =>
    match S with
    | [] => srun t (c + (4 * mt + 2 * u + 21)) 0 [] (.seg 1 (u + 1) (.last mt))
    | j :: S => srun t (c + (4 * mt + 2 * u + 2 * j + 23)) 0 S (.seg (j + 2) (u + 1) (.last mt))
  | t + 1, c, u, S, .seg m g W =>
    if g = 1 then srun t (c + (2 * m + 3)) m (u :: S) W
    else if g = 0 then
      if m = 0 then none
      else match W with
        | .last mt =>
          if mt = 0 then srun t (c + 1) 0 S (.last (u + 2))
          else srun t (c + 1) 0 S (.seg (u + 2) (m - 1) (.last (mt - 1)))
        | .seg m' g' W => if m' = 0 then none else srun t (c + 1) 0 S (.seg (u + 2) (m - 1) (.seg (m' - 1) g' W))
    else match S with
      | [] => srun t (c + (4 * m + 2 * u + 21)) 0 [] (.seg 1 (u + 1) (.seg m (g - 2) W))
      | j :: S =>
        if u = 0 then
          if 4 ≤ g then srun t (c + (8 * m + 6 * j + 57)) 0 S (.seg 2 (j + 3) (.seg m (g - 4) W))
          else srun t (c + (4 * m + 4 * j + 30)) (j + 2) (0 :: S) (.seg m (g - 2) W)
        else if u = 2 then
          match S with
          | [] => srun t (c + (4 * m + 2 * j + 27)) 0 [] (.seg (j + 2) 3 (.seg m (g - 2) W))
          | i :: S => srun t (c + (4 * m + 8 * j + 4 * i + 72)) (j + 2) ((i + 2) :: 0 :: S) (.seg m (g - 2) W)
        else srun t (c + (4 * m + 2 * u + 2 * j + 23)) 0 S (.seg (j + 2) (u + 1) (.seg m (g - 2) W))

/-- The turn at the far end of a gap of 4 cells or more, up to the B pass. -/
theorem s_far (u m : Nat) (S : List Nat) (Q : Tape) :
    ∃ n, 4 * m + 2 * u + 13 ≤ n ∧
      steps n ⟨rep u [true, true] (cons false (encL S)),
        app [false, true] (rep m [false, true] (app [false, false, false, false] Q)), .C⟩ =
        some ⟨encL S, app [false, false, false, false]
          (rep (u + 1) [false, false] (cons true (rep m [false, true] Q))), .B⟩ :=
  end_big u m (encL S) Q

/-- The B pass and the first step of the next F pass. -/
theorem s_back_cons (j : Nat) (S : List Nat) (Q : Tape) :
    ∃ n, 2 * j + 10 ≤ n ∧ steps n ⟨encL (j :: S), app [false, false, false, false] Q, .B⟩ =
      some ⟨cons false (encL S), app [false, true] (rep (j + 2) [false, true] Q), .C⟩ := by
  obtain ⟨n, hn, h⟩ := b_pass (j + 1) (encL S) Q
  exact ⟨n + 1, by omega, steps_seq trans h (start_F (encL S) _)⟩

theorem s_back_nil (Q : Tape) :
    ∃ n, 8 ≤ n ∧ steps n ⟨encL [], app [false, false, false, false] Q, .B⟩ =
      some ⟨cons false (encL []), app [false, true] (rep 1 [false, true] Q), .C⟩ := by
  obtain ⟨n, hn, h⟩ := b_pass 0 blank Q
  rw [show rep 0 [true, true] (cons false blank) = encL [] from cons_false_blank] at h
  exact ⟨n + 1, by omega, steps_seq trans h (start_F blank _)⟩

theorem last_tape (mt : Nat) : rep mt [false, true] blank = rep mt [false, true] (app [false, false, false, false] blank) := by
  rw [app_false_blank _ (by decide)]

/-- A turn at two 1s side by side: the macro machine gives the next F pass, and at least one step is made. -/
theorem s_near (u : Nat) (S : List Nat) (W : Word) (m : Nat) (M : MC) (S' : List Nat) (W' : Word)
    (h₁ : fscan S u ((m, 0) :: W.ws) W.mt = some M) (h₂ : mstep M = some (.F S' W'.ws W'.mt)) :
    ∃ n, 1 ≤ n ∧ steps n (senc u S (.seg m 0 W)) = some (senc 0 S' W') := by
  obtain ⟨n, h⟩ := fscan_sound _ S u _ M h₁
  obtain ⟨k, hk, h'⟩ := mstep_sound M _ h₂
  exact ⟨n + k + 1, by omega, steps_seq trans (steps_seq trans h h') (start_F (encL S') _)⟩

/-- Crossing a gap of 2 cells. -/
theorem s_cross (u m : Nat) (S : List Nat) (W : Word) :
    ∃ n, 2 * m + 3 ≤ n ∧ steps n (senc u S (.seg m 1 W)) = some (senc m (u :: S) W) :=
  ⟨3 + m * 2, by omega, unit_cross m _ (app [false, true] (encW W.ws W.mt))⟩

/-- A turn at a gap of 4 cells or more. -/
theorem s_turn (u j m g : Nat) (S : List Nat) (W : Word) :
    ∃ n, 4 * m + 2 * u + 2 * j + 23 ≤ n ∧
      steps n (senc u (j :: S) (.seg m (g + 2) W)) = some (senc 0 S (.seg (j + 2) (u + 1) (.seg m g W))) := by
  obtain ⟨n, hn, h₁⟩ := s_far u m (j :: S) (rep g [false, false] (cons true (encW W.ws W.mt)))
  obtain ⟨k, hk, h₂⟩ := s_back_cons j S (rep (u + 1) [false, false] (cons true (rep m [false, true]
    (rep g [false, false] (cons true (encW W.ws W.mt))))))
  exact ⟨n + k, by omega, steps_seq trans h₁ h₂⟩

/-- Lower bounds add up along a run. -/
theorem s_add {a k l : Nat} {x y z : Config} (h₁ : ∃ n, k ≤ n ∧ steps n x = some y)
    (h₂ : ∃ n, l ≤ n ∧ steps n y = some z) (h : a ≤ k + l) : ∃ n, a ≤ n ∧ steps n x = some z := by
  obtain ⟨n, hn, h₁⟩ := h₁
  obtain ⟨m, hm, h₂⟩ := h₂
  exact ⟨n + m, by omega, steps_seq trans h₁ h₂⟩

/-- **The loop is sound**: the machine makes at least the steps it counts. -/
theorem srun_sound (t : Nat) : ∀ (c u : Nat) (S : List Nat) (W : Word) (r : SC), srun t c u S W = some r →
    ∃ n, r.c ≤ c + n ∧ steps n (senc u S W) = some (senc r.u r.S r.W) := by
  induction t with
  | zero =>
    intro c u S W r h
    simp only [srun, Option.some.injEq] at h
    subst h
    exact ⟨0, Nat.le_refl _, rfl⟩
  | succ t ih =>
    intro c u S W r h
    -- one round with at least `k` steps, then the rest
    have go : ∀ {k u' S' W'}, (∃ n, k ≤ n ∧ steps n (senc u S W) = some (senc u' S' W')) →
        srun t (c + k) u' S' W' = some r → ∃ n, r.c ≤ c + n ∧ steps n (senc u S W) = some (senc r.u r.S r.W) := by
      intro k u' S' W' ⟨a, ha, h₁⟩ h₂
      obtain ⟨b, hb, h₃⟩ := ih _ _ _ _ _ h₂
      exact ⟨a + b, by omega, steps_seq trans h₁ h₃⟩
    cases W with
    | last mt =>
      have far := s_far u mt S blank
      rw [← last_tape] at far
      cases S with
      | nil =>
        refine go ?_ h
        obtain ⟨n, hn, h₁⟩ := far
        obtain ⟨k, hk, h₂⟩ := s_back_nil (rep (u + 1) [false, false] (cons true (rep mt [false, true] blank)))
        exact ⟨n + k, by omega, steps_seq trans h₁ h₂⟩
      | cons j S =>
        refine go ?_ h
        obtain ⟨n, hn, h₁⟩ := far
        obtain ⟨k, hk, h₂⟩ := s_back_cons j S (rep (u + 1) [false, false] (cons true (rep mt [false, true] blank)))
        exact ⟨n + k, by omega, steps_seq trans h₁ h₂⟩
    | seg m g W =>
      simp only [srun] at h
      by_cases g1 : g = 1
      · subst g1
        simp only [ite_true] at h
        refine go ⟨_, ?_, unit_cross m _ (app [false, true] (encW W.ws W.mt))⟩ h
        omega
      simp only [g1, ite_false] at h
      by_cases g0 : g = 0
      · subst g0
        simp only [ite_true] at h
        by_cases m0 : m = 0
        · simp [m0] at h
        simp only [m0, ite_false] at h
        cases W with
        | last mt =>
          by_cases t0 : mt = 0
          · simp only [t0, ite_true] at h
            subst t0
            refine go (s_near u S _ m (.Binf (u :: S)) S _ ?_ rfl) h
            simp [fscan, m0, Word.ws, Word.mt]
          · simp only [t0, ite_false] at h
            refine go (s_near u S _ m (.B (u :: S) m [] (mt - 1)) S (.seg (u + 2) (m - 1) (.last (mt - 1))) ?_ ?_) h
            · simp [fscan, m0, t0, Word.ws, Word.mt]
            · simp [mstep, m0, Word.ws, Word.mt]
        | seg m' g' W =>
          simp only at h
          by_cases t0 : m' = 0
          · simp [t0] at h
          simp only [t0, ite_false] at h
          refine go (s_near u S _ m (.B (u :: S) m ((m' - 1, g') :: W.ws) W.mt) S
            (.seg (u + 2) (m - 1) (.seg (m' - 1) g' W)) ?_ ?_) h
          · simp [fscan, m0, t0, Word.ws, Word.mt]
          · simp [mstep, m0, Word.ws, Word.mt]
      simp only [g0, ite_false] at h
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
      cases S with
      | nil =>
        refine go ?_ h
        obtain ⟨n, hn, h₁⟩ := s_far u m [] (rep g' [false, false] (cons true (encW W.ws W.mt)))
        obtain ⟨k, hk, h₂⟩ := s_back_nil (rep (u + 1) [false, false] (cons true (rep m [false, true]
          (rep g' [false, false] (cons true (encW W.ws W.mt))))))
        exact ⟨n + k, by omega, steps_seq trans h₁ h₂⟩
      | cons j S =>
        simp only at h
        by_cases u0 : u = 0
        · simp only [u0, ite_true] at h
          subst u0
          by_cases g4 : 4 ≤ g' + 2
          · simp only [g4, ite_true] at h
            obtain ⟨g'', rfl⟩ : ∃ g'', g' = g'' + 2 := ⟨g' - 2, by omega⟩
            exact go (s_add (s_add (s_turn 0 j m (g'' + 2) S W) (s_cross 0 (j + 2) S _) (Nat.le_refl _))
              (s_turn (j + 2) 0 m g'' S W) (by omega)) h
          · simp only [g4, ite_false] at h
            exact go (s_add (s_turn 0 j m g' S W) (s_cross 0 (j + 2) S _) (by omega)) h
        simp only [u0, ite_false] at h
        by_cases u2 : u = 2
        · simp only [u2, ite_true] at h
          subst u2
          cases S with
          | nil => exact go (s_add (s_turn 2 j m g' [] W) ⟨0, Nat.le_refl _, rfl⟩ (by omega)) h
          | cons i S =>
            exact go (s_add (s_add (s_turn 2 j m g' (i :: S) W) (s_turn 0 i (j + 2) 1 S _) (Nat.le_refl _))
              (s_add (s_cross 0 (i + 2) S _) (s_cross (i + 2) (j + 2) (0 :: S) _) (Nat.le_refl _)) (by omega)) h
        · simp only [u2, ite_false] at h
          exact go (s_turn u j m g' S W) h

/-- The start: soon after blank tape C stands behind an open segment 0 (`M0`, its B pass and one step). -/
def s0 : SC := ⟨0, 0, [], .seg 1 0 (.last 1)⟩

theorem blank_to_s0 : ∃ n, steps n init = some (senc 0 [] (.seg 1 0 (.last 1))) := by
  obtain ⟨n, -, h⟩ := mstep_sound M0 (.F [] [(1, 0)] 1) rfl
  exact ⟨12 + n + 1, steps_seq trans (steps_seq trans blank_to_M0 h) (start_F blank _)⟩

/-- One piece of a long run: `t` rounds lead from `x` to `y`. -/
def piece (t : Nat) (x y : SC) : Bool := srun t x.c x.u x.S x.W == some y

/-- All pieces between neighbouring entries of a list, each as its own task. -/
def pieces (t : Nat) (x : SC) : List SC → List (Task Bool)
  | [] => []
  | y :: l => Task.spawn (fun _ => piece t x y) :: pieces t y l

theorem pieces_sound (t : Nat) (l : List SC) : ∀ x : SC, (pieces t x l).all Task.get = true →
    ∃ n, (l.getLastD x).c ≤ x.c + n ∧
      steps n (senc x.u x.S x.W) = some (senc (l.getLastD x).u (l.getLastD x).S (l.getLastD x).W) := by
  induction l with
  | nil => intro x _; exact ⟨0, Nat.le_refl _, rfl⟩
  | cons y l ih =>
    intro x h
    simp only [pieces, List.all_cons, Bool.and_eq_true] at h
    have h₁ : piece t x y = true := h.1
    simp only [piece, beq_iff_eq] at h₁
    obtain ⟨a, ha, e₁⟩ := srun_sound t _ _ _ _ _ h₁
    obtain ⟨b, hb, e₂⟩ := ih y h.2
    rw [show (y :: l).getLastD x = l.getLastD y by cases l <;> rfl]
    exact ⟨a + b, by omega, steps_seq trans e₁ e₂⟩

/-- The start for the table started in state D on blank tape. -/
def sD : SC := ⟨0, 0, [], .last 0⟩

theorem blankD_to_sD : steps 4 (blankCfg St.D) = some (senc 0 [] (.last 0)) := by
  have h : ∀ L R : Tape, steps 4 ⟨cons false L, app [false, false] R, .D⟩ =
      some ⟨cons false L, app [false, true] R, .C⟩ := fun _ _ => rfl
  have h₁ := h blank blank
  rw [app_false_blank [false, false] (by decide)] at h₁
  show steps 4 ⟨blank, blank, .D⟩ = some ⟨cons false blank, app [false, true] blank, .C⟩
  rw [← h₁, cons_false_blank]

/-- The same for the start in state D. -/
theorem no_halt_of_piecesD {t : Nat} {l : List SC} (h : (pieces t sD l).all Task.get = true) :
    ∃ n c, (l.getLastD sD).c ≤ n ∧ steps n (blankCfg St.D) = some c := by
  obtain ⟨k, hk, h₂⟩ := pieces_sound t l sD h
  exact ⟨4 + k, _, by simp only [sD] at hk ⊢; omega, steps_seq trans blankD_to_sD h₂⟩

/-- If all pieces check, the machine makes the steps counted at the last entry from blank tape without halting. -/
theorem no_halt_of_pieces {t : Nat} {l : List SC} (h : (pieces t s0 l).all Task.get = true) :
    ∃ n c, (l.getLastD s0).c ≤ n ∧ steps n init = some c := by
  obtain ⟨n, hn⟩ := blank_to_s0
  obtain ⟨k, hk, h₂⟩ := pieces_sound t l s0 h
  exact ⟨n + k, _, by simp only [s0] at hk ⊢; omega, steps_seq trans hn h₂⟩

end BB6e
