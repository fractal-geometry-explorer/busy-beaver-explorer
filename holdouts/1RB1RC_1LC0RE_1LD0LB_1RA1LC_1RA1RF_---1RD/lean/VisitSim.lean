import Visit
import TM.Fin

/-! # A visit-level simulator, proved sound

The visit laws (`Visit.lean`) skip the crossings of the block; only the work in the region is run step by step.
That work is run on a finite window: the last `j` pairs `01` of the block, one more `1` (a sentinel) and the region
`r`, blank beyond; it stops the first time the head is on the sentinel.  A window run is a run on any tape that has
the window's cells there (`wsteps_over`), so it gives the hypothesis of a visit law for every block length.
`vrun v m r` runs `v` visits from the visit with `m + 1` pairs and region `r` and returns the next visit and the
steps taken (`vrun_sound`), or fails; it tries `j = 0, 1, 2, 3`.  Written by hand; the same text for the three
machines of the family.  Kernel only. -/

namespace H136824

open TM

/-! ## Runs on a window with an unknown tape on the left -/

/-- One step on the window; `none` if the machine halts or the head would leave the window on the left. -/
def wstep (c : FCfg St) : Option (FCfg St) :=
  match trans c.st (c.r.headD false) with
  | none => none
  | some (w, .R, s) => some ⟨w :: c.l, c.r.tail, s⟩
  | some (w, .L, s) =>
    match c.l with
    | [] => none
    | a :: l => some ⟨l, a :: w :: c.r.tail, s⟩

/-- The window with the tape `L` on its left. -/
def over (c : FCfg St) (L : Tape) : Config := ⟨app c.l L, app c.r blank, c.st⟩

theorem wstep_over {c c' : FCfg St} (h : wstep c = some c') (L : Tape) :
    step (over c L) = some (over c' L) := by
  obtain ⟨l, r, s⟩ := c
  simp only [wstep] at h
  simp only [step, TM.step, over, app_head]
  cases e : trans s (r.headD false) with
  | none => rw [e] at h; cases h
  | some t =>
    obtain ⟨w, d, s'⟩ := t
    rw [e] at h
    cases d with
    | R =>
      cases h
      simp only [app_cons, app_tail]
    | L =>
      cases l with
      | nil => cases h
      | cons a l =>
        cases h
        simp only [app_cons, app_tail, cons_zero, tail_cons]

/-- Run until the head is on the leftmost cell of the window (the sentinel); the result and the number of steps,
added to `a` (tail recursive). -/
def reg : Nat → FCfg St → Nat → Option (FCfg St × Nat)
  | 0, _, _ => none
  | f + 1, c, a =>
    match c.l with
    | [] => some (c, a)
    | _ :: _ =>
      match wstep c with
      | none => none
      | some c' => reg f c' (a + 1)

theorem reg_sound : ∀ (f : Nat) (c d : FCfg St) (a k : Nat), reg f c a = some (d, k) → ∀ L : Tape,
    ∃ k', k = a + k' ∧ steps k' (over c L) = some (over d L) ∧ d.l = []
  | 0, _, _, _, _, h, _ => by simp [reg] at h
  | f + 1, c, d, a, k, h, L => by
    simp only [reg] at h
    split at h
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, rfl, rfl, hl⟩
    · split at h
      · cases h
      · rename_i c' hc'
        obtain ⟨k', hk, h1, h2⟩ := reg_sound f c' d (a + 1) k h L
        refine ⟨1 + k', by omega, ?_, h2⟩
        exact steps_seq trans (show steps 1 (over c L) = some (over c' L) from
          steps_succ_of_step trans 0 (wstep_over hc' L)) h1

/-! ## Pairs written as lists -/

/-- `m` pairs `10` (as cells, left to right; on the left of the head, `01` read from the head outwards). -/
def pw : Nat → List Bool
  | 0 => []
  | m + 1 => true :: false :: pw m

theorem app_pw (m : Nat) (T : Tape) : app (pw m) T = rep m [true, false] T := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pw, app_cons, ih, rep_succ, app_cons, app_nil]

theorem app_pw_append (m : Nat) (r : List Bool) (T : Tape) : app (pw m ++ r) T = rep m [true, false] (app r T) := by
  rw [← app_app, app_pw]

/-! ## The visit laws with a window of `j` pairs -/

theorem block_split (j m : Nat) :
    rep (j + m + 1) [true, false] (cons true blank) =
      app (pw j ++ [true]) (cons false (rep m [true, false] (cons true blank))) := by
  rw [app_pw_append, show j + m + 1 = j + (m + 1) by omega, rep_add]
  rfl

theorem visit_next_j {j m k : Nat} {R R' : Tape}
    (h : ∀ L : Tape, steps k ⟨app (pw j ++ [true]) L, R, .A⟩ = some ⟨L, cons true R', .D⟩) :
    steps (4 * (j + m + 1) + 1 + k + (2 * m + 4)) (visit (j + m + 1) R) = some (visit (m + 2) R') := by
  have h1 := out (j + m + 1) R
  rw [block_split] at h1
  have h2 := h (cons false (rep m [true, false] (cons true blank)))
  have h3 := home m R'
  have e2 : cons false (cons true (cons true (cons true (cons true (rep m [true, true] R'))))) =
      cons false (rep (m + 2) [true, true] R') := rfl
  rw [e2] at h3
  exact steps_seq trans (steps_seq trans h1 h2) h3

theorem visit_event_j {j m k : Nat} {R R' : Tape}
    (h : ∀ L : Tape, steps k ⟨app (pw j ++ [true]) L, R, .A⟩ = some ⟨L, cons true R', .C⟩) :
    steps (4 * (j + m + 1) + 1 + k + (2 * m + 5)) (visit (j + m + 1) R) =
      some (visit 1 (cons false (cons true (cons false (rep m [true, false] R'))))) := by
  have h1 := out (j + m + 1) R
  rw [block_split] at h1
  have h2 := h (cons false (rep m [true, false] (cons true blank)))
  have h3 := event m R'
  exact steps_seq trans (steps_seq trans h1 h2) h3

/-- The window takes the whole block: back in state D on its first cell, two steps to the next visit. -/
theorem visit_top {n k : Nat} {R R' : Tape}
    (h : steps k ⟨app (pw n ++ [true]) blank, R, .A⟩ = some ⟨blank, cons true R', .D⟩) :
    steps (4 * n + 1 + k + 2) (visit n R) = some (visit 1 R') := by
  have h1 := out n R
  have e : rep n [true, false] (cons true blank) = app (pw n ++ [true]) blank := by
    rw [app_pw_append]; rfl
  rw [e] at h1
  have h3 : steps 2 ⟨blank, cons true R', .D⟩ = some (visit 1 R') := rfl
  exact steps_seq trans (steps_seq trans h1 h) h3

/-! ## The simulator -/

/-- The fuel of one region run (unverified; it can only make a run fail). -/
def regFuel : Nat := 1000000

/-- One visit from `m + 1` pairs and region `r`, with a window of `j` pairs: the next `(m', r')` and the steps. -/
def attempt (m : Nat) (r : List Bool) (j : Nat) : Option (Nat × List Bool × Nat) :=
  match reg regFuel ⟨pw j ++ [true], r, .A⟩ 0 with
  | some (⟨[], true :: r', .D⟩, k) =>
    if j ≤ m then some (m - j + 1, r', 4 * (m + 1) + 1 + k + (2 * (m - j) + 4))
    else if j = m + 1 then some (0, r', 4 * (m + 1) + 1 + k + 2) else none
  | some (⟨[], true :: r', .C⟩, k) =>
    if j ≤ m then some (0, false :: true :: false :: (pw (m - j) ++ r'), 4 * (m + 1) + 1 + k + (2 * (m - j) + 5))
    else none
  | _ => none

/-- The run from blank tape is at the visit with `m + 1` pairs and region `r` at step `t`. -/
def At (m : Nat) (r : List Bool) (t : Nat) : Prop := steps t init = some (visit (m + 1) (app r blank))

theorem attempt_sound {m j : Nat} {r r' : List Bool} {m' d t : Nat} (h : attempt m r j = some (m', r', d))
    (ht : At m r t) : At m' r' (t + d) := by
  unfold attempt at h
  split at h
  · rename_i r₁ k hreg
    have hw : ∀ L : Tape, steps k ⟨app (pw j ++ [true]) L, app r blank, .A⟩ = some ⟨L, cons true (app r₁ blank), .D⟩ :=
      fun L => by
        obtain ⟨k', hk, h1, -⟩ := reg_sound regFuel _ _ 0 k hreg L
        rw [hk, Nat.zero_add]; exact h1
    split at h
    · rename_i hj
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨m₂, rfl⟩ : ∃ m₂, m = j + m₂ := ⟨m - j, by omega⟩
      have hv := visit_next_j (m := m₂) hw
      simp only [At] at ht ⊢
      rw [show j + m₂ - j + 1 + 1 = m₂ + 2 by omega]
      rw [show 4 * (j + m₂ + 1) + 1 + k + (2 * (j + m₂ - j) + 4) = 4 * (j + m₂ + 1) + 1 + k + (2 * m₂ + 4) by omega]
      exact steps_seq trans ht hv
    · split at h
      · rename_i _ hj
        subst hj
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact steps_seq trans ht (visit_top (hw blank))
      · cases h
  · rename_i r₁ k hreg
    have hw : ∀ L : Tape, steps k ⟨app (pw j ++ [true]) L, app r blank, .A⟩ = some ⟨L, cons true (app r₁ blank), .C⟩ :=
      fun L => by
        obtain ⟨k', hk, h1, -⟩ := reg_sound regFuel _ _ 0 k hreg L
        rw [hk, Nat.zero_add]; exact h1
    split at h
    · rename_i hj
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨m₂, rfl⟩ : ∃ m₂, m = j + m₂ := ⟨m - j, by omega⟩
      have hv := visit_event_j (m := m₂) hw
      simp only [At] at ht ⊢
      rw [show j + m₂ - j = m₂ by omega]
      have e : app (false :: true :: false :: (pw m₂ ++ r₁)) blank =
          cons false (cons true (cons false (rep m₂ [true, false] (app r₁ blank)))) := by
        simp only [app_cons, app_pw_append]
      rw [e]
      exact steps_seq trans ht hv
    · cases h
  · cases h

/-- The first window size in the list that works. -/
def firstJ (m : Nat) (r : List Bool) : List Nat → Option (Nat × List Bool × Nat)
  | [] => none
  | j :: js =>
    match attempt m r j with
    | some x => some x
    | none => firstJ m r js

theorem firstJ_sound {m : Nat} {r r' : List Bool} {m' d t : Nat} (ht : At m r t) :
    ∀ js : List Nat, firstJ m r js = some (m', r', d) → At m' r' (t + d)
  | [], h => by simp [firstJ] at h
  | j :: js, h => by
    simp only [firstJ] at h
    split at h
    · rename_i x hx
      cases h
      exact attempt_sound hx ht
    · exact firstJ_sound ht js h

/-- One visit: the first window size of 0, 1, 2, 3 that works. -/
def vstep (m : Nat) (r : List Bool) : Option (Nat × List Bool × Nat) := firstJ m r [0, 1, 2, 3]

theorem vstep_sound {m : Nat} {r r' : List Bool} {m' d t : Nat} (h : vstep m r = some (m', r', d))
    (ht : At m r t) : At m' r' (t + d) :=
  firstJ_sound ht _ h

/-- `v` visits from the visit with `m + 1` pairs and region `r` at step `t`: the visit reached and its step
(tail recursive). -/
def vrun : Nat → Nat → List Bool → Nat → Option (Nat × List Bool × Nat)
  | 0, m, r, t => some (m, r, t)
  | v + 1, m, r, t =>
    match vstep m r with
    | none => none
    | some (m', r', d) => vrun v m' r' (t + d)

theorem vrun_sound : ∀ (v : Nat) {m : Nat} {r r' : List Bool} {m' t t' : Nat}, vrun v m r t = some (m', r', t') →
    At m r t → At m' r' t'
  | 0, _, _, _, _, _, _, h, ht => by
    simp only [vrun, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ht
  | v + 1, m, r, r', m', t, t', h, ht => by
    simp only [vrun] at h
    split at h
    · cases h
    · rename_i m₁ r₁ d₁ h1
      exact vrun_sound v h (vstep_sound h1 ht)

/-- A run that reaches step `t` has not halted before. -/
theorem no_halt_before {m : Nat} {r : List Bool} {t : Nat} (h : At m r t) : steps t init ≠ none := by
  rw [h]; simp

end H136824
