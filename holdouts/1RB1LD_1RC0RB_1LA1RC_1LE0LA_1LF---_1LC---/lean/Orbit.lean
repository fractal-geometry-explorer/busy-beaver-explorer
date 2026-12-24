import WalkComplete

/-!
# Halting from blank tape, reduced to the orbit of the closed map

`rebuild_complete` (`WalkComplete.lean`) proves one rebuild at a time: from a V = 0 moment (N, m) whose walk stops
below the top of N, the machine reaches the next V = 0 moment of the closed map.  This file strings those rebuilds
into one statement about the run from blank tape (the same construction as `Orbit.lean` of
`1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`).

* `nextS` is the closed map on macro states (N, m), defined where `rebuild_complete` applies (the walk stops with a
  pair to spare below the top of N), `none` otherwise.
* `nextS_plus`: from every state with 1 ≤ m and |N| ≤ m + 1 where `nextS` gives a next state, the machine reaches its
  V = 0 moment in one step or more, and the bounds hold again; so an orbit that never stops means no halt
  (`not_halts_of_orbit`).
* `blank_to_s0`: the run from blank tape reaches the V = 0 moment s0 (m = 28, N = 268311340): 697 steps evaluated by
  the kernel, a phase of 26,070 ticks, the first rebuild (from header `0110111`, 737 steps evaluated by the kernel)
  and a phase of 268,310,526 ticks.
* `halts_only_if_orbit_stops`: **the machine halts from blank tape only if the orbit of `nextS` from s0 stops.**
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace H163594
open TM

local notation "rf" => List.replicate

/-- A macro state: the up-counter's digits (lowest first, with leading zeros) and the number m of digits of V. -/
abbrev MState := List Bool × Nat

def mc (s : MState) : Config := mcfg s.1 s.2

def nextS (s : MState) : Option MState :=
  match rbW s.1 with
  | some (i, δ) =>
    if 2 * i + 2 ≤ s.1.length then
      some (bitsOf (s.2 + 5 * i + 4) (val (s.1.drop (2 * i + 1)) + 2 ^ (s.2 + 5 * i + 3) - δ), s.2 + 5 * i + 3)
    else none
  | none => none

def Good (s : MState) : Prop := 1 ≤ s.2 ∧ s.1.length ≤ s.2 + 1

def orb (s₀ : MState) : Nat → Option MState
  | 0 => some s₀
  | k + 1 => (orb s₀ k).bind nextS

theorem bitsOf_val : ∀ u : List Bool, bitsOf u.length (val u) = u
  | [] => rfl
  | b :: u => by
    simp only [List.length_cons, bitsOf, val]
    have h1 : ((if b then 1 else 0) + 2 * val u) / 2 = val u := by cases b <;> simp <;> omega
    rw [h1, bitsOf_val u]
    cases b <;> simp <;> omega

theorem app_get (w : List Bool) (s : Tape) (i : Nat) : app w s (w.length + i) = s i := by
  induction w with
  | nil => simp
  | cons a w ih => rw [List.length_cons, show w.length + 1 + i = (w.length + i) + 1 by omega]; exact ih

theorem encV_zeros_get (n : Nat) (s : Tape) (i : Nat) : encV (rf n false) s (2 * n + i) = s i := by
  induction n with
  | zero => simp [encV]
  | succ n ih =>
    rw [List.replicate_succ, show 2 * (n + 1) + i = (2 * n + i) + 1 + 1 by omega]
    simp only [encV, dV, app]
    exact ih

theorem encV_zeros_in (n : Nat) (s : Tape) : ∀ k, k < n → encV (rf n false) s (2 * k + 1) = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [List.replicate_succ]
    simp only [encV, dV, app]
    cases k with
    | zero => rfl
    | succ k => rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]; exact ih k (by omega)

theorem mcfg_ne {X X' : List Bool} {n n' : Nat} (hlt : n < n') : mcfg X n ≠ mcfg X' n' := by
  intro e
  have e2 := congrArg (fun c : Config => c.r (7 + (2 * n + 1))) e
  simp only [mcfg, tcfg] at e2
  rw [show (7 : Nat) = hdr0.length from rfl, app_get, encV_zeros_get, app_get, encV_zeros_in n' _ n hlt] at e2
  exact absurd e2 (by decide)

theorem reach_plus {c c' : Config} (h : Reach c c') (hne : c ≠ c') : ∃ t, 1 ≤ t ∧ steps t c = some c' := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => simp [steps, TM.steps] at ht; exact absurd ht hne
  | succ t => exact ⟨t + 1, by omega, ht⟩

theorem nextS_plus (s s' : MState) (hg : Good s) (hs : nextS s = some s') :
    Good s' ∧ ∃ t, 1 ≤ t ∧ steps t (mc s) = some (mc s') := by
  obtain ⟨N, m⟩ := s
  obtain ⟨hm, hL⟩ := hg
  change 1 ≤ m at hm
  change N.length ≤ m + 1 at hL
  simp only [nextS] at hs
  split at hs
  · rename_i i δ hw
    split at hs
    · rename_i hi
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨u, hR, hul, huv⟩ := rebuild_complete N m hm i δ hw hL hi
      have hu : u = bitsOf (m + 5 * i + 4) (val (N.drop (2 * i + 1)) + 2 ^ (m + 5 * i + 3) - δ) := by
        rw [← bitsOf_val u, hul]; congr 1; omega
      subst hu
      refine ⟨⟨show 1 ≤ m + 5 * i + 3 by omega, show (bitsOf _ _).length ≤ _ by simp [length_bitsOf]⟩, ?_⟩
      exact reach_plus hR (mcfg_ne (show m < m + 5 * i + 3 by omega))
    · cases hs
  · cases hs

theorem orb_reach (s₀ : MState) (hg : Good s₀) :
    ∀ k s, orb s₀ k = some s → Good s ∧ ∃ t, k ≤ t ∧ steps t (mc s₀) = some (mc s) := by
  intro k
  induction k with
  | zero =>
    intro s h
    simp only [orb, Option.some.injEq] at h
    subst h
    exact ⟨hg, 0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro s h
    simp only [orb] at h
    cases e : orb s₀ k with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e] at h
      obtain ⟨hg1, t, hkt, ht⟩ := ih s₁ e
      obtain ⟨hg2, u, hu, hu'⟩ := nextS_plus s₁ s hg1 h
      exact ⟨hg2, t + u, by omega, steps_seq trans ht hu'⟩

/-- **No halt while the orbit goes on.** -/
theorem not_halts_of_orbit (c : Config) (s₀ : MState) (hc : Reach c (mc s₀)) (hg : Good s₀)
    (hall : ∀ k, orb s₀ k ≠ none) : ¬ Halts trans c := by
  obtain ⟨t₀, ht₀⟩ := hc
  apply not_halts_of_forall trans
  apply forall_of_unbounded trans (fun t => ∃ c', steps t c = some c')
  · intro k
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hall k)
    obtain ⟨-, t, hkt, ht⟩ := orb_reach s₀ hg k s hs
    exact ⟨t₀ + t, by omega, _, steps_seq trans ht₀ ht⟩
  · intro t ht
    exact ht

/-! ## From blank tape to s0 -/

theorem encU_eq_app : ∀ (X : List Bool) (L : Tape), encU X L = app (X.flatMap dU) L
  | [], _ => rfl
  | b :: X, L => by simp only [encU, List.flatMap_cons, encU_eq_app X L, app_app]

theorem encV_eq_app : ∀ (v : List Bool) (R : Tape), encV v R = app (v.flatMap dV) R
  | [], _ => rfl
  | b :: v, R => by simp only [encV, List.flatMap_cons, encV_eq_app v R, app_app]

theorem app_zeros_blank : ∀ k : Nat, app (rf k false) blank = blank
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, app_cons, app_zeros_blank k, cons_false_blank]

theorem app_pad (y : List Bool) (k : Nat) : app (y ++ rf k false) blank = app y blank := by
  rw [← app_app, app_zeros_blank]

/-- A list configuration that is a tick configuration. -/
theorem tcfg_of_lists (H u v l r : List Bool) (a : Nat) (hl : false :: false :: u.flatMap dU = l ++ rf a false)
    (hr : H ++ (v.flatMap dV ++ [true]) = r) :
    (⟨l, r, .E⟩ : FCfg St).toCfg = tcfg H u v blank (cons true blank) := by
  have e1 : app l blank = cons false (cons false (encU u blank)) := by
    rw [encU_eq_app, ← app_pad l a, ← hl]; rfl
  have e2 : app r blank = app H (encV v (cons true blank)) := by
    rw [encV_eq_app, ← hr, ← app_app, ← app_app]; rfl
  show (⟨app l blank, app r blank, .E⟩ : Config) = ⟨cons false (cons false (encU u blank)), app H (encV v (cons true blank)), .E⟩
  rw [e1, e2]

theorem fcfg_reach {c : FCfg St} {n : Nat} {c' : FCfg St} (h : fsteps n c = some c') :
    steps n c.toCfg = some c'.toCfg := by
  show TM.steps trans n c.toCfg = _
  rw [FCfg.steps_eq, show TM.fsteps trans n c = _ from h]; rfl

def la : List Bool := [false, false, true]
def ra : List Bool := hdr1 ++ ((bitsOf 15 26070).flatMap dV ++ [true])

/-- 697 steps from blank tape, evaluated by the kernel: a tick configuration, up-counter 1, V = 26070. -/
theorem fsteps_a : fsteps 697 (FCfg.blank .A) = some ⟨la, ra, .E⟩ := by decide +kernel

def lb : List Bool := false :: false :: (bitsOf 15 26071).flatMap dU
def rb : List Bool := hdr1 ++ ((rf 15 false).flatMap dV ++ [true])
def lc : List Bool := false :: false :: (bitsOf 10 814).flatMap dU
def rc : List Bool := hdr0 ++ ((bitsOf 28 268310526).flatMap dV ++ [true])

/-- The first rebuild, from the V = 0 moment with header `0110111`, N = 26071, 15 digits: 737 steps by the kernel to
the tick configuration with header `0110101`, up-counter 814 and V = 268310526 (28 digits). -/
theorem fsteps_b : fsteps 737 ⟨lb, rb, .E⟩ = some ⟨lc, rc, .E⟩ := by decide +kernel

def s0 : MState := (bitsOf 29 268311340, 28)

theorem blank_to_s0 : Reach init (mc s0) := by
  -- 697 steps to the first tick configuration
  have h1 : steps 697 init = some (tcfg hdr1 (bitsOf 15 1) (bitsOf 15 26070) blank (cons true blank)) := by
    rw [show init = (FCfg.blank St.A).toCfg from rfl, fcfg_reach fsteps_a, tcfg_of_lists hdr1 (bitsOf 15 1) (bitsOf 15 26070) la ra 74 (by decide) rfl]
  -- the phase of ticks
  have hu1 : val (bitsOf 15 1) + val (bitsOf 15 26070) < 2 ^ (bitsOf 15 1).length := by
    rw [val_bitsOf 15 1 (by decide), val_bitsOf 15 26070 (by decide), length_bitsOf]; decide
  obtain ⟨u1, t1, ht1, hl1, hv1⟩ := phase_to_zero hdr1 (Or.inr rfl) _ _ blank (cons true blank) hu1
  have e1 : u1 = bitsOf 15 26071 := by
    rw [← bitsOf_val u1, hl1, hv1, val_bitsOf 15 1 (by decide), val_bitsOf 15 26070 (by decide), length_bitsOf]
  subst e1
  rw [length_bitsOf] at ht1
  -- the first rebuild
  have h2 : steps 737 (tcfg hdr1 (bitsOf 15 26071) (rf 15 false) blank (cons true blank)) =
      some (tcfg hdr0 (bitsOf 29 814) (bitsOf 28 268310526) blank (cons true blank)) := by
    rw [← tcfg_of_lists hdr1 (bitsOf 15 26071) (rf 15 false) lb rb 0 (by simp [lb]) rfl, fcfg_reach fsteps_b,
      tcfg_of_lists hdr0 (bitsOf 29 814) (bitsOf 28 268310526) lc rc 95 (by decide) rfl]
  -- the second phase of ticks
  have hu2 : val (bitsOf 29 814) + val (bitsOf 28 268310526) < 2 ^ (bitsOf 29 814).length := by
    rw [val_bitsOf 29 814 (by decide), val_bitsOf 28 268310526 (by decide), length_bitsOf]; decide
  obtain ⟨u2, t2, ht2, hl2, hv2⟩ := phase_to_zero hdr0 (Or.inl rfl) _ _ blank (cons true blank) hu2
  have e2 : u2 = bitsOf 29 268311340 := by
    rw [← bitsOf_val u2, hl2, hv2, val_bitsOf 29 814 (by decide), val_bitsOf 28 268310526 (by decide), length_bitsOf]
  subst e2
  rw [length_bitsOf] at ht2
  exact ⟨697 + t1 + 737 + t2, steps_seq trans (steps_seq trans (steps_seq trans h1 ht1) h2) ht2⟩

theorem good_s0 : Good s0 := ⟨by decide, by simp [s0, length_bitsOf]⟩

/-- **Halting from blank tape, reduced to the closed map.**  If the machine halts from blank tape, the orbit of
`nextS` from s0 stops: some walk of the orbit does not stop with a pair to spare below the top of the counter. -/
theorem halts_only_if_orbit_stops (hH : HaltsFromBlank) : ∃ k, orb s0 k = none :=
  Classical.byContradiction fun hn =>
    not_halts_of_orbit init s0 blank_to_s0 good_s0 (fun k e => hn ⟨k, e⟩) hH

end H163594
