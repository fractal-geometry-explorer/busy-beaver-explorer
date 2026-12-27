import Runs

/-!
# 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC: the rules as a number of steps

From blank tape a 1 in cell `i` takes at least `i` steps (`time_ge_l`: in `s` steps the head writes nothing beyond
cell `s`).  Every stage `s.cfg T` of the stack model has the tape `T` at its far left end, `wd s` cells left of the
head (`cfg_l_wd`); from blank tape `T` is `111`.  So if `n` rules from the first stage are defined and end at a stage
of width `W`, the run from blank tape is defined for `W` steps with no halt (`runs_of_rules`).

* `no_halt_native`: 1,000,000 rules, no halt in the first `2^54700` steps (`native_decide`);
* `no_halt_long` in `Long.lean`: 3,000,000 rules, no halt in the first `2^163000` steps (more than 10^49,067;
  `check_long.sh`, compiled code, about a minute and 7 GB of memory).

The sister 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB is this table with the states renamed (`ren_steps`), started at
its own first stage `first2` with the word `pre2` at the left end: `sister_no_halt_native` (`2^54400` steps) and
`sister_no_halt_long` in `Long2.lean` (`2^163000` steps).
-/

namespace H99408

open TM

/-- In `s` steps from a configuration blank beyond cell `e`, nothing is written beyond cell `e + s`. -/
theorem cell_lt {c : Config} : ∀ {s : Nat} {c₀ : Config} {e : Nat}, TM.steps trans s c₀ = some c →
    (∀ i, e < i → c₀.l i = false ∧ c₀.r i = false) → ∀ i, e + s < i → c.l i = false ∧ c.r i = false
  | 0, c₀, e, h, hb, i, hi => by cases h; exact hb i hi
  | s + 1, c₀, e, h, hb, i, hi => by
    cases h₁ : TM.step trans c₀ with
    | none => simp [TM.steps, h₁] at h
    | some c₁ =>
      rw [TM.steps_succ_of_step trans s h₁] at h
      refine cell_lt (e := e + 1) h (fun i hi => ?_) i (by omega)
      obtain ⟨i, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have a := hb (i + 1) (by omega)
      have b := hb (i + 2 + 1) (by omega)
      simp only [TM.step] at h₁
      split at h₁
      · cases h₁
      · cases h₁; exact ⟨a.1, b.2⟩
      · cases h₁; exact ⟨b.1, a.2⟩

/-- A 1 in cell `i` left of the head takes at least `i` steps from blank tape. -/
theorem time_ge_l {q : St} {s i : Nat} {c : Config} (h : steps s (blankCfg q) = some c) (hi : c.l i = true) : i ≤ s := by
  apply Classical.byContradiction; intro hn
  have := (cell_lt h (e := 0) (fun _ _ => ⟨rfl, rfl⟩) i (by omega)).1
  rw [this] at hi; cases hi

theorem app_get : ∀ (w : List Bool) (T : Tape) (i : Nat), app w T (w.length + i) = T i
  | [], T, i => by simp
  | a :: w, T, i => by
    rw [List.length_cons, show w.length + 1 + i = (w.length + i) + 1 by omega, app_cons, cons_succ]
    exact app_get w T i

theorem rep_get (w : List Bool) (T : Tape) : ∀ (n i : Nat), rep n w T (n * w.length + i) = T i
  | 0, i => by simp
  | n + 1, i => by
    rw [rep_succ, show (n + 1) * w.length + i = w.length + (n * w.length + i) by rw [Nat.succ_mul]; omega, app_get]
    exact rep_get w T n i

def mkLen : Mk → Nat
  | .a => 20
  | .b => 18
  | .c => 6

def stkLen : List (Nat × Mk) → Nat
  | [] => 0
  | (n, m) :: lv => mkLen m + 4 * n + stkLen lv

def lftLen (y : Nat) : List Nat → Nat
  | [] => 2 * y
  | b :: l => lftLen b l + 4 + 2 * y

theorem mark_get (m : Mk) (X : Tape) (i : Nat) : mark m X (mkLen m + i) = X i := by
  cases m with
  | a =>
    show app [true, true, true, true, false, true] (rep 7 [true, false] X) (20 + i) = X i
    rw [show 20 + i = [true, true, true, true, false, true].length + (7 * [true, false].length + i) by
      simp only [List.length_cons, List.length_nil]; omega, app_get, rep_get]
  | b =>
    show app [false, true, false, true] (rep 7 [true, false] X) (18 + i) = X i
    rw [show 18 + i = [false, true, false, true].length + (7 * [true, false].length + i) by
      simp only [List.length_cons, List.length_nil]; omega, app_get, rep_get]
  | c => exact app_get _ X i

theorem stk_get (T : Tape) : ∀ (lv : List (Nat × Mk)) (i : Nat), stk T lv (stkLen lv + i) = T i
  | [], i => by simp [stk, stkLen]
  | (n, m) :: lv, i => by
    show mark m (big n (stk T lv)) (mkLen m + 4 * n + stkLen lv + i) = T i
    rw [show mkLen m + 4 * n + stkLen lv + i = mkLen m + (n * [true, true, true, false].length + (stkLen lv + i)) by
      simp only [List.length_cons, List.length_nil]; omega, mark_get, big, rep_get]
    exact stk_get T lv i

theorem lft_get : ∀ (l : List Nat) (T : Tape) (y i : Nat), lft T y l (lftLen y l + i) = T i
  | [], T, y, i => by
    show rep y [true, false] T (2 * y + i) = T i
    rw [show 2 * y + i = y * [true, false].length + i by simp only [List.length_cons, List.length_nil]; omega, rep_get]
  | b :: l, T, y, i => by
    show lft (app [true, true, false, true] (rep y [true, false] T)) b l (lftLen b l + 4 + 2 * y + i) = T i
    rw [show lftLen b l + 4 + 2 * y + i = lftLen b l + ([true, true, false, true].length + (y * [true, false].length + i)) by
      simp only [List.length_cons, List.length_nil]; omega, lft_get, app_get, rep_get]

/-- The number of cells between the tape `T` and the head. -/
def wd : Sk → Nat
  | .up lv x y l => lftLen y l + 4 * x + stkLen lv
  | .dn lv k _ _ => 2 + 4 * k + stkLen lv

theorem cfg_l_wd (s : Sk) (T : Tape) : (s.cfg T).l (wd s) = T 0 := by
  cases s with
  | up lv x y l =>
    show lft (big x (stk T lv)) y l (lftLen y l + 4 * x + stkLen lv) = T 0
    rw [Nat.add_assoc, lft_get, big, show 4 * x + stkLen lv = x * [true, true, true, false].length + (stkLen lv + 0) by
      simp only [List.length_cons, List.length_nil]; omega, rep_get, stk_get]
  | dn lv k e l =>
    show app [true, false] (big k (stk T lv)) (2 + 4 * k + stkLen lv) = T 0
    rw [show 2 + 4 * k + stkLen lv = [true, false].length + (k * [true, true, true, false].length + (stkLen lv + 0)) by
      simp only [List.length_cons, List.length_nil]; omega, app_get, big, rep_get, stk_get]

/-- If `n` rules from the first stage end at a stage of width `W`, the run from blank tape is defined for `W` steps. -/
theorem runs_of_rules {n : Nat} {s : Sk} (h : rules n first1 = some s) : ∀ t, t ≤ wd s → ∃ c, steps t init = some c := by
  obtain ⟨u, h1, -⟩ := rules_ok (app [true, true, true] blank) (s := first1) ⟨by decide, by decide⟩ h
  have h2 := steps_seq trans blank_start h1
  have hw := time_ge_l h2 (by rw [cfg_l_wd]; rfl)
  intro t ht
  obtain ⟨d, e⟩ : ∃ d, 21931 + u = t + d := ⟨21931 + u - t, by omega⟩
  rw [e] at h2
  exact steps_le trans h2

/-- `rules`, written as a loop (for evaluation). -/
def rulesT : Nat → Sk → Option Sk
  | 0, s => some s
  | n + 1, s => match rule s with
    | none => none
    | some s' => rulesT n s'

theorem rulesT_eq : ∀ n s, rulesT n s = rules n s
  | 0, s => rfl
  | n + 1, s => by
    simp only [rulesT, rules]
    cases rule s with
    | none => rfl
    | some s' => exact rulesT_eq n s'

/-- `n` rules from the first stage are defined and end at a stage of width at least `W`. -/
def reachW (n W : Nat) : Bool :=
  match rulesT n first1 with
  | some s => decide (W ≤ wd s)
  | none => false

theorem runs_of_reachW {n W : Nat} (h : reachW n W = true) : ∀ t, t ≤ W → ∃ c, steps t init = some c := by
  unfold reachW at h
  split at h
  · next s hs => rw [rulesT_eq] at hs; intro t ht; exact runs_of_rules hs t (by simp at h; omega)
  · cases h

/-! ## The sister 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB -/

theorem ren_steps : ∀ (n : Nat) (c : Config), TM.steps trans n (ren c) = (TM.steps sis n c).map ren
  | 0, c => rfl
  | n + 1, c => by
    cases hs : TM.step sis c with
    | none => simp [TM.steps, hs, show TM.step trans (ren c) = none by rw [show TM.step trans (ren c) = _ from ren_step c, hs]; rfl]
    | some c1 =>
      rw [steps_succ_of_step trans n (show TM.step trans (ren c) = some (ren c1) by
        rw [show TM.step trans (ren c) = _ from ren_step c, hs]; rfl), steps_succ_of_step sis n hs]
      exact ren_steps n c1

/-- If `n` rules from the sister's first stage end at a stage of width `W`, the sister's run from blank tape is
defined for `W` steps. -/
theorem runs_of_rules2 {n : Nat} {s : Sk} (h : rules n first2 = some s) :
    ∀ t, t ≤ wd s → ∃ c, TM.steps sis t (blankCfg .A) = some c := by
  obtain ⟨u, h1, -⟩ := rules_ok (app pre2 blank) (s := first2) ⟨by decide, by decide⟩ h
  have h2 := steps_seq trans sister_start h1
  have hw := time_ge_l h2 (by rw [cfg_l_wd]; rfl)
  intro t ht
  obtain ⟨d, e⟩ : ∃ d, 14025 + u = t + d := ⟨14025 + u - t, by omega⟩
  rw [e] at h2
  obtain ⟨c, hc⟩ := steps_le trans h2
  have := ren_steps t (blankCfg .A)
  rw [show ren (blankCfg .A) = blankCfg .C from rfl, hc] at this
  cases h3 : TM.steps sis t (blankCfg .A) with
  | none => rw [h3] at this; cases this
  | some c' => exact ⟨c', rfl⟩

def reachW2 (n W : Nat) : Bool :=
  match rulesT n first2 with
  | some s => decide (W ≤ wd s)
  | none => false

theorem runs_of_reachW2 {n W : Nat} (h : reachW2 n W = true) : ∀ t, t ≤ W → ∃ c, TM.steps sis t (blankCfg .A) = some c := by
  unfold reachW2 at h
  split at h
  · next s hs => rw [rulesT_eq] at hs; intro t ht; exact runs_of_rules2 hs t (by simp at h; omega)
  · cases h

/-- **No halt in the first `2^54700` steps** (1,000,000 rules, `native_decide`), more than 10^16,466. -/
theorem no_halt_native : ∀ t, t ≤ 2 ^ 54700 → ∃ c, steps t init = some c :=
  runs_of_reachW (n := 1000000) (by native_decide)

/-- **The sister: no halt in the first `2^54400` steps** (1,000,000 rules, `native_decide`), more than 10^16,375. -/
theorem sister_no_halt_native : ∀ t, t ≤ 2 ^ 54400 → ∃ c, TM.steps sis t (blankCfg .A) = some c :=
  runs_of_reachW2 (n := 1000000) (by native_decide)

end H99408
