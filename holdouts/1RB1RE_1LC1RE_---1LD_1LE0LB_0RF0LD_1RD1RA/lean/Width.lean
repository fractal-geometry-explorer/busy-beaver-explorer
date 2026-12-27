import Map
import TM.PowSieve

/-!
# 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: a wide tape takes long to write

A 1 in cell `i` of either side of the tape takes at least `i` steps from blank tape (`TM.time_ge`).  At a round start
`A bl` (`E> 0 1 a^x0 110 a^x1 ... 110 a^xk`) whose last block is not empty, the last cell written is a 1, in cell
`lenR bl + 1` right of the head (`A_last`).  `itr` follows the phase map `next` of `Map.lean` (tail-recursive);
`reach` says each state it reaches is the configuration of some step of the run from blank tape.  So if `itr k`
from `A [7]` (step 120) reaches a round start `A bl`, the machine runs `lenR bl + 1` steps without halting
(`runs_of_reachW`).  The blocks grow by about 3/2 each round, so the bound grows exponentially in `k`.
-/

set_option autoImplicit false

namespace H4905

open TM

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

/-- The length of `rrest bl`. -/
def lenR : List Nat → Nat
  | [] => 0
  | [y] => 2 * y
  | y :: z :: t => 2 * y + 3 + lenR (z :: t)

/-- The last block is not empty. -/
def lastPos : List Nat → Bool
  | [] => false
  | [y] => decide (1 ≤ y)
  | _ :: z :: t => lastPos (z :: t)

theorem rrest_last : ∀ (bl : List Nat), lastPos bl = true → ∃ j, lenR bl = j + 1 ∧ app (rrest bl) blank j = true
  | [], h => by simp [lastPos] at h
  | [y], h => by
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by simp [lastPos] at h; omega⟩
    refine ⟨2 * y + 1, by simp only [lenR]; omega, ?_⟩
    simp only [rrest, app_wrep, app_nil]
    have e : rep (y + 1) [false, true] blank = rep y [false, true] (app [false, true] blank) := by
      rw [show y + 1 = y + 1 from rfl, rep_add y 1]; rfl
    rw [e, show 2 * y + 1 = y * [false, true].length + 1 by simp; omega, rep_get]
    rfl
  | y :: z :: t, h => by
    obtain ⟨j, hj, hv⟩ := rrest_last (z :: t) (by simpa [lastPos] using h)
    refine ⟨2 * y + 3 + j, by simp only [lenR]; omega, ?_⟩
    simp only [rrest, app_wrep, app_append']
    rw [show 2 * y + 3 + j = y * [false, true].length + ([true, true, false].length + j) by simp; omega, rep_get,
      app_get]
    exact hv

/-- At a round start with a nonempty last block, cell `lenR bl + 1` right of the head holds a 1. -/
theorem A_last (bl : List Nat) (h : lastPos bl = true) : (toF (.A bl)).toCfg.r (lenR bl + 1) = true := by
  obtain ⟨j, hj, hv⟩ := rrest_last bl h
  simp only [FCfg.toCfg, toF, app_append']
  rw [hj, show j + 1 + 1 = [false, true].length + j by simp; omega, app_get]
  exact hv

/-- `k` steps of `next`, tail-recursive. -/
def itr : Nat → State → Option State
  | 0, s => some s
  | k + 1, s => match next s with
    | none => none
    | some s' => itr k s'

theorem reach : ∀ (k : Nat) (s s' : State), itr k s = some s' → ∀ c, Rel s c → ∃ t c', steps t c = some c' ∧ Rel s' c'
  | 0, s, s', h, c, hc => by
    simp only [itr, Option.some.injEq] at h; subst h; exact ⟨0, c, rfl, hc⟩
  | k + 1, s, s', h, c, hc => by
    simp only [itr] at h
    have hl := step_rel s c hc
    cases hn : next s with
    | none => rw [hn] at h; cases h
    | some s₁ =>
      rw [hn] at h
      rw [hn] at hl
      obtain ⟨c₁, ⟨u, hu⟩, hr⟩ := hl
      obtain ⟨t, c', ht, hr'⟩ := reach k s₁ s' h c₁ hr
      exact ⟨u + 1 + t, c', steps_seq trans hu ht, hr'⟩

/-- A round start whose last 1 is at least `B` cells out, at most `f` steps of `next` from `s`. -/
def findA : Nat → State → Nat → Bool
  | f, .A bl, B => if lastPos bl && decide (B ≤ lenR bl + 1) then true else
      match f with
      | 0 => false
      | f + 1 => match next (.A bl) with
        | none => false
        | some s' => findA f s' B
  | 0, _, _ => false
  | f + 1, s, B => match next s with
    | none => false
    | some s' => findA f s' B

theorem findA_sound : ∀ (f : Nat) (s : State) (B : Nat), findA f s B = true →
    ∃ j bl, itr j s = some (.A bl) ∧ lastPos bl = true ∧ B ≤ lenR bl + 1 := by
  intro f
  induction f with
  | zero =>
    intro s B h
    cases s with
    | A bl =>
      simp only [findA] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨0, bl, rfl, hc.1, hc.2⟩
      · cases h
    | _ => simp [findA] at h
  | succ f ih =>
    intro s B h
    have step : ∀ s, (match next s with | none => false | some s' => findA f s' B) = true →
        ∃ j bl, itr j s = some (.A bl) ∧ lastPos bl = true ∧ B ≤ lenR bl + 1 := by
      intro s h
      cases hn : next s with
      | none => rw [hn] at h; cases h
      | some s' =>
        rw [hn] at h
        obtain ⟨j, bl, hj, h1, h2⟩ := ih s' B h
        exact ⟨j + 1, bl, by simp only [itr, hn]; exact hj, h1, h2⟩
    cases s with
    | A bl =>
      simp only [findA] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨0, bl, rfl, hc.1, hc.2⟩
      · exact step _ h
    | _ => exact step _ h

/-- `itr k` from `A [7]`, then at most 100 more steps of `next`, reaches a round start whose last 1 is at least `B`
cells out. -/
def reachW (k B : Nat) : Bool :=
  match itr k (.A [7]) with
  | some s => findA 100 s B
  | none => false

theorem runs_of_reachW {k B : Nat} (h : reachW k B = true) : ∀ s, s ≤ B → ∃ c, steps s init = some c := by
  unfold reachW at h
  split at h
  · next s hi =>
    obtain ⟨j, bl, hj, hl, hB⟩ := findA_sound 100 s B h
    obtain ⟨t, c₁, ht, hr⟩ := reach k _ _ hi _ rfl
    obtain ⟨u, c', hu, hr'⟩ := reach j _ _ hj _ hr
    have h2 := steps_seq trans (steps_seq trans blank_A7 ht) hu
    have hc := A_last bl hl
    rw [← hr'] at hc
    have := TM.PowSieve.time_ge h2 (Or.inr hc)
    apply TM.PowSieve.runs_to
    intro _
    exact ⟨120 + t + u, c', by omega, h2⟩
  · cases h

/-- Check: 10^5 steps of the map reach a round start more than 10^1300 cells wide. -/
theorem no_halt_native : ∀ s, s ≤ 10 ^ 1300 → ∃ c, steps s init = some c :=
  runs_of_reachW (k := 100000) (by native_decide)

end H4905
