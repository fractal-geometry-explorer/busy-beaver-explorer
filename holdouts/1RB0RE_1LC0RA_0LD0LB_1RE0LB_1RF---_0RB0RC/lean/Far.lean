import Halt

/-!
# Long runs of the walk

`iter` runs the walk with exact integers.  A round that ends in tail `Q h k` takes at least `k * k` steps
(`orbit_lo`), so a walk that is still on the map after `n` rounds, with `k` large, gives a large number of steps without
a halt.  For the three holdouts with this table (`count_sound`, `count_sound1`, `count_sound2`).
-/

namespace H98520

open TM

/-- `n` rounds. -/
def iter : Nat → S → Option S
  | 0, s => some s
  | n + 1, s =>
    match next s with
    | none => none
    | some t => iter n t

theorem iter_orbit : ∀ (n m : Nat) (s u s' : S), orbit s m = some u → iter n u = some s' → orbit s (m + n) = some s'
  | 0, _, _, _, _, h, h' => by cases h'; exact h
  | n + 1, m, s, u, s', h, h' => by
    unfold iter at h'
    cases e : next u with
    | none => rw [e] at h'; cases h'
    | some t =>
      rw [e] at h'
      rw [show m + (n + 1) = m + 1 + n by omega]
      exact iter_orbit n (m + 1) s t s' (by rw [orbit, h]; exact e) h'

/-- The steps that `n + 1` or `n + 2` rounds from `s` are known to take (one of the two ends in a tail `Q`). -/
def count (n : Nat) (s : S) : Nat :=
  match iter (n + 1) s with
  | none => 0
  | some t =>
    match next t with
    | none => t.lo
    | some u => max t.lo u.lo

theorem count_runs {s : S} (g : Good s) (T : Tape) {a n N : Nat} {c : Config} (h : steps a c = some (R (s.tape T)))
    (H : N ≤ count n s) : ∃ d, steps N c = some d := by
  have key : ∀ (m : Nat) (t : S), orbit s (m + 1) = some t → N ≤ t.lo → ∃ d, steps N c = some d := by
    intro m t ho ht
    obtain ⟨T', u, hu, hr⟩ := orbit_lo g T m t ho
    have hs := steps_seq trans h hr
    rw [show a + u = N + (a + u - N) by omega] at hs
    exact steps_le trans hs
  unfold count at H
  cases e : iter (n + 1) s with
  | none => rw [e] at H; obtain rfl : N = 0 := Nat.le_zero.mp H; exact ⟨c, rfl⟩
  | some t =>
    rw [e] at H
    have ho := iter_orbit (n + 1) 0 s s t rfl e
    rw [Nat.zero_add] at ho
    simp only at H
    cases e' : next t with
    | none => rw [e'] at H; exact key n t ho H
    | some u =>
      rw [e'] at H
      rcases Nat.le_total t.lo u.lo with hl | hl
      · exact key (n + 1) u (by rw [orbit, ho]; exact e') (by simp only at H; omega)
      · exact key n t ho (by simp only at H; omega)

/-- 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC. -/
theorem count_sound (n : Nat) {N : Nat} (H : N ≤ count n sA) : ∃ c, steps N init = some c :=
  count_runs goodA _ startA H

/-- A renamed table makes the same steps. -/
theorem steps_rename {δ' : St → Bool → Option (Bool × Dir × St)} (f : St → St)
    (hδ : ∀ q b, δ' (f q) b = (trans q b).map (fun t => (t.1, t.2.1, f t.2.2))) (n : Nat) :
    ∀ c : Config, TM.steps δ' n (renameCfg f c) = (steps n c).map (renameCfg f) := by
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    simp only [TM.steps, step_renameCfg trans δ' f hδ c]
    cases TM.step trans c with
    | none => rfl
    | some d => exact ih d

/-- 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA. -/
theorem count_sound1 (n : Nat) {N : Nat} (H : N ≤ count n sE) : ∃ c, TM.steps sib1 N (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := count_runs goodE _ startE H
  have h := steps_rename (δ' := sib1) ren1 (by intro q b; cases q <;> cases b <;> rfl) N (blankCfg .E)
  rw [hc] at h; exact ⟨_, h⟩

/-- 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB. -/
theorem count_sound2 (n : Nat) {N : Nat} (H : N ≤ count n sD) : ∃ c, TM.steps sib2 N (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := count_runs goodD _ startD H
  have h := steps_rename (δ' := sib2) ren2 (by intro q b; cases q <;> cases b <;> rfl) N (blankCfg .D)
  rw [hc] at h; exact ⟨_, h⟩

end H98520
