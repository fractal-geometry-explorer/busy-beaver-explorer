import OneStop

/-!
# Counting machine steps along the trip game

`cost t` is a lower bound for the machine steps of one trip rule from `t`: 5 for every gap 2 that a return trip leaves behind,
and 1 for every rule.  `go n t s` plays `n` trip rules from `t`, adds up the costs, and stops with `none`
when the game stops or meets the one event of `OneStop.lean`.  `go_ok`: when it does not stop, the machine runs at least
the counted number of steps, and the event did not come before any of the `n` rules.  `LongRun.lean` evaluates it.
-/

namespace H156554

open TM

/-- `c` reaches `d` in `k` steps or more. -/
def RunsN (k : Nat) (c d : Config) : Prop := ∃ n, k ≤ n ∧ steps n c = some d

theorem Runs.toN {c d : Config} : Runs c d → RunsN 1 c d := fun ⟨n, h⟩ => ⟨n + 1, by omega, h⟩

theorem RunsN.then {j k : Nat} {a b c : Config} : RunsN j a b → RunsN k b c → RunsN (j + k) a c :=
  fun ⟨n, hn, h⟩ ⟨m, hm, h'⟩ => ⟨n + m, by omega, TM.steps_seq H156554.trans h h'⟩

/-- The way back over `3k` cells of a block takes `5k` steps. -/
theorem triplesN (L : List Nat) (r : Nat) (X Y : Tape) (k : Nat) (G : List Nat) :
    RunsN (5 * k) (bc L (3 * k + r) 1 G X Y) (bc L r 1 (twos k G) X Y) := by
  induction k generalizing G with
  | zero => exact ⟨0, by omega, by simp [twos]⟩
  | succ k ih =>
    have h1 : RunsN 5 (bc L (3 * (k + 1) + r) 1 G X Y) (bc L (3 * k + r) 1 (2 :: G) X Y) :=
      ⟨5, by omega, by rw [show 3 * (k + 1) + r = 3 * k + r + 3 by omega]; exact b_triple L _ 1 G X Y⟩
    have h2 := h1.then (ih (2 :: G))
    rw [twos_snoc] at h2
    rw [show 5 * (k + 1) = 5 + 5 * k by omega]
    exact h2

/-- A lower bound for the machine steps of one trip rule. -/
@[inline] def cost : Trip → Nat
  | .R _ b _ => 5 * (b / 3) + 1
  | _ => 1

/-- The rule after a return trip over `3 (b / 3)` cells is the rule for the block `b % 3` that is left. -/
theorem next_rest (L : List Nat) (b : Nat) (G : List Nat) :
    next (.R L b G) = next (.R L (b % 3) (twos (b / 3) G)) := by
  have h3 : b % 3 < 3 := Nat.mod_lt _ (by omega)
  simp only [next, Nat.mod_mod, Nat.div_eq_of_lt h3, twos]

theorem next_cost {t t' : Trip} (h : next t = some t') : RunsN (cost t) t.cfg t'.cfg := by
  cases t with
  | F L G => exact (next_sound h).toN
  | C L o G => exact (next_sound h).toN
  | R L b G =>
    have hb := triplesN L (b % 3) blank blank (b / 3) G
    rw [Nat.div_add_mod] at hb
    rw [next_rest] at h
    exact hb.then (next_sound h).toN

/-- Is the one event here? -/
@[inline] def meets : Trip → Bool
  | .C _ 0 (1 :: 2 :: 1 :: _) => true
  | _ => false

theorem meets_iff {t : Trip} : t.Meets → meets t = true := by
  intro h
  unfold Trip.Meets at h
  split at h
  · rfl
  · cases h

/-- Play `n` trip rules and add up the costs. -/
def go : Nat → Trip → Nat → Option Nat
  | 0, _, s => some s
  | n + 1, t, s =>
    if meets t then none else
    match next t with
    | none => none
    | some u => go n u (s + cost t)

theorem go_ok (n : Nat) : ∀ {t : Trip} {s e : Nat}, go n t s = some e →
    (∃ k, ∃ t' : Trip, e ≤ s + k ∧ steps k t.cfg = some t'.cfg) ∧ ∀ m, m < n → ∃ t', nexts m t = some t' ∧ ¬ t'.Meets := by
  induction n with
  | zero => intro t s e h; cases h; exact ⟨⟨0, t, by omega, rfl⟩, fun m hm => by omega⟩
  | succ n ih =>
    intro t s e h
    unfold go at h
    split at h
    · cases h
    · rename_i hm
      split at h
      · cases h
      · rename_i u hu
        obtain ⟨⟨k, t', hk, hr⟩, hall⟩ := ih h
        obtain ⟨j, hj, hr'⟩ := next_cost hu
        refine ⟨⟨j + k, t', by omega, TM.steps_seq trans hr' hr⟩, fun m hm' => ?_⟩
        cases m with
        | zero => exact ⟨t, rfl, fun hM => hm (meets_iff hM)⟩
        | succ m =>
          obtain ⟨v, hv, hn⟩ := hall m (by omega)
          exact ⟨v, by simp [nexts, hu, hv], hn⟩

/-- `n` trip rules from `t` count at least `N` steps, with no stop and no event. -/
def okGo (n N : Nat) (t : Trip) : Bool :=
  match go n t 0 with
  | some e => decide (N ≤ e)
  | none => false

/-- **From a start**: if `n` trip rules count at least `N` steps, the machine makes `N` steps without halting. -/
theorem no_halt_of_go {c : Config} {t : Trip} (hc : Reaches c t.cfg) {n N : Nat}
    (h : okGo n N t = true) :
    (∃ d, steps N c = some d) ∧ ∀ m, m < n → ∃ t', nexts m t = some t' ∧ ¬ t'.Meets := by
  unfold okGo at h
  split at h
  · rename_i e he
    obtain ⟨⟨k, t', hk, hr⟩, hall⟩ := go_ok n he
    obtain ⟨a, ha⟩ := hc
    refine ⟨?_, hall⟩
    obtain ⟨x, hx⟩ : ∃ x, a + k = N + x := ⟨a + k - N, by have := of_decide_eq_true h; omega⟩
    have := TM.steps_seq trans ha hr
    rw [hx] at this
    exact steps_prefix N x this
  · cases h

end H156554
