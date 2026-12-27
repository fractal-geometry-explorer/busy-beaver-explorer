import ChainCells

/-!
# The chain of counters mod 4

At every second visit the region is `aaa`, then counters `w s0, w s1, ...` (12 cells each, states mod 4), then older cells, the
junk.  A *double visit* asks the first counter once.  A counter that is asked moves on by one state, and unless it was in state 0
it asks the tape behind it once (`ask_counter`).  So of `t` questions a counter in state `s` hands on `pass s t`, and the whole
chain is a formula (`chain_run`); the junk only sees how often it is asked.

`far_chain`: behind `M` counters in state 3 that have been asked once, the junk is not asked again for `t` double visits, with
`3^M * (t + 1) ≥ 4^M`.  Kernel only.
-/

namespace H136824

open TM

/-- One question and its answer. -/
def Ask (X Y : Tape) : Prop := Al X Y ∨ Be X Y

/-- `t` questions. -/
def Asks : Nat → Tape → Tape → Prop
  | 0, X, Y => Y = X
  | t + 1, X, Y => ∃ Z, Asks t X Z ∧ Ask Z Y

/-! ## The visits -/

theorem block_two (n : Nat) (X : Tape) : visit n (app [true, true] X) = visit (n + 1) X := by
  simp only [visit, rep_app_comm]

theorem visit_app (n : Nat) (w w' : List Bool) (X Y : Tape)
    (h : ∃ k, ∀ L : Tape, steps k ⟨app [true, false, true] L, app w X, .A⟩ = some ⟨L, cons true (app [true, true] (app w' Y)), .D⟩) :
    ∃ k, 0 < k ∧ steps k (visit (n + 1) (app w X)) = some (visit (n + 2) (app w' Y)) := by
  obtain ⟨k, h⟩ := h
  cases n with
  | zero => exact ⟨_, Nat.succ_pos _, block_two 1 _ ▸ visit_top (n := 1) (h blank)⟩
  | succ n =>
    refine ⟨4 * (1 + n + 1) + 1 + k + (2 * n + 4), by omega, ?_⟩
    rw [show n + 1 + 1 = 1 + n + 1 by omega, show n + 1 + 2 = n + 2 + 1 by omega, ← block_two (n + 2)]
    exact visit_next_j (j := 1) (m := n) h

/-- The head part `aaa` of the region. -/
def hd (X : Tape) : Tape := app [false, true, false, true, false, true] X

/-- A double visit asks the tape behind `aaa` once. -/
theorem double {X Y : Tape} (n : Nat) (h : Ask X Y) :
    ∃ k, 0 < k ∧ steps k (visit (n + 1) (hd X)) = some (visit (n + 3) (hd Y)) := by
  obtain ⟨k1, _, h1⟩ := visit_app n _ _ _ _ (head_first X)
  obtain ⟨k2, _, h2⟩ := visit_app (n + 1) _ _ _ _
    (match h with | .inl h => head_second_Al h | .inr h => head_second_Be h)
  exact ⟨k1 + k2, by omega, steps_seq trans h1 h2⟩

theorem doubles {X : Tape} (n : Nat) : ∀ (t : Nat) (Y : Tape), Asks t X Y →
    ∃ k, t ≤ k ∧ steps k (visit (n + 1) (hd X)) = some (visit (n + 1 + 2 * t) (hd Y))
  | 0, Y, h => ⟨0, Nat.le_refl _, by cases h; rfl⟩
  | t + 1, Y, ⟨Z, h1, h2⟩ => by
    obtain ⟨k, hk, h3⟩ := doubles n t Z h1
    obtain ⟨k', hk', h4⟩ := double (n + 2 * t) h2
    refine ⟨k + k', by omega, steps_seq trans h3 ?_⟩
    rw [show n + 1 + 2 * t = n + 2 * t + 1 by omega, show n + 1 + 2 * (t + 1) = n + 2 * t + 3 by omega]
    exact h4

/-! ## One counter -/

/-- The cells of a counter in state `s`. -/
def cw : Nat → List Bool
  | 0 => [true, true, false, true, false, true, true, true, false, true, false, true]
  | 1 => [false, true, true, true, true, true, false, true, true, true, true, true]
  | 2 => [true, true, true, true, true, true, true, true, true, true, true, true]
  | _ => [false, true, false, true, false, true, false, true, false, true, false, true]

/-- How many of `t` questions a counter in state `s` hands on. -/
def pass (s t : Nat) : Nat := t + (s + 3) / 4 - (t + s + 3) / 4

theorem ask_counter {X Y : Tape} (s : Nat) (hs : s < 4) (h : s ≠ 0 → Ask X Y) (h0 : s = 0 → Y = X) :
    Ask (app (cw s) X) (app (cw ((s + 1) % 4)) Y) := by
  match s, hs with
  | 0, _ => rw [h0 rfl]; exact .inl (w0 X)
  | 1, _ => exact (h (by decide)).elim (fun h => .inr (w1_Al h)) (fun h => .inr (w1_Be h))
  | 2, _ => exact (h (by decide)).elim (fun h => .inl (w2_Al h)) (fun h => .inl (w2_Be h))
  | 3, _ => exact (h (by decide)).elim (fun h => .inr (w3_Al h)) (fun h => .inr (w3_Be h))

theorem asks_counter {X : Tape} (s : Nat) (hs : s < 4) : ∀ (t : Nat) (Y : Tape), Asks (pass s t) X Y →
    Asks t (app (cw s) X) (app (cw ((s + t) % 4)) Y) := by
  intro t
  induction t with
  | zero =>
    intro Y h
    rw [show pass s 0 = 0 by simp only [pass]; omega] at h
    cases h
    rw [show (s + 0) % 4 = s by omega]
    rfl
  | succ t ih =>
    intro Y h
    rw [show (s + (t + 1)) % 4 = ((s + t) % 4 + 1) % 4 by omega]
    by_cases hz : (s + t) % 4 = 0
    · rw [show pass s (t + 1) = pass s t by simp only [pass]; omega] at h
      exact ⟨_, ih Y h, ask_counter _ (Nat.mod_lt _ (by decide)) (fun h => absurd hz h) (fun _ => rfl)⟩
    · rw [show pass s (t + 1) = pass s t + 1 by simp only [pass]; omega] at h
      obtain ⟨Z, h1, h2⟩ := h
      exact ⟨_, ih Z h1, ask_counter _ (Nat.mod_lt _ (by decide)) (fun _ => h2) (fun h => absurd h hz)⟩

/-! ## The chain -/

/-- The cells of the counters, in front of `X`. -/
def chain : List Nat → Tape → Tape
  | [], X => X
  | s :: ss, X => app (cw s) (chain ss X)

/-- How many of `t` questions get through the chain. -/
def through : List Nat → Nat → Nat
  | [], t => t
  | s :: ss, t => through ss (pass s t)

/-- The states after `t` questions. -/
def moved : List Nat → Nat → List Nat
  | [], _ => []
  | s :: ss, t => (s + t) % 4 :: moved ss (pass s t)

theorem chain_run {X Y : Tape} : ∀ (ss : List Nat) (t : Nat), (∀ s ∈ ss, s < 4) → Asks (through ss t) X Y →
    Asks t (chain ss X) (chain (moved ss t) Y)
  | [], _, _, h => h
  | s :: ss, t, hs, h => asks_counter s (hs s (List.mem_cons_self ..)) t _
      (chain_run ss _ (fun x hx => hs x (List.mem_cons_of_mem _ hx)) h)

theorem moved_three : ∀ M, moved (List.replicate M 3) 1 = List.replicate M 0
  | 0 => rfl
  | M + 1 => by simp only [List.replicate_succ, moved]; rw [show pass 3 1 = 1 from rfl, moved_three M]

theorem through_three : ∀ M, through (List.replicate M 3) 1 = 1
  | 0 => rfl
  | M + 1 => by simp only [List.replicate_succ, through]; rw [show pass 3 1 = 1 from rfl, through_three M]

/-- Before `u + 1` questions get through `M` counters in state 0, the first one is asked at least `(4/3)^M * (u + 1) - 1` times. -/
theorem through_zero : ∀ M u, ∃ t, through (List.replicate M 0) t = u ∧ 4 ^ M * (u + 1) ≤ 3 ^ M * (t + 1)
  | 0, u => ⟨u, rfl, Nat.le_refl _⟩
  | M + 1, u => by
    obtain ⟨t, h1, h2⟩ := through_zero M u
    refine ⟨t + t / 3 + 1, ?_, ?_⟩
    · simp only [List.replicate_succ, through]
      rw [show pass 0 (t + t / 3 + 1) = t by simp only [pass]; omega, h1]
    · calc 4 ^ (M + 1) * (u + 1) = 4 * (4 ^ M * (u + 1)) := by rw [Nat.pow_succ, Nat.mul_comm (4 ^ M) 4, Nat.mul_assoc]
        _ ≤ 4 * (3 ^ M * (t + 1)) := Nat.mul_le_mul_left _ h2
        _ = 3 ^ M * (4 * (t + 1)) := Nat.mul_left_comm ..
        _ ≤ 3 ^ M * (3 * (t + t / 3 + 1 + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ (M + 1) * (t + t / 3 + 1 + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- **A fresh reservoir.** From the visit with `M` counters in state 3 in front of a tape that answers one question, the machine
runs for at least `t` more steps, with `4^M ≤ 3^M * (t + 1)`. -/
theorem far_chain {X Y : Tape} (n M : Nat) (h : Ask X Y) :
    ∃ t c, 4 ^ M ≤ 3 ^ M * (t + 1) ∧ steps t (visit (n + 1) (hd (chain (List.replicate M 3) X))) = some c := by
  have h1 : Asks 1 (chain (List.replicate M 3) X) (chain (List.replicate M 0) Y) := by
    have := chain_run (X := X) (Y := Y) (List.replicate M 3) 1 (by intro s hs; rw [(List.mem_replicate.1 hs).2]; decide)
      (by rw [through_three]; exact ⟨X, rfl, h⟩)
    rwa [moved_three] at this
  obtain ⟨t, ht, h2⟩ := through_zero M 0
  have h3 := chain_run (X := Y) (Y := Y) (List.replicate M 0) t (by intro s hs; rw [(List.mem_replicate.1 hs).2]; decide)
    (by rw [ht]; rfl)
  obtain ⟨k1, _, h4⟩ := doubles n 1 _ h1
  obtain ⟨k2, hk, h5⟩ := doubles (n + 2) t _ h3
  have h6 := steps_seq trans h4 h5
  rw [show k1 + k2 = t + (k1 + k2 - t) by omega] at h6
  obtain ⟨c, h7⟩ := steps_le trans h6
  exact ⟨t, c, by simpa using h2, h7⟩

end H136824
