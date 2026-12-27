import EvIff
import TM.PlaneWalk
import TM.FuelRun

/-!
# While the first counter lasts, the event map is a walk on two numbers

As long as the first counter is large, the events (`next`, EvState.lean) go through six forms, each with two numbers
`n`, `p` that depend only on `n mod 4` (`T`); the first counter `f` loses at most 1 per round and the last counter `e`
does not change (`round_ok`).  So the machine is safe for as many rounds as the counter allows, and
`TM.PlaneWalk` makes many of them at once.  The tape then holds a block of `p` runs of 3, so at least `p` steps were
made (`time_p`).
-/

namespace H279

open TM PlaneWalk

/-- The forms of the walk; `a` and `b` are the events `k0` that come from `k5` with `n` even and odd. -/
inductive F where
  | k3 | k4 | k6 | k7 | a | b

/-- The event of a form, with first counter `f` and last counter `e`. -/
def ev (x : Pt F) (f e : Nat) : S :=
  match x.s with
  | .k3 => .k3 x.n x.p f e
  | .k4 => .k4 x.n x.p (f - 1) e
  | .k6 => .k6 x.n x.p (f - 1) e
  | .k7 => .k7 x.n x.p f e
  | .a => .k0 x.n (x.n + 2) x.p (f - 1) e
  | .b => .k0 x.n x.n x.p (f - 1) e

/-- The rules: `n = 4 m + r` becomes `a m + b p + c` and `p` becomes `a' m + b' p + c'`. -/
def T (s : F) (r : Nat) : Rule F :=
  match s with
  | .k3 => match r with
    | 0 => ⟨.k6, 3, 0, 1, 3, 1, 0⟩
    | 1 => ⟨.k6, 3, 0, 0, 3, 1, 1⟩
    | 2 => ⟨.k4, 3, 2, 4, 3, 1, 3⟩
    | _ => ⟨.k4, 3, 2, 3, 3, 1, 4⟩
  | .k4 => match r with
    | 0 => ⟨.k4, 6, 2, 21, 3, 1, 10⟩
    | 1 => ⟨.b, 3, 0, 3, 0, 1, 2⟩
    | 2 => ⟨.a, 3, 0, 2, 0, 1, 2⟩
    | _ => ⟨.k4, 6, 2, 27, 3, 1, 12⟩
  | .k6 => match r with
    | 0 => ⟨.k3, 3, 0, 1, 3, 1, 7⟩
    | 1 => ⟨.k7, 3, 2, 1, 3, 1, 0⟩
    | 2 => ⟨.k7, 3, 2, 0, 3, 1, 1⟩
    | _ => ⟨.k3, 3, 0, 5, 3, 1, 9⟩
  | .k7 => match r with
    | 0 => ⟨.k7, 3, 2, 16, 3, 1, 12⟩
    | 1 => ⟨.k3, 3, 0, 11, 3, 1, 20⟩
    | 2 => ⟨.k3, 3, 0, 10, 3, 1, 21⟩
    | _ => ⟨.k7, 3, 2, 20, 3, 1, 14⟩
  | .a => match r with
    | 0 => ⟨.k4, 7, 2, 9, 7, 1, 11⟩
    | 1 => ⟨.k6, 7, 0, 13, 7, 1, 11⟩
    | 2 => ⟨.k6, 7, 0, 13, 7, 1, 13⟩
    | _ => ⟨.k4, 7, 2, 16, 7, 1, 16⟩
  | .b => match r with
    | 0 => ⟨.k4, 7, 2, 7, 7, 1, 9⟩
    | 1 => ⟨.k6, 7, 0, 11, 7, 1, 9⟩
    | 2 => ⟨.k6, 7, 0, 11, 7, 1, 11⟩
    | _ => ⟨.k4, 7, 2, 14, 7, 1, 14⟩

/-- Evaluate `next` where the remainders are known. -/
macro "nxt" : tactic => `(tactic| (
  simp only [next]
  repeat' split
  all_goals first
    | (exfalso; omega)
    | (refine congrArg some ?_; congr 1 <;> omega)))

set_option maxHeartbeats 2000000 in
/-- One round of the walk is one, two or three events, and takes at most 1 from the first counter. -/
theorem round_ok (x : Pt F) (f e : Nat) (hf : 4 ≤ f) : ∃ f', f ≤ f' + 1 ∧ f' ≤ f ∧
    (next (ev x f e) = some (ev (round T x) f' e) ∨
      (∃ s₁, next (ev x f e) = some s₁ ∧ next s₁ = some (ev (round T x) f' e)) ∨
      ∃ s₁ s₂, next (ev x f e) = some s₁ ∧ next s₁ = some s₂ ∧ next s₂ = some (ev (round T x) f' e)) := by
  obtain ⟨s, n, p⟩ := x
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + r := ⟨n / 4, n % 4, Nat.mod_lt _ (by decide), by omega⟩
  have h₁ : (4 * m + r) % 4 = r := by omega
  have h₂ : (4 * m + r) / 4 = m := by omega
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [round, h₁, h₂, T, ev]
  case inl.k4 =>
    exact ⟨f - 1, by omega, by omega, .inr (.inr ⟨_, .k8 (3 * m) (3 * m) p (f - 1) e, rfl, by nxt, by nxt⟩)⟩
  case inr.inr.inr.k4 =>
    exact ⟨f - 1, by omega, by omega, .inr (.inr ⟨_, .k8 (3 * m + 4) (3 * m + 2) p (f - 1) e, rfl, by nxt, by nxt⟩)⟩
  case inr.inl.k4 | inr.inr.inl.k4 => exact ⟨f, by omega, by omega, .inr (.inl ⟨_, rfl, by nxt⟩)⟩
  case inl.k3 | inr.inl.k3 | inr.inr.inl.k3 | inr.inr.inr.k3 | inl.k6 | inr.inl.k6 | inr.inr.inl.k6 | inr.inr.inr.k6 =>
    exact ⟨f, by omega, by omega, .inl (by nxt)⟩
  all_goals exact ⟨f - 1, by omega, by omega, .inl (by nxt)⟩

/-! ## From blank tape -/

/-- The run from blank tape reaches the event `s`, as event number `i` or later. -/
def At (i : Nat) (s : S) : Prop := (∃ j, i ≤ j ∧ orbit next s0 j = some s) ∧ ∃ t, steps t init = some (cfg s)

theorem At.next {i : Nat} {s s' : S} (h : At i s) (hn : next s = some s') : At (i + 1) s' := by
  obtain ⟨⟨j, hj, ho⟩, t, ht⟩ := h
  refine ⟨⟨j + 1, by omega, by simp only [orbit, ho, Option.bind, hn]⟩, ?_⟩
  have hl := hstep s _ rfl
  rw [hn] at hl
  obtain ⟨_, ⟨u, hu⟩, rfl⟩ := hl
  exact ⟨_, steps_seq trans ht hu⟩

theorem At.le {i j : Nat} {s : S} (h : At j s) (hi : i ≤ j) : At i s :=
  ⟨let ⟨k, hk, ho⟩ := h.1; ⟨k, by omega, ho⟩, h.2⟩

theorem At.orbit : ∀ (n i : Nat) {s s' : S}, At i s → TM.orbit H279.next s n = some s' → At (i + n) s'
  | 0, _, _, _, h, ho => by cases ho; exact h
  | n + 1, i, s, s', h, ho => by
    simp only [TM.orbit] at ho
    cases e : TM.orbit H279.next s n with
    | none => rw [e] at ho; cases ho
    | some s₁ => rw [e] at ho; exact (At.orbit n i h e).next ho

deriving instance DecidableEq for S

/-- The event at which the present first counter appears: number 62. -/
theorem at_start : At 62 (ev ⟨.k3, 131245843096, 0⟩ 131245843096 103352228709) := by
  have h : At 0 s0 := ⟨⟨0, Nat.le_refl _, rfl⟩, by
    obtain ⟨t, h⟩ : ∃ t, steps t init = some (cfg s0) := ⟨1096, run0.trans (congrArg some (by
      simp only [s0, cfg, Y]; cfg_rfl))⟩
    exact ⟨t, h⟩⟩
  have h62 : orbit next s0 62 = some (ev ⟨.k3, 131245843096, 0⟩ 131245843096 103352228709) := by
    decide +kernel
  exact (At.orbit 62 0 h h62).le (by omega)

/-- **While the counter lasts, the run follows the walk.** -/
theorem at_go : ∀ (k i : Nat) (x : Pt F) (f e : Nat), At i (ev x f e) → k + 3 ≤ f →
    ∃ f', f ≤ f' + k ∧ At (i + k) (ev (go T k x) f' e)
  | 0, _, _, f, _, h, _ => ⟨f, by omega, h⟩
  | k + 1, i, x, f, e, h, hf => by
    obtain ⟨f₁, h₁, -, h₂⟩ := round_ok x f e (by omega)
    have h₃ : At (i + 1) (ev (round T x) f₁ e) := by
      rcases h₂ with h₂ | ⟨s₁, h₂, h₃⟩ | ⟨s₁, s₂, h₂, h₃, h₄⟩
      · exact h.next h₂
      · exact ((h.next h₂).next h₃).le (by omega)
      · exact (((h.next h₂).next h₃).next h₄).le (by omega)
    obtain ⟨f', h₄, h₅⟩ := at_go k (i + 1) (round T x) f₁ e h₃ (by omega)
    exact ⟨f', by omega, by rw [show i + (k + 1) = i + 1 + k by omega]; exact h₅⟩

/-! ## Time -/

theorem rep011 (X : Tape) : ∀ n i, i < n → rep n [false, true, true] X (3 * i + 1) = true
  | n + 1, 0, _ => rfl
  | n + 1, i + 1, h => rep011 X n i (by omega)

/-- The block of `n` runs of 2 was written cell by cell. -/
theorem time_n {i : Nat} {x : Pt F} {f e : Nat} (h : At i (ev x f e)) (hn : 1 ≤ x.n) :
    ∃ c, steps (3 * x.n) init = some c := by
  obtain ⟨-, t, ht⟩ := h
  obtain ⟨s, n, p⟩ := x
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hn; omega⟩
  have key : (cfg (ev ⟨s, n + 1, p⟩ f e)).r (3 * n + 4 + 1) = true := by
    cases s
    · exact rep011 _ (n + 1 + 1) n (by omega)
    · exact rep011 _ (n + 1 + 5) n (by omega)
    · exact rep011 _ (n + 1 + 2) n (by omega)
    · exact rep011 _ (n + 1 + 12) n (by omega)
    · exact rep011 _ (n + 1 + 3) n (by omega)
    · exact rep011 _ (n + 1 + 3) n (by omega)
  obtain ⟨c, hc⟩ := FuelRun.time_right ht key
  rw [show 3 * n + 4 = 3 * (n + 1) + 1 by omega] at hc
  exact TM.steps_le trans hc

/-! ## Many rounds -/

/-- After `16 · 2^t` rounds the number `n` has at least `E` bits. -/
@[noinline] def far (t E : Nat) : Bool := decide (E ≤ (run T (bits t) ⟨.k3, 131245843096, 0⟩).n.log2)

/-- **What a long run proves**: no halting event among the first `62 + 16 · 2^t`, and no halt in the first `2^E`
steps, as long as the counter covers the rounds. -/
theorem far_sound {t E : Nat} (h : far t E = true) (ht : 16 * 2 ^ t + 3 ≤ 131245843096) (hE : 1 ≤ E) :
    (∀ n, n ≤ 62 + 16 * 2 ^ t → orbit next s0 n ≠ none) ∧ ∃ c, steps (2 ^ E) init = some c := by
  obtain ⟨f', -, h₁⟩ := at_go (16 * 2 ^ t) 62 _ _ _ at_start ht
  rw [far, run_bits, decide_eq_true_eq] at h
  constructor
  · intro n hn h₀
    obtain ⟨⟨j, hj, ho⟩, -⟩ := h₁
    have : ∀ k, orbit next s0 (n + k) = none := by
      intro k
      induction k with
      | zero => exact h₀
      | succ k ih => rw [← Nat.add_assoc]; simp only [orbit, ih, Option.bind]
    rw [show j = n + (j - n) by omega, this] at ho
    cases ho
  · have h₀ : (go T (16 * 2 ^ t) ⟨.k3, 131245843096, 0⟩).n ≠ 0 := by
      intro h₀; rw [h₀] at h; simp at h; omega
    have h₂ := (Nat.le_log2 h₀).1 h
    obtain ⟨c, hc⟩ := time_n h₁ (by omega)
    generalize (go T (16 * 2 ^ t) ⟨.k3, 131245843096, 0⟩).n = n at *
    rw [show 3 * n = 2 ^ E + (3 * n - 2 ^ E) by omega] at hc
    exact TM.steps_le trans hc

end H279
