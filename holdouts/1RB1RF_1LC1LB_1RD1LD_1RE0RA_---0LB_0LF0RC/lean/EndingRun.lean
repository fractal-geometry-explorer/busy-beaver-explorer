import EvIff
import Ending

/-!
# How a countdown ends, for the machine

`Ending.lean` counts how the abstract walk ends.  Here each round is a run of the machine (`adv_run`), so:

* `fate_halts`: a start whose fate is `halt` is an event from which the machine halts;
* `both_ends`: for every value `f` of the first counter, every `p` and every last counter `e`, the machine halts from
  some event `3 2^(n+1) 3^(p+3) 0 3^f 4 3^(e+1) 1` and reaches the empty counter without a halt from another.  So
  the counters alone never tell how a countdown ends.

The present countdown starts from such an event, with `n = f = 131245843096` and `p = 0` (`at_start` in Plane.lean).
-/

namespace H279.Ending

open TM

/-- The event of a form with first counter `f` and last counter `e`. -/
def evt (s : F) (f n p e : Nat) : H279.S :=
  match s with
  | .k3 => .k3 n p f e
  | .k4 => .k4 n p (f - 1) e
  | .k6 => .k6 n p (f - 1) e
  | .k7 => .k7 n p f e
  | .a => .k0 n (n + 2) p (f - 1) e
  | .b => .k0 n n p (f - 1) e

/-- What the machine does from `c`, when the walk is at `x`. -/
def Does (c : Config) : X → Prop
  | (.run s f, n, p) => ∃ e, Star' c (cfg (evt s f n p e))
  | (.halt, _, _) => Halts trans c
  | (.new, _, _) => ∃ n p e, Star' c (cfg (.k4 n p 0 e))

theorem go1 {s s' : H279.S} (h : next s = some s') : Star' (cfg s) (cfg s') := by
  have hl := hstep s _ rfl
  rw [h] at hl
  obtain ⟨_, hp, rfl⟩ := hl
  exact hp.star

theorem stop {s : H279.S} (h : next s = none) : Halts trans (cfg s) := by
  have hl := hstep s _ rfl
  rw [h] at hl
  exact hl

theorem Does.pre {c c' : Config} (h : Star' c c') : ∀ {x : X}, Does c' x → Does c x
  | (.run _ _, _, _), ⟨e, h'⟩ => ⟨e, h.trans h'⟩
  | (.halt, _, _), h' => Halts.pre h h'
  | (.new, _, _), ⟨n, p, e, h'⟩ => ⟨n, p, e, h.trans h'⟩

/-- Evaluate `next` where the remainders are known. -/
macro "nxt" : tactic => `(tactic| (
  simp only [next]
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (exact absurd trivial ‹_›)
    | (refine congrArg some ?_; congr 1 <;> omega)))

/-- An empty counter in form k2: the last counter becomes 1 less, and a counter 2 appears. -/
theorem from_k2 (n a : Nat) (hn : 1 ≤ n) (ha : 3 ≤ a) : next (.k2 n 0 a) = some (.k3 (n - 1) 0 2 (a - 1)) := by nxt

theorem k7_zero (m p e : Nat) :
    ∃ e', Star' (cfg (.k7 (4 * m) p 0 e)) (cfg (.k3 (3 * m + 2 * p + 26) 0 2 e')) := by
  have h₁ : next (.k7 (4 * m) p 0 e) = some (.k9 (3 * m + 2 * p) (e + 3 * m + p)) := by nxt
  have h₂ := from_k2 (3 * m + 2 * p + 27) (e + 3 * m + p + 24) (by omega) (by omega)
  exact ⟨_, (go1 h₁).trans ((go1 (s' := .k2 (3 * m + 2 * p + 27) 0 (e + 3 * m + p + 24)) rfl).trans (go1 h₂))⟩

theorem k7_three (m p e : Nat) :
    ∃ e', Star' (cfg (.k7 (4 * m + 3) p 0 e)) (cfg (.k3 (3 * m + 2 * p + 30) 0 2 e')) := by
  have h₁ : next (.k7 (4 * m + 3) p 0 e) = some (.k9 (3 * m + 2 * p + 4) (e + 3 * m + p + 2)) := by nxt
  have h₂ := from_k2 (3 * m + 2 * p + 31) (e + 3 * m + p + 26) (by omega) (by omega)
  exact ⟨_, (go1 h₁).trans ((go1 (s' := .k2 (3 * m + 2 * p + 31) 0 (e + 3 * m + p + 26)) rfl).trans (go1 h₂))⟩

set_option maxHeartbeats 4000000 in
/-- **A round of the walk is a run of the machine.** -/
theorem adv_run (s : F) (f n p e : Nat) (hn : 4 ≤ n) (hs : Side f s f) :
    Does (cfg (evt s f n p e)) (adv (.run s f, n, p)) := by
  obtain ⟨-, h₂, h₃⟩ := hs
  by_cases h0 : s = .k3 ∧ f = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [adv, ite_eq_left ⟨rfl, rfl⟩]
    have h₁ : next (.k3 n p 0 e) = some (.k2 (n - 1) 0 (e + p + 5)) := by nxt
    have h₂ := from_k2 (n - 1) (e + p + 5) (by omega) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at h₂
    exact ⟨e + p + 5 - 1, (go1 h₁).trans (go1 h₂)⟩
  · rw [adv, ite_eq_right h0]
    obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + r := ⟨n / 4, n % 4, Nat.mod_lt _ (by decide), by omega⟩
    have e₁ : (4 * m + r) % 4 = r := by omega
    have e₂ : (4 * m + r) / 4 = m := by omega
    simp only [e₁, e₂]
    clear e₁ e₂
    by_cases h7 : s = .k7 ∧ f = 0 ∧ (r = 0 ∨ r = 3)
    · obtain ⟨rfl, rfl, rfl | rfl⟩ := h7
      · simpa [co, out, evt, Does] using k7_zero m p e
      · simpa [co, out, evt, Does] using k7_three m p e
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> cases s <;>
      rcases f with _ | _ | g <;>
      first
        | exact absurd ⟨rfl, rfl⟩ h0
        | exact absurd ⟨rfl, rfl, .inl rfl⟩ h7
        | exact absurd ⟨rfl, rfl, .inr rfl⟩ h7
        | (have := h₂ (.inl rfl); omega)
        | (have := h₂ (.inr rfl); omega)
        | (have := h₃ (.inl rfl); omega)
        | (have := h₃ (.inr rfl); omega)
        | exact ⟨_, _, _, Star.refl _⟩
        | (refine stop ?_; simp only [evt]; nxt; done)
        | (refine ⟨e, go1 ?_⟩; simp [co, evt]; nxt; done)
        | (refine ⟨e, (go1 (s' := .k5 _ _ _ _) rfl).trans (go1 ?_)⟩; simp [co, evt]; nxt; done)
        | (refine ⟨e, (go1 (s' := .k5 _ _ _ _) rfl).trans ((go1 (s' := .k8 (3 * m) (3 * m) p (g + 1) e) ?_).trans (go1 ?_))⟩ <;>
            simp [co, evt] <;> nxt; done)
        | (refine ⟨e, (go1 (s' := .k5 _ _ _ _) rfl).trans ((go1 (s' := .k8 (3 * m + 4) (3 * m + 2) p (g + 1) e) ?_).trans
            (go1 ?_))⟩ <;> simp [co, evt] <;> nxt; done)

theorem adv_big {j : Nat} {s : F} {f n p : Nat} (hs : Side (f + 2) s f) (hn : 4 ^ (j + 1) ≤ n) :
    ∀ s' f', (adv (.run s f, n, p)).1 = .run s' f' → 4 ^ j ≤ (adv (.run s f, n, p)).2.1 := by
  intro s' f' h
  have h4 : 4 * 4 ^ j ≤ n := by rw [Nat.pow_succ] at hn; omega
  have h1 : 1 ≤ 4 ^ j := Nat.pow_pos (by decide)
  by_cases h0 : s = .k3 ∧ f = 0
  · rw [adv, ite_eq_left h0]; simp only; omega
  · rw [adv, ite_eq_right h0] at h ⊢
    have h₂ := (rule_ok (by omega) hs h0 (Nat.mod_lt _ (by decide)) h).2.1
    have h₃ := Nat.mul_le_mul h₂ (show 4 ^ j ≤ n / 4 by omega)
    simp only; omega

/-- **The walk tells what the machine does**, for as many rounds as `n` has pairs of binary digits. -/
theorem advs_run : ∀ (j : Nat) (s : F) (f n p e : Nat), 4 ^ j ≤ n → Side f s f →
    Does (cfg (evt s f n p e)) (advs j (.run s f, n, p))
  | 0, _, _, _, _, e, _, _ => ⟨e, Star.refl _⟩
  | j + 1, s, f, n, p, e, hn, hs => by
    have h1 : 1 ≤ 4 ^ j := Nat.pow_pos (by decide)
    have h := adv_run s f n p e (by rw [Nat.pow_succ] at hn; omega) hs
    have hb := adv_big (j := j) (p := p) ⟨by omega, hs.2⟩ hn
    have hd := adv_side (B := f + 2) (n := n) (p := p) (by omega) ⟨by omega, hs.2⟩
    rw [advs]
    revert h hb hd
    generalize adv (.run s f, n, p) = x
    intro h hb hd
    obtain ⟨d, n', p'⟩ := x
    cases d with
    | run s' f' =>
      obtain ⟨e', h⟩ := h
      exact (advs_run j s' f' n' p' e' (hb _ _ rfl) ⟨Nat.le_refl _, (hd _ _ rfl).2⟩).pre h
    | halt =>
      have : ∀ j, advs j (.halt, n', p') = (.halt, n', p') := by
        intro j; induction j with | zero => rfl | succ j ih => rw [advs]; exact ih
      rw [this]; exact h
    | new =>
      have : ∀ j, advs j (.new, n', p') = (.new, n', p') := by
        intro j; induction j with | zero => rfl | succ j ih => rw [advs]; exact ih
      rw [this]; exact h

/-- **A start whose fate is `halt` halts.** -/
theorem fate_halts {k f p t : Nat} (e : Nat) (h : fate k f p t = .halt) : Halts trans (cfg (.k3 (t + 4 ^ k) p f e)) := by
  have hr := advs_run k .k3 f (t + 4 ^ k) p e (by omega) ⟨Nat.le_refl _, by simp, by simp⟩
  unfold fate at h
  revert h hr
  generalize advs k (.run .k3 f, t + 4 ^ k, p) = x
  obtain ⟨d, n', p'⟩ := x
  rintro rfl h
  exact h

theorem fate_new {k f p t : Nat} (e : Nat) (h : fate k f p t = .new) :
    ∃ n' p' e', Star' (cfg (.k3 (t + 4 ^ k) p f e)) (cfg (.k4 n' p' 0 e')) := by
  have hr := advs_run k .k3 f (t + 4 ^ k) p e (by omega) ⟨Nat.le_refl _, by simp, by simp⟩
  unfold fate at h
  revert h hr
  generalize advs k (.run .k3 f, t + 4 ^ k, p) = x
  obtain ⟨d, n', p'⟩ := x
  rintro rfl h
  exact h

/-- **Both endings occur for every counter.**  Whatever the first counter `f`, the second number `p` and the last
counter `e` are, the machine halts from the event `k3 n p f e` for some `n`, and for some other `n` it empties the first
counter in form k4, from where it builds a new large counter. -/
theorem both_ends (f p e : Nat) : (∃ n, Halts trans (cfg (.k3 n p f e))) ∧
    ∃ n n' p' e', Star' (cfg (.k3 n p f e)) (cfg (.k4 n' p' 0 e')) := by
  obtain ⟨⟨t, ht⟩, u, hu⟩ := both f p
  exact ⟨⟨_, fate_halts e ht⟩, _, fate_new e hu⟩

end H279.Ending
