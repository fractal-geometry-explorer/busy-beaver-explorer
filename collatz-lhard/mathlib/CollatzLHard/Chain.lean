import CollatzLHard.Terras
import CollatzLHard.AppendixA

/-!
# Appendix A: the gap–displacement chain

All randomness in Appendix A comes from fair bits.  This file sets up the finite-horizon framework used for the
coalescence estimate, with no measure theory:

* a step function `step : S → Bool → S` driven by one fair bit; `Ex k f s` is the mean of `f` after `k` steps (an
  average over the `2^k` bit strings, `ex_sum`); `Cost A c k s` is the mean cost `Σ_{t < min(τ_A, k)} c(X_t)`, and
  `cost_le` bounds it by any **supersolution** (a potential that pays for each step).  This replaces optional
  stopping: every probabilistic estimate of Appendix A becomes an explicit potential with a one-step inequality.
* the chain of the draft: the state `(p, Z, o)` says that the trajectory with the lower exponent, `X`, and the other,
  `Y`, satisfy `Y = 3^p X + Z`, with `o` recording which of the two original trajectories is `X`.  One step reads
  the parity `x` of `X` (the parity of `Y` is then `x + Z mod 2`); at a tie with opposite parities the even input goes
  first, as in the draft.
* `meet_iff`, `count_eq`: the trajectories of `h` and `3^p h + z` meet with balanced odd counts by time `n` exactly
  when the chain started at `(p, z)` is absorbed at `(0, 0)` by time `n`, and by Terras' bijection the number of
  residues `h mod 2^n` that have not met is `2^n` times the chain's probability of not being absorbed.
-/

namespace Collatz.Chain

open Finset

/-! ## The finite-horizon framework -/

section Framework

variable {S : Type*} (step : S → Bool → S)

/-- The state after reading the bits `bs`, first bit first. -/
def runF : (k : ℕ) → S → (Fin k → Bool) → S
  | 0, s, _ => s
  | k + 1, s, bs => runF k (step s (bs 0)) (Fin.tail bs)

/-- The mean of `f` after `k` fair steps. -/
noncomputable def Ex : ℕ → (S → ℝ) → S → ℝ
  | 0, f, s => f s
  | k + 1, f, s => (Ex k f (step s false) + Ex k f (step s true)) / 2

variable {step}

theorem ex_sum : ∀ (k : ℕ) (f : S → ℝ) (s : S),
    Ex step k f s = (∑ bs : Fin k → Bool, f (runF step k s bs)) / 2 ^ k := by
  intro k
  induction k with
  | zero => intro f s; simp [Ex, runF]
  | succ k ih =>
    intro f s
    simp only [Ex, ih]
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.consEquiv, Equiv.coe_fn_mk, runF, Fin.cons_zero, Fin.tail_cons]
    rw [pow_succ]; field_simp; ring

theorem ex_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : ∀ k s, Ex step k f s ≤ Ex step k g s := by
  intro k
  induction k with
  | zero => intro s; exact h s
  | succ k ih => intro s; simp only [Ex]; linarith [ih (step s false), ih (step s true)]

theorem ex_affine (f : S → ℝ) (a b : ℝ) : ∀ k s, Ex step k (fun s => a * f s + b) s = a * Ex step k f s + b := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; simp only [Ex, ih]; ring

theorem ex_const (b : ℝ) : ∀ k (s : S), Ex step k (fun _ => b) s = b := by
  intro k s; have := ex_affine (step := step) (fun _ => (0 : ℝ)) 0 b k s; simpa using this

theorem ex_add_time : ∀ (j k : ℕ) (f : S → ℝ) (s : S), Ex step (j + k) f s = Ex step j (Ex step k f) s := by
  intro j
  induction j with
  | zero => intro k f s; simp [Ex]
  | succ j ih =>
    intro k f s
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [Ex, ih]

/-- One more step at the end. -/
theorem ex_succ' (k : ℕ) (f : S → ℝ) (s : S) :
    Ex step (k + 1) f s = Ex step k (fun s => (f (step s false) + f (step s true)) / 2) s := by
  rw [ex_add_time]; rfl

/-- A one-step contraction `P f ≤ a f + b` iterates. -/
theorem ex_contract (f : S → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (h : ∀ s, (f (step s false) + f (step s true)) / 2 ≤ a * f s + b) :
    ∀ k s, Ex step k f s ≤ a ^ k * f s + b * ∑ i ∈ range k, a ^ i := by
  intro k
  induction k with
  | zero => intro s; simp [Ex]
  | succ k ih =>
    intro s
    rw [ex_succ']
    calc Ex step k (fun s => (f (step s false) + f (step s true)) / 2) s
        ≤ Ex step k (fun s => a * f s + b) s := ex_mono h k s
      _ = a * Ex step k f s + b := ex_affine f a b k s
      _ ≤ a * (a ^ k * f s + b * ∑ i ∈ range k, a ^ i) + b := by
          have := ih s; nlinarith
      _ = a ^ (k + 1) * f s + b * ∑ i ∈ range (k + 1), a ^ i := by
          rw [geom_sum_succ, pow_succ]; ring

/-- The mean cost `Σ_{t < min(τ_A, k)} c(X_t)`, with `τ_A` the first visit to `A`. -/
noncomputable def Cost (step : S → Bool → S) (A : S → Prop) [DecidablePred A] (c : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s => if A s then 0 else c s + (Cost step A c k (step s false) + Cost step A c k (step s true)) / 2

variable {A : S → Prop} [DecidablePred A]

/-- **Comparison with a supersolution.** -/
theorem cost_le (c : S → ℝ) (Φ : ℕ → S → ℝ) (h0 : ∀ k s, 0 ≤ Φ k s)
    (h : ∀ k s, ¬ A s → c s + (Φ k (step s false) + Φ k (step s true)) / 2 ≤ Φ (k + 1) s) :
    ∀ k s, Cost step A c k s ≤ Φ k s := by
  intro k
  induction k with
  | zero => intro s; simp only [Cost]; exact h0 0 s
  | succ k ih =>
    intro s
    simp only [Cost]
    split_ifs with hA
    · exact h0 _ s
    · have := h k s hA; linarith [ih (step s false), ih (step s true)]

/-- The indicator of not being in `A`. -/
noncomputable def alive (s : S) : ℝ := if A s then 0 else 1

theorem ex_alive_absorbed (hcl : ∀ s b, A s → A (step s b)) :
    ∀ k s, A s → Ex step k (alive (A := A)) s = 0 := by
  intro k
  induction k with
  | zero => intro s hs; simp [Ex, alive, hs]
  | succ k ih => intro s hs; simp [Ex, ih _ (hcl s false hs), ih _ (hcl s true hs)]

theorem ex_alive_le_one : ∀ k s, Ex step k (alive (A := A)) s ≤ 1 := by
  intro k s
  have := ex_mono (step := step) (f := alive (A := A)) (g := fun _ => 1)
    (fun s => by unfold alive; split_ifs <;> norm_num) k s
  rwa [ex_const] at this

theorem ex_alive_nonneg : ∀ k s, 0 ≤ Ex step k (alive (A := A)) s := by
  intro k s
  have := ex_mono (step := step) (f := fun _ => (0 : ℝ)) (g := alive (A := A))
    (fun s => by unfold alive; split_ifs <;> norm_num) k s
  rwa [ex_const] at this

/-- **Markov's inequality for the absorption time**: `k · Pr(τ ≥ k) ≤ E min(τ, k)`. -/
theorem markov_alive (hcl : ∀ s b, A s → A (step s b)) :
    ∀ (k : ℕ) s, (k : ℝ) * Ex step k (alive (A := A)) s ≤ Cost step A (fun _ => 1) k s := by
  intro k
  induction k with
  | zero => intro s; simp [Cost]
  | succ k ih =>
    intro s
    simp only [Cost]
    split_ifs with hA
    · rw [ex_alive_absorbed hcl _ s hA]; simp
    · simp only [Ex]
      have h1 := ih (step s false); have h2 := ih (step s true)
      have l1 := ex_alive_le_one (step := step) (A := A) k (step s false)
      have l2 := ex_alive_le_one (step := step) (A := A) k (step s true)
      push_cast
      nlinarith

end Framework

/-! ## The chain -/

/-- `Z` is odd. -/
def zo (Z : ℤ) : Bool := decide (Z % 2 ≠ 0)

/-- The tie case: gap `0`, `X` odd and `Y` even (so `Z` odd); the even input goes first. -/
def Tie (p : ℕ) (Z : ℤ) (x : Bool) : Prop := p = 0 ∧ x = true ∧ zo Z = true

instance (p : ℕ) (Z : ℤ) (x : Bool) : Decidable (Tie p Z x) := by unfold Tie; infer_instance

/-- **One step of the pair** `(p, Z)`, reading the parity `x` of `X`; the parity of `Y` is `x + Z mod 2`. -/
def cstep (q : ℕ × ℤ) (x : Bool) : ℕ × ℤ :=
  if Tie q.1 q.2 x then (1, (1 - 3 * q.2) / 2)
  else
    let y := xor x (zo q.2)
    let p' := q.1 + y.toNat - x.toNat
    (p', (3 ^ y.toNat * q.2 + y.toNat - 3 ^ p' * x.toNat) / 2)

/-- The state: gap, displacement, and whether `X` is the second original trajectory. -/
structure St where
  p : ℕ
  Z : ℤ
  o : Bool

/-- The pair part of a state. -/
def St.q (s : St) : ℕ × ℤ := (s.p, s.Z)

/-- The parity of `X`, from the parity `b` of the first original trajectory. -/
def xbit (s : St) (b : Bool) : Bool := xor b (s.o && zo s.Z)

/-- One step of the chain, reading the parity `b` of the first original trajectory. -/
def stepSt (s : St) (b : Bool) : St :=
  ⟨(cstep s.q (xbit s b)).1, (cstep s.q (xbit s b)).2, xor s.o (decide (Tie s.p s.Z (xbit s b)))⟩

/-- Absorbed: equal exponents and equal values. -/
def Abs (s : St) : Prop := s.p = 0 ∧ s.Z = 0

instance (s : St) : Decidable (Abs s) := by unfold Abs; infer_instance

theorem abs_closed (s : St) (b : Bool) (h : Abs s) : Abs (stepSt s b) := by
  obtain ⟨p, Z, o⟩ := s
  obtain ⟨hp, hZ⟩ := h
  simp only at hp hZ; subst hp; subst hZ
  have hz : zo 0 = false := by decide
  unfold stepSt Abs cstep Tie xbit St.q
  cases b <;> cases o <;> simp [hz]

/-- For a function of the pair, averaging over `b` is averaging over the parity `x` of `X`. -/
theorem avg_xbit (s : St) (f : ℕ × ℤ → ℝ) :
    f (stepSt s false).q + f (stepSt s true).q = f (cstep s.q false) + f (cstep s.q true) := by
  unfold stepSt St.q xbit
  cases (s.o && zo s.Z) <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] <;> ring

/-! ## The chain follows the trajectories -/

/-- The parity as a bit. -/
def bit (x : ℤ) : Bool := decide (par x = 1)

theorem par_eq_toNat (x : ℤ) : par x = (bit x).toNat := by
  unfold bit; have := par_le x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h]

theorem bit_add (X Z : ℤ) : bit (X + Z) = xor (bit X) (zo Z) := by
  unfold bit zo par
  have h1 := Int.emod_two_eq_zero_or_one X
  have h2 := Int.emod_two_eq_zero_or_one Z
  have : (X + Z) % 2 = (X % 2 + Z % 2) % 2 := Int.add_emod _ _ _
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, this]

theorem bit_pow_mul_add (X Z : ℤ) (p : ℕ) : bit (3 ^ p * X + Z) = xor (bit X) (zo Z) := by
  rw [← bit_add]; unfold bit; rw [par_pow_mul_add]

/-- **One step on the trajectories** (no tie): if `Y = 3^p X + Z` then `T Y = 3^p' T X + Z'` and the exponents move
by the parities. -/
theorem cstep_spec (p : ℕ) (Z X : ℤ) (hn : ¬ Tie p Z (bit X)) :
    T (3 ^ p * X + Z) = 3 ^ (cstep (p, Z) (bit X)).1 * T X + (cstep (p, Z) (bit X)).2 ∧
      p + par (3 ^ p * X + Z) = (cstep (p, Z) (bit X)).1 + par X := by
  have hy := bit_pow_mul_add X Z p
  set x := bit X with hxd
  set y := xor x (zo Z) with hyd
  have hpx : par X = x.toNat := par_eq_toNat X
  have hpy : par (3 ^ p * X + Z) = y.toNat := by rw [par_eq_toNat, hy]
  have hp' : y.toNat + p = (p + y.toNat - x.toNat) + x.toNat := by
    unfold Tie at hn
    cases hx : x <;> cases hz : zo Z <;> simp_all <;> omega
  have key := pair_step X Z p (p + y.toNat - x.toNat) x.toNat y.toNat hpx hpy hp'
  simp only [cstep, hn, ite_false, ← hyd]
  refine ⟨?_, by rw [hpy, hpx]; omega⟩
  have : (3 ^ y.toNat * Z + y.toNat - 3 ^ (p + y.toNat - x.toNat) * x.toNat) / 2 =
      T (3 ^ p * X + Z) - 3 ^ (p + y.toNat - x.toNat) * T X := by
    rw [← key]; exact Int.mul_ediv_cancel_left _ two_ne_zero
  rw [this]; ring

/-- **The tie step**: if `Y = X + Z` with `X` odd and `Z` odd, then `T X = 3 T Y + (1 − 3Z)/2`. -/
theorem tie_spec (Z X : ℤ) (h : Tie 0 Z (bit X)) :
    T X = 3 ^ (cstep (0, Z) (bit X)).1 * T (X + Z) + (cstep (0, Z) (bit X)).2 ∧
      par X = (cstep (0, Z) (bit X)).1 + par (X + Z) := by
  obtain ⟨-, hx, hz⟩ := h
  have hpx : par X = 1 := by rw [par_eq_toNat, hx]; rfl
  have hY : bit (X + Z) = false := by rw [bit_add, hx, hz]; rfl
  have hpy : par (X + Z) = 0 := by rw [par_eq_toNat, hY]; rfl
  have hc : cstep (0, Z) (bit X) = (1, (1 - 3 * Z) / 2) := by
    simp only [cstep, Tie, hx, hz, and_self, ite_true]
  rw [hc]
  have key := pair_step (X + Z) (-Z) 0 1 0 1 hpy (by rw [pow_zero, one_mul, add_neg_cancel_right]; exact hpx) rfl
  rw [pow_zero, one_mul, add_neg_cancel_right] at key
  refine ⟨?_, by rw [hpx, hpy]⟩
  have : (1 - 3 * Z) / 2 = T X - 3 ^ 1 * T (X + Z) := by
    have e : 1 - 3 * Z = 2 * (T X - 3 ^ 1 * T (X + Z)) := by rw [key]; push_cast; ring
    rw [e]; exact Int.mul_ediv_cancel_left _ two_ne_zero
  rw [this]; ring

/-- The chain describes the trajectories `A` (first) and `B` (second) with odd counts `E₁`, `E₂`. -/
def Inv (s : St) (A B : ℤ) (E1 E2 : ℕ) : Prop :=
  (s.o = false → B = 3 ^ s.p * A + s.Z ∧ E2 = E1 + s.p) ∧ (s.o = true → A = 3 ^ s.p * B + s.Z ∧ E1 = E2 + s.p)

theorem inv_step (s : St) (A B : ℤ) (E1 E2 : ℕ) (h : Inv s A B E1 E2) :
    Inv (stepSt s (bit A)) (T A) (T B) (E1 + par A) (E2 + par B) := by
  unfold Inv at h ⊢
  obtain ⟨p, Z, o⟩ := s
  cases o
  · obtain ⟨hB, hE⟩ := h.1 rfl
    simp only at hB hE
    subst hB
    have hx : xbit ⟨p, Z, false⟩ (bit A) = bit A := by simp [xbit]
    by_cases ht : Tie p Z (bit A)
    · have ht' := ht
      obtain ⟨rfl, -, -⟩ := ht
      have := tie_spec Z A ht'
      simp only [pow_zero, one_mul] at hE hx ⊢
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · simp [stepSt, hx, ht'] at h
      · simp only [stepSt, hx, St.q]
        exact ⟨this.1, by rw [this.2]; omega⟩
    · have := cstep_spec p Z A ht
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp only [stepSt, hx, St.q]
        exact ⟨this.1, by omega⟩
      · simp [stepSt, hx, ht] at h
  · obtain ⟨hA, hE⟩ := h.2 rfl
    simp only at hA hE
    subst hA
    have hx : xbit ⟨p, Z, true⟩ (bit (3 ^ p * B + Z)) = bit B := by
      simp only [xbit, Bool.true_and, bit_pow_mul_add]; cases bit B <;> cases zo Z <;> rfl
    by_cases ht : Tie p Z (bit B)
    · have ht' := ht
      obtain ⟨rfl, -, -⟩ := ht
      have := tie_spec Z B ht'
      simp only [pow_zero, one_mul] at hE hx ⊢
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp only [stepSt, hx, St.q]
        exact ⟨this.1, by rw [this.2]; omega⟩
      · simp [stepSt, hx, ht'] at h
    · have := cstep_spec p Z B ht
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · simp [stepSt, hx, ht] at h
      · simp only [stepSt, hx, St.q]
        exact ⟨this.1, by omega⟩

theorem abs_iff_inv (s : St) (A B : ℤ) (E1 E2 : ℕ) (h : Inv s A B E1 E2) :
    Abs s ↔ (A = B ∧ E1 = E2) := by
  unfold Inv at h
  obtain ⟨p, Z, o⟩ := s
  unfold Abs
  cases o
  · obtain ⟨hB, hE⟩ := h.1 rfl
    simp only at hB hE ⊢
    constructor
    · rintro ⟨rfl, rfl⟩; simp [hB, hE]
    · rintro ⟨rfl, rfl⟩
      have : p = 0 := by omega
      subst this; simp at hB; omega
  · obtain ⟨hA, hE⟩ := h.2 rfl
    simp only at hA hE ⊢
    constructor
    · rintro ⟨rfl, rfl⟩; simp [hA, hE]
    · rintro ⟨rfl, rfl⟩
      have : p = 0 := by omega
      subst this; simp at hA; omega

/-- The chain along the trajectory of `x` (the first original trajectory). -/
def trk : ℕ → St → ℤ → St
  | 0, s, _ => s
  | k + 1, s, x => trk k (stepSt s (bit x)) (T x)

theorem runF_pv : ∀ (k : ℕ) (s : St) (x : ℤ), runF stepSt k s (pv k x) = trk k s x := by
  intro k
  induction k with
  | zero => intro s x; rfl
  | succ k ih =>
    intro s x
    simp only [runF, pv, Fin.cons_zero, Fin.tail_cons, trk]
    exact ih _ _

theorem trk_succ' : ∀ (k : ℕ) (s : St) (x : ℤ), trk (k + 1) s x = stepSt (trk k s x) (bit (Tn k x)) := by
  intro k
  induction k with
  | zero => intro s x; rfl
  | succ k ih => intro s x; rw [trk, ih]; rfl

theorem inv_trk : ∀ (k : ℕ) (s : St) (A B : ℤ) (E1 E2 : ℕ), Inv s A B E1 E2 →
    Inv (trk k s A) (Tn k A) (Tn k B) (E1 + un k A) (E2 + un k B) := by
  intro k
  induction k with
  | zero => intro s A B E1 E2 h; simpa [trk, Tn, un] using h
  | succ k ih =>
    intro s A B E1 E2 h
    have := ih _ _ _ _ _ (inv_step s A B E1 E2 h)
    simp only [trk, Tn, un]
    rwa [show E1 + (par A + un k (T A)) = E1 + par A + un k (T A) by ring,
      show E2 + (par B + un k (T B)) = E2 + par B + un k (T B) by ring]

theorem abs_trk_mono (s : St) (x : ℤ) : ∀ j t, Abs (trk t s x) → Abs (trk (t + j) s x) := by
  intro j
  induction j with
  | zero => intro t h; exact h
  | succ j ih => intro t h; rw [← add_assoc, trk_succ']; exact abs_closed _ _ (ih t h)

/-- **Meeting is absorption.** -/
theorem meet_iff (n p : ℕ) (z h : ℤ) :
    (∃ t ≤ n, Tn t h = Tn t (3 ^ p * h + z) ∧ un t h = p + un t (3 ^ p * h + z)) ↔
      Abs (trk n ⟨p, z, false⟩ h) := by
  have h0 : Inv ⟨p, z, false⟩ h (3 ^ p * h + z) 0 p := by
    unfold Inv; simp
  have key : ∀ t, Abs (trk t ⟨p, z, false⟩ h) ↔
      (Tn t h = Tn t (3 ^ p * h + z) ∧ un t h = p + un t (3 ^ p * h + z)) := by
    intro t
    have := abs_iff_inv _ _ _ _ _ (inv_trk t _ _ _ _ _ h0)
    rw [this, zero_add]
  constructor
  · rintro ⟨t, ht, hm⟩
    have := abs_trk_mono _ _ (n - t) t ((key t).mpr hm)
    rwa [Nat.add_sub_cancel' ht] at this
  · intro hA; exact ⟨n, le_rfl, (key n).mp hA⟩

/-- **The count of residues that have not met** is `2^n` times the chain's probability of not being absorbed. -/
theorem count_alive (n p : ℕ) (z : ℤ) :
    ((univ.filter fun h : Fin (2 ^ n) => ¬ Abs (trk n ⟨p, z, false⟩ ((h : ℕ) : ℤ))).card : ℝ) =
      2 ^ n * Ex stepSt n (alive (A := Abs)) ⟨p, z, false⟩ := by
  rw [ex_sum, mul_div_cancel₀ _ (by positivity)]
  rw [← (pv_bij n).sum_comp (fun bs => alive (A := Abs) (runF stepSt n ⟨p, z, false⟩ bs))]
  simp only [runF_pv, alive]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]

end Collatz.Chain
