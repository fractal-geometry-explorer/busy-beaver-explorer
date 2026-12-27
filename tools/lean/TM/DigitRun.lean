import TM.Basic

/-!
# Sequences steered by their last digits, many terms at once

The sequences of the Doucette family: write `D = q^v (q a + ρ)` with `0 < ρ < q`; the next term is

    D + α a + c v ρ        (for a ≥ 2; small `a` may be special),

and a machine halts when `D` is a pure power of `q`.  A step reads the last `v + 1` digits only: `q^(v+1) b` more in
`D` are `(q^(v+1) + α) b` more in the next term.  So a run of terms is again of this kind (`Run`), runs compose
(`Run.comp`) and may be computed on a number cut off after enough digits (`Run.lift`).  `run t` halves: it uses up at
most `K 2^t` digits, with a few products of numbers of that length per level.  `far` puts such runs one after the other.
A million binary digits take about a second, `10^9` about a quarter of an hour.

While a run reads only digits below the first digit of `D` no term is a pure power of `q`, so nothing has to be tested.

The method is that of `tools/doucette/djump.py`, here with its proof.

`P k D` is any property that a step hands on, e.g. "the term `k` of this machine's sequence is `D`".  `time_ge`: a 1 in
cell `i` takes at least `i` steps from blank tape, which turns the size of a term into a number of steps.
-/

namespace TM.DigitRun

/-- What a step does to `P`. -/
structure Rule (q α : Nat) (c : Nat → Nat → Nat) (P : Nat → Nat → Prop) : Prop where
  hq : 2 ≤ q
  step : ∀ k v a ρ, 2 ≤ a → 0 < ρ → ρ < q → P k (q ^ v * (q * a + ρ)) →
    P (k + 1) (q ^ v * (q * a + ρ) + α * a + c v ρ)

/-- `j` terms that read the last `s` digits: from `n + q^s b` to `n' + M b` for every `b ≥ 2`. -/
def Run (q : Nat) (P : Nat → Nat → Prop) (s M j n n' : Nat) : Prop :=
  ∀ k b, 2 ≤ b → P k (n + q ^ s * b) → P (k + j) (n' + M * b)

variable {q α : Nat} {c : Nat → Nat → Nat} {P : Nat → Nat → Prop}

theorem Run.one (h : Rule q α c P) {v E : Nat} (hE : E % q ≠ 0) :
    Run q P (v + 1) (q ^ v * q + α) 1 (q ^ v * E) (q ^ v * E + α * (E / q) + c v (E % q)) := by
  intro k b hb hP
  have hq := h.hq
  have e : q ^ v * E + q ^ (v + 1) * b = q ^ v * (q * (E / q + b) + E % q) := by
    conv => lhs; rw [← Nat.div_add_mod E q]
    rw [Nat.pow_succ]; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  rw [e] at hP
  have := h.step k v (E / q + b) (E % q) (Nat.le_trans hb (Nat.le_add_left _ _)) (by omega) (Nat.mod_lt _ (by omega)) hP
  rw [← e] at this
  refine cast (congrArg _ ?_) this
  rw [Nat.pow_succ, Nat.mul_add, Nat.add_mul]; omega

theorem Run.zero (n : Nat) : Run q P 0 1 0 n n := by
  intro k b _ h; simpa using h

theorem Run.comp {s₁ s₂ M₁ M₂ j₁ j₂ n X Y : Nat} (hq : 0 < q) (hM : 0 < M₁) (h₁ : Run q P s₁ M₁ j₁ n X)
    (h₂ : Run q P s₂ M₂ j₂ X Y) : Run q P (s₁ + s₂) (M₂ * M₁) (j₁ + j₂) n Y := by
  intro k b hb hP
  have a := h₁ k (q ^ s₂ * b) (Nat.le_trans hb (Nat.le_mul_of_pos_left _ (Nat.pow_pos hq)))
    (by rw [← Nat.mul_assoc, ← Nat.pow_add]; exact hP)
  rw [Nat.mul_left_comm] at a
  have := h₂ _ (M₁ * b) (Nat.le_trans hb (Nat.le_mul_of_pos_left _ hM)) a
  rwa [← Nat.mul_assoc, Nat.add_assoc] at this

theorem Run.lift {s M j n n' h : Nat} (hs : s ≤ h) (h₁ : Run q P s M j n n') (d : Nat) :
    Run q P s M j (n + q ^ h * d) (n' + M * (q ^ (h - s) * d)) := by
  intro k b hb hP
  have := h₁ k (q ^ (h - s) * d + b) (by omega) (by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hs, ← Nat.add_assoc]; exact hP)
  rwa [Nat.mul_add, ← Nat.add_assoc] at this

/-! ## The computation -/

/-- Take out factors `q`, at most `f` of them: `(v, q^v, E)`. -/
def strip (q : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, v, Q, x => (v, Q, x)
  | f + 1, v, Q, x => if x % q = 0 then strip q f (v + 1) (Q * q) (x / q) else (v, Q, x)

theorem strip_spec (q : Nat) : ∀ f v Q x, Q = q ^ v →
    (strip q f v Q x).2.1 = q ^ (strip q f v Q x).1 ∧ (strip q f v Q x).2.1 * (strip q f v Q x).2.2 = Q * x
  | 0, v, Q, x, h => ⟨h, rfl⟩
  | f + 1, v, Q, x, h => by
    unfold strip
    split
    · next hx =>
      obtain ⟨a, b⟩ := strip_spec q f (v + 1) (Q * q) (x / q) (by rw [h, Nat.pow_succ])
      refine ⟨a, b.trans ?_⟩
      rw [Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)]
    · exact ⟨h, rfl⟩

/-- A run: digits read, factor, number of terms, end. -/
structure Res where
  s : Nat
  M : Nat
  j : Nat
  x : Nat

/-- Term by term, as long as at most `R` more digits are read. -/
@[specialize c] def leaf (q α : Nat) (c : Nat → Nat → Nat) : Nat → Nat → Res → Res
  | 0, _, r => r
  | f + 1, R, r =>
    let y := strip q R 0 1 r.x
    let ρ := y.2.2 % q
    if ρ = 0 ∨ R ≤ y.1 then r
    else leaf q α c f (R - (y.1 + 1))
      ⟨r.s + (y.1 + 1), (y.2.1 * q + α) * r.M, r.j + 1, r.x + α * (y.2.2 / q) + c y.1 ρ⟩

/-- `r` is a run from `n` that reads at most `h` digits. -/
def Ok (q : Nat) (P : Nat → Nat → Prop) (h n : Nat) (r : Res) : Prop := r.s ≤ h ∧ 0 < r.M ∧ Run q P r.s r.M r.j n r.x

theorem leaf_ok (h : Rule q α c P) {H n : Nat} : ∀ f R r, r.s + R ≤ H → Ok q P H n r → Ok q P H n (leaf q α c f R r)
  | 0, _, _, _, hr => hr
  | f + 1, R, r, hR, hr => by
    have hq := h.hq
    unfold leaf
    obtain ⟨h₁, h₂⟩ := strip_spec q R 0 1 r.x (by simp)
    generalize strip q R 0 1 r.x = y at h₁ h₂
    obtain ⟨v, Q, E⟩ := y
    simp only at h₁ h₂ ⊢
    subst h₁
    split
    · exact hr
    · next hn =>
      refine leaf_ok h f _ _ (by simp only; omega) ⟨by simp only; omega, ?_, ?_⟩
      · exact Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) _) hr.2.1
      · have := Run.one (v := v) (E := E) h (by omega)
        rw [h₂, Nat.one_mul] at this
        exact Run.comp (by omega) hr.2.1 hr.2.2 this

/-- `(n / q^h, n % q^h)`, by shifts when `q = 2`. -/
@[inline] def cut (q h n : Nat) : Nat × Nat :=
  if q = 2 then let d := n >>> h; (d, n - d <<< h) else let Q := q ^ h; let d := n / Q; (d, n - Q * d)

/-- `q^h n`. -/
@[inline] def shl (q h n : Nat) : Nat := if q = 2 then n <<< h else q ^ h * n

theorem cut_eq (q h n : Nat) : (cut q h n).2 + q ^ h * (cut q h n).1 = n := by
  unfold cut
  split
  · next e =>
    subst e
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ h)]
    have := Nat.mul_div_le n (2 ^ h); omega
  · have := Nat.mul_div_le n (q ^ h); simp only; omega

theorem shl_eq (q h n : Nat) : shl q h n = q ^ h * n := by
  unfold shl; split
  · next e => subst e; rw [Nat.shiftLeft_eq, Nat.mul_comm]
  · rfl

/-- Do `f` on the last `h` digits of `n` and put the rest back on. -/
@[inline] def low (q h : Nat) (f : Nat → Res) (n : Nat) : Res :=
  let y := cut q h n
  let r := f y.2
  ⟨r.s, r.M, r.j, r.x + r.M * shl q (h - r.s) y.1⟩

theorem low_ok {h : Nat} {f : Nat → Res} (hf : ∀ n, Ok q P h n (f n)) (n : Nat) : Ok q P h n (low q h f n) := by
  obtain ⟨a, b, d⟩ := hf (cut q h n).2
  refine ⟨a, b, ?_⟩
  have := Run.lift a d (cut q h n).1
  rw [cut_eq] at this
  simp only [low, shl_eq]
  exact this

/-- A run that reads at most `K 2^t` digits (nearly all of them). -/
@[specialize c] def run (q α : Nat) (c : Nat → Nat → Nat) (K : Nat) : Nat → Nat → Res
  | 0, n => leaf q α c K K ⟨0, 1, 0, n⟩
  | t + 1, n =>
    let a := low q (K * 2 ^ t) (run q α c K t) n
    let b := low q (K * 2 ^ t) (run q α c K t) a.x
    ⟨a.s + b.s, b.M * a.M, a.j + b.j, b.x⟩

theorem run_ok (h : Rule q α c P) (K : Nat) : ∀ t n, Ok q P (K * 2 ^ t) n (run q α c K t n)
  | 0, n => leaf_ok h _ _ _ (by simp) ⟨Nat.zero_le _, Nat.one_pos, Run.zero n⟩
  | t + 1, n => by
    have hq := h.hq
    obtain ⟨a₁, a₂, a₃⟩ := low_ok (run_ok h K t) n
    obtain ⟨b₁, b₂, b₃⟩ := low_ok (run_ok h K t) (low q (K * 2 ^ t) (run q α c K t) n).x
    refine ⟨?_, Nat.mul_pos b₂ a₂, Run.comp (by omega) a₂ a₃ b₃⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc]; simp only [run]; omega

/-- The size `(K', t)` of a run for a number of about `L` digits: at most `L - 1` digits `K' 2^t`, with `K' = K` if possible. -/
def pick (K L : Nat) : Nat → Nat × Nat
  | 0 => (min K (L - 1), 0)
  | t + 1 => if K * 2 ^ (t + 1) ≤ L - 1 then (K, t + 1) else pick K L t

/-- About the number of digits in base `q` of a number with `l + 1` binary digits. -/
def digits (q l : Nat) : Nat := if q = 2 then l else if q = 3 then l * 63 / 100 else l / q.log2.succ

/-- Runs one after the other, each as long as the present term allows, until a term has more than `E` binary digits
(at most `f` runs).  Any choice of the lengths would be right; a term too short for its run gives `none`. -/
@[specialize c] def far (q α : Nat) (c : Nat → Nat → Nat) (K E : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | f + 1, k, D =>
    let l := D.log2
    if E ≤ l then some (k, D)
    else
      let p := pick K (digits q l) 60
      let h := p.1 * 2 ^ p.2
      let y := cut q h D
      if y.1 < 2 then none
      else
        let r := run q α c p.1 p.2 y.2
        far q α c K E f (k + r.j) (r.x + r.M * shl q (h - r.s) y.1)

theorem far_sound (h : Rule q α c P) (K E : Nat) : ∀ f k D k' D', 0 < D → P k D → far q α c K E f k D = some (k', D') →
    P k' D' ∧ 2 ^ E ≤ D'
  | 0, _, _, _, _, _, _, e => by cases e
  | f + 1, k, D, k', D', hD, hP, e => by
    have hq := h.hq
    simp only [far] at e
    split at e
    · next hl => cases e; exact ⟨hP, (Nat.le_log2 (by omega)).1 hl⟩
    · split at e
      · cases e
      · next hy =>
        generalize pick K _ 60 = p at e hy
        obtain ⟨K', t⟩ := p
        obtain ⟨a, b, d⟩ := run_ok h K' t (cut q (K' * 2 ^ t) D).2
        have hb : 2 ≤ q ^ (K' * 2 ^ t - (run q α c K' t (cut q (K' * 2 ^ t) D).2).s) * (cut q (K' * 2 ^ t) D).1 :=
          Nat.le_trans (Nat.le_of_not_lt hy) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
        rw [shl_eq] at e
        refine far_sound h K E f _ _ k' D' (Nat.add_pos_right _ (Nat.mul_pos b (Nat.lt_of_lt_of_le (by omega) hb))) ?_ e
        refine d k _ hb ?_
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' a, cut_eq]
        exact hP

/-- From the term `k`, `D` a term that is not below `n` and has more than `E` binary digits is reached. -/
@[specialize c] def reach (q α : Nat) (c : Nat → Nat → Nat) (k D n E : Nat) : Bool :=
  match far q α c (if q = 2 then 40 else 28) E 1000 k D with
  | some (m, _) => decide (n ≤ m)
  | none => false

theorem reach_sound (h : Rule q α c P) {k D n E : Nat} (hD : 0 < D) (hP : P k D) (e : reach q α c k D n E = true) :
    ∃ m X, n ≤ m ∧ 2 ^ E ≤ X ∧ P m X := by
  unfold reach at e
  split at e
  · next m X hf => exact ⟨m, X, of_decide_eq_true e, (far_sound h _ _ _ _ _ _ _ hD hP hf).symm⟩
  · cases e

/-! ## From cells to steps -/

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- In `s` steps from a configuration blank beyond cell `e`, nothing is written beyond cell `e + s`. -/
theorem cell_lt {c' : Cfg Q} : ∀ {s : Nat} {c₀ : Cfg Q} {e : Nat}, steps δ s c₀ = some c' →
    (∀ i, e < i → c₀.l i = false ∧ c₀.r i = false) → ∀ i, e + s < i → c'.l i = false ∧ c'.r i = false
  | 0, c₀, e, h, hb, i, hi => by cases h; exact hb i hi
  | s + 1, c₀, e, h, hb, i, hi => by
    cases h₁ : step δ c₀ with
    | none => simp [steps, h₁] at h
    | some c₁ =>
      rw [steps_succ_of_step δ s h₁] at h
      refine cell_lt (e := e + 1) h (fun i hi => ?_) i (by omega)
      obtain ⟨i, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have a := hb (i + 1) (by omega)
      have b := hb (i + 2 + 1) (by omega)
      simp only [step] at h₁
      split at h₁
      · cases h₁
      · cases h₁; exact ⟨a.1, b.2⟩
      · cases h₁; exact ⟨b.1, a.2⟩

/-- A 1 in cell `i` on either side takes at least `i` steps from blank tape. -/
theorem time_ge {s i : Nat} {c' : Cfg Q} {p : Q} (h : steps δ s ⟨blank, blank, p⟩ = some c')
    (hi : c'.l i = true ∨ c'.r i = true) : i ≤ s := by
  apply Classical.byContradiction; intro hn
  have := cell_lt δ h (e := 0) (fun _ _ => ⟨rfl, rfl⟩) i (by omega)
  rw [this.1, this.2] at hi; simp at hi

/-- A run that has a 1 in cell `i` after some steps does not halt in the first `i` steps. -/
theorem runs_of_cell {t i : Nat} {c' : Cfg Q} {p : Q} (h : steps δ t ⟨blank, blank, p⟩ = some c')
    (hi : c'.l i = true ∨ c'.r i = true) (s : Nat) (hs : s ≤ i) : ∃ c'', steps δ s ⟨blank, blank, p⟩ = some c'' := by
  have := time_ge δ h hi
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
  exact steps_le δ h

theorem rep_ones (b : Nat) (T : Tape) : rep (b + 1) [true] T b = true := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

end TM.DigitRun
