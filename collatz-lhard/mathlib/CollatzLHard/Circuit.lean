import CollatzLHard.Reduction

/-!
# Threshold circuits for the reduction

A small model of threshold circuits, enough to state that the reduction of `Reduction.ord_integer` has constant depth
and polynomial size.

* `Thr d s f`: the Boolean function `f` of the inputs `x : ι → Bool` is computed by a circuit of **linear threshold
  gates** `[θ ≤ Σ_j w_j y_j]` (integer weights and threshold) of depth at most `d` with at most `s` gates (counted as
  a formula: a gate used twice is counted twice, so `s` also bounds the number of wires between gates).  Inputs and
  constants have depth `0` and size `0`.
* `Thr.bit`: **every binary digit of `A + Σ_t [y_t] w_t` is a depth-2 threshold circuit with `2m + 3` gates**, where
  the `y_t` are `m` inputs or constants.  The first layer compares the sum of the weights reduced modulo `2^(k+1)`
  with the `2(m + 1)` multiples of `2^k`, and the top gate adds these comparisons with signs `±1`.
* `Thr.select`: six sums `X_i = (A_i + Σ_t [y_t] w_t) mod 2^(M+2)` with a common selected part; the output is the
  first `X_i` with exactly `M + 1` binary digits.  Every output digit is a threshold circuit of depth `6`.

Linear threshold gates with arbitrary integer weights are the gates of the class usually written `LT_d`; by
Goldmann, Håstad and Razborov (1992) polynomial-size depth-`d` circuits of such gates are simulated by
polynomial-size depth-`d + 1` circuits of majority gates, so constant depth and polynomial size in this model is
(nonuniform) TC⁰.  That step is cited, not formalized.
-/

namespace Collatz.Circuit

open Finset

variable {ι : Type}

/-- `Thr d s f`: `f` is computed by a circuit of linear threshold gates of depth at most `d` with at most `s` gates
(formula size). -/
inductive Thr : ℕ → ℕ → ((ι → Bool) → Bool) → Prop
  | var (i : ι) : Thr 0 0 (fun x => x i)
  | const (b : Bool) : Thr 0 0 (fun _ => b)
  | gate {d : ℕ} (cs : List (ℤ × ℕ × ((ι → Bool) → Bool))) (θ : ℤ) (h : ∀ c ∈ cs, Thr d c.2.1 c.2.2) :
      Thr (d + 1) (1 + (cs.map (·.2.1)).sum)
        (fun x => decide (θ ≤ (cs.map fun c => if c.2.2 x then c.1 else 0).sum))
  | mono {d d' s s' : ℕ} {f : (ι → Bool) → Bool} : Thr d s f → d ≤ d' → s ≤ s' → Thr d' s' f

/-- The value `Σ_t [y_t] w_t` of a list of weighted Boolean functions. -/
def val (ts : List (ℕ × ((ι → Bool) → Bool))) (x : ι → Bool) : ℕ := (ts.map fun t => if t.2 x then t.1 else 0).sum

theorem val_cons (t : ℕ × ((ι → Bool) → Bool)) (ts : List (ℕ × ((ι → Bool) → Bool))) (x : ι → Bool) :
    val (t :: ts) x = (if t.2 x then t.1 else 0) + val ts x := by simp [val]

/-! ## One comparison is one gate -/

theorem size_zero (ts : List (ℕ × ((ι → Bool) → Bool))) :
    ((ts.map fun t => ((t.1 : ℤ), (0 : ℕ), t.2)).map (·.2.1)).sum = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa using ih

theorem sum_val (ts : List (ℕ × ((ι → Bool) → Bool))) (x : ι → Bool) :
    ((ts.map fun t => ((t.1 : ℤ), (0 : ℕ), t.2)).map fun c => if c.2.2 x then c.1 else 0).sum = (val ts x : ℤ) := by
  induction ts with
  | nil => simp [val]
  | cons t ts ih =>
    rw [val_cons]; simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; split_ifs <;> simp

/-- `[θ ≤ Σ_t [y_t] w_t]` is one gate. -/
theorem Thr.ge_val (ts : List (ℕ × ((ι → Bool) → Bool))) (h0 : ∀ t ∈ ts, Thr 0 0 t.2) (θ : ℤ) :
    Thr 1 1 (fun x => decide (θ ≤ (val ts x : ℤ))) := by
  have g := Thr.gate (ts.map fun t => ((t.1 : ℤ), (0 : ℕ), t.2)) θ (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨t, ht, rfl⟩ := hc; exact h0 t ht)
  rw [size_zero] at g; simp only [sum_val] at g; exact g

/-! ## One binary digit of a selected sum -/

/-- The signed comparisons with the odd and even multiples telescope to the parity. -/
theorem tele (j : ℕ) : ∀ Q : ℕ,
    ((List.range Q).map fun q => (if 2 * q + 1 ≤ j then (1 : ℤ) else 0) + (if 2 * q + 2 ≤ j then -1 else 0)).sum =
      if j < 2 * Q then ((j % 2 : ℕ) : ℤ) else 0 := by
  intro Q
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> omega

theorem sum_flatMap_pair {α β M : Type} [AddCommMonoid M] (l : List α) (g1 g2 : α → β) (f : β → M) :
    ((l.flatMap fun a => [g1 a, g2 a]).map f).sum = (l.map fun a => f (g1 a) + f (g2 a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, add_assoc]

/-- The weights reduced modulo `m`. -/
def modw (m : ℕ) (ts : List (ℕ × ((ι → Bool) → Bool))) : List (ℕ × ((ι → Bool) → Bool)) :=
  ts.map fun t => (t.1 % m, t.2)

theorem val_modw_lt (m : ℕ) (hm : 0 < m) (ts : List (ℕ × ((ι → Bool) → Bool))) (x : ι → Bool) :
    val (modw m ts) x + m ≤ (ts.length + 1) * m := by
  induction ts with
  | nil => simp [val, modw]
  | cons t ts ih =>
    rw [modw, List.map_cons, val_cons, List.length_cons]
    rw [modw] at ih
    have := Nat.mod_lt t.1 hm
    have e : (ts.length + 1 + 1) * m = (ts.length + 1) * m + m := by ring
    dsimp only
    split_ifs <;> omega

theorem val_modw_mod (m : ℕ) (ts : List (ℕ × ((ι → Bool) → Bool))) (x : ι → Bool) :
    val (modw m ts) x % m = val ts x % m := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [modw, List.map_cons, val_cons, val_cons]
    rw [modw] at ih
    rw [Nat.add_mod, ih, ← Nat.add_mod]
    split_ifs
    · simp only []; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · rfl

/-- **One binary digit of `A + Σ_t [y_t] w_t` is a depth-2 threshold circuit with `2m + 3` gates.** -/
theorem Thr.bit (ts : List (ℕ × ((ι → Bool) → Bool))) (h0 : ∀ t ∈ ts, Thr 0 0 t.2) (A k : ℕ) :
    Thr 2 (2 * ts.length + 3) (fun x => (A + val ts x).testBit k) := by
  set P := 2 ^ k with hP
  have hP0 : 0 < P := by positivity
  set ts' := modw (2 * P) ts with hts'
  have h0' : ∀ t ∈ ts', Thr 0 0 t.2 := by
    intro t ht; simp only [hts', modw, List.mem_map] at ht; obtain ⟨t', ht', rfl⟩ := ht; exact h0 t' ht'
  set A' := A % (2 * P) with hA'
  set Q := ts.length + 1 with hQ
  -- the first layer
  let gp : ℕ → (ι → Bool) → Bool := fun q x => decide ((((2 * q + 1) * P : ℕ) : ℤ) - A' ≤ (val ts' x : ℤ))
  let gm : ℕ → (ι → Bool) → Bool := fun q x => decide ((((2 * q + 2) * P : ℕ) : ℤ) - A' ≤ (val ts' x : ℤ))
  have g := Thr.gate ((List.range Q).flatMap fun q => [((1 : ℤ), 1, gp q), ((-1 : ℤ), 1, gm q)]) 1 (by
    intro c hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨q, -, rfl | rfl⟩ := hc
    · exact Thr.ge_val ts' h0' _
    · exact Thr.ge_val ts' h0' _)
  rw [sum_flatMap_pair] at g
  simp only [sum_flatMap_pair] at g
  have hsz : ((List.range Q).map fun _ : ℕ => 1 + 1).sum = 2 * Q := by simp [Nat.mul_comm]
  rw [hsz] at g
  refine Thr.mono (f := fun x => (A + val ts x).testBit k) ?_ le_rfl (by omega : 1 + 2 * Q ≤ 2 * ts.length + 3)
  convert g using 1
  funext x
  -- the value of the top gate
  set j := (A' + val ts' x) / P with hj
  have hlt : A' + val ts' x < Q * (2 * P) := by
    have h1 := val_modw_lt (2 * P) (by positivity) ts x
    have h2 : A' < 2 * P := Nat.mod_lt _ (by positivity)
    rw [← hts'] at h1; rw [hQ]; omega
  have hj2 : j < 2 * Q := by
    rw [hj, Nat.div_lt_iff_lt_mul hP0]
    calc A' + val ts' x < Q * (2 * P) := hlt
      _ = 2 * Q * P := by ring
  have hgp : ∀ q, gp q x = decide (2 * q + 1 ≤ j) := by
    intro q; simp only [gp, hj, Nat.le_div_iff_mul_le hP0]
    congr 1; apply propext; constructor <;> intro h <;> omega
  have hgm : ∀ q, gm q x = decide (2 * q + 2 ≤ j) := by
    intro q; simp only [gm, hj, Nat.le_div_iff_mul_le hP0]
    congr 1; apply propext; constructor <;> intro h <;> omega
  have hsum : ((List.range Q).map fun q => (if gp q x = true then (1 : ℤ) else 0) + (if gm q x = true then -1 else 0)).sum =
      ((j % 2 : ℕ) : ℤ) := by
    have := tele j Q
    simp only [hj2, ite_true] at this
    rw [← this]; congr 1; apply List.map_congr_left; intro q _
    simp only [hgp, hgm, decide_eq_true_eq]
  rw [hsum]
  -- the digit
  have hmod' : A + val ts x ≡ A' + val ts' x [MOD 2 * P] :=
    Nat.ModEq.add (Nat.mod_modEq A _).symm (by rw [hts']; exact (val_modw_mod _ ts x).symm)
  have hmod : (A + val ts x) % (P * 2) = (A' + val ts' x) % (P * 2) := by
    rw [Nat.mul_comm P 2]; exact hmod'
  have hbit : (A + val ts x) / P % 2 = j % 2 := by
    rw [hj, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, hmod]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← hP, hbit]
  have := Nat.mod_lt j (by norm_num : 0 < 2)
  congr 1; apply propext; constructor <;> intro h <;> omega

/-! ## Gates over six circuits -/

theorem sum_finRange6 {M : Type} [AddCommMonoid M] (f : Fin 6 → M) : ((List.finRange 6).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- A gate over six circuits of the same depth and size. -/
theorem Thr.gate6 {d s : ℕ} (w : Fin 6 → ℤ) (g : Fin 6 → (ι → Bool) → Bool) (θ : ℤ) (h : ∀ i, Thr d s (g i)) :
    Thr (d + 1) (1 + 6 * s) (fun x => decide (θ ≤ ∑ i, if g i x then w i else 0)) := by
  have G := Thr.gate ((List.finRange 6).map fun i => (w i, s, g i)) θ (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨i, -, rfl⟩ := hc; exact h i)
  simp only [List.map_map, Function.comp_def, sum_finRange6] at G
  simpa using G

/-- The weights of "candidate `i` is good and no earlier one is". -/
def firstW (i i' : Fin 6) : ℤ := if i' < i then -1 else if i' = i then 1 else 0

theorem first_iff (b : Fin 6 → Bool) (i : Fin 6) :
    (1 ≤ ∑ i', if b i' then firstW i i' else 0) ↔ b i = true ∧ ∀ i' < i, b i' = false := by
  constructor
  · intro h
    have hi : b i = true := by
      by_contra hb
      have : ∑ i', (if b i' then firstW i i' else 0) ≤ ∑ _i' : Fin 6, (0 : ℤ) := by
        apply Finset.sum_le_sum; intro i' _
        unfold firstW; split_ifs <;> simp_all
      simp at this; omega
    refine ⟨hi, fun i0 h0 => ?_⟩
    by_contra hb
    have hb' : b i0 = true := by simpa using hb
    have : ∑ i', (if b i' then firstW i i' else 0) ≤
        ∑ i' : Fin 6, ((if i' = i then (1 : ℤ) else 0) + (if i' = i0 then -1 else 0)) := by
      apply Finset.sum_le_sum; intro i' _
      unfold firstW
      by_cases e1 : i' = i
      · subst e1; have : i' ≠ i0 := ne_of_gt h0; simp [this, hi]
      · by_cases e2 : i' = i0
        · subst e2; simp [hb', h0, e1]
        · simp only [e1, e2, ite_false, add_zero]; split_ifs <;> simp
    rw [Finset.sum_add_distrib] at this
    simp at this; omega
  · rintro ⟨hi, hlt⟩
    have : ∑ i' : Fin 6, (if i' = i then (1 : ℤ) else 0) ≤ ∑ i', (if b i' then firstW i i' else 0) := by
      apply Finset.sum_le_sum; intro i' _
      unfold firstW
      by_cases e1 : i' = i
      · subst e1; simp [hi]
      · by_cases e2 : i' < i
        · simp [hlt i' e2, e1]
        · simp only [e1, e2, ite_false]; split_ifs <;> simp
    simpa using this

theorem any_iff (b : Fin 6 → Bool) : (1 ≤ ∑ i, if b i then (1 : ℤ) else 0) ↔ ∃ i, b i = true := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : ∑ i, (if b i then (1 : ℤ) else 0) = 0 := Finset.sum_eq_zero fun i _ => by simp [hne i]
    omega
  · rintro ⟨i, hi⟩
    have : (if b i then (1 : ℤ) else 0) ≤ ∑ i, if b i then (1 : ℤ) else 0 :=
      Finset.single_le_sum (f := fun i => if b i then (1 : ℤ) else 0) (fun i _ => by split_ifs <;> simp)
        (Finset.mem_univ i)
    simpa [hi] using this

/-! ## The number written by a list of output bits -/

/-- The number with binary digits `f 0, …, f (N − 1)`. -/
def ofBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | N + 1 => ofBits f N + if f N then 2 ^ N else 0

theorem ofBits_eq (f : ℕ → Bool) (X : ℕ) : ∀ N, (∀ j < N, f j = X.testBit j) → ofBits f N = X % 2 ^ N
  | 0, _ => by simp [ofBits, Nat.mod_one]
  | N + 1, h => by
    rw [ofBits, ofBits_eq f X N (fun j hj => h j (by omega)), h N (by omega), Nat.mod_pow_succ,
      ← Nat.toNat_testBit]
    cases X.testBit N <;> simp

/-! ## Selecting the candidate of the right length -/

theorem range_iff (M r : ℕ) (hr : r < 2 ^ (M + 2)) :
    (2 ^ M ≤ r ∧ r < 2 ^ (M + 1)) ↔ (r.testBit M = true ∧ r.testBit (M + 1) = false) := by
  set P := 2 ^ M with hP
  have hP0 : 0 < P := by positivity
  have e1 : 2 ^ (M + 1) = P * 2 := by rw [hP]; ring
  have e2 : 2 ^ (M + 2) = 4 * P := by rw [hP]; ring
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, ← hP, e1, ← Nat.div_div_eq_div_mul]
  have ha : r / P < 4 := by rw [Nat.div_lt_iff_lt_mul hP0]; omega
  have h1 : P ≤ r ↔ 1 ≤ r / P := by rw [Nat.le_div_iff_mul_le hP0]; omega
  have h2 : r < P * 2 ↔ r / P < 2 := by rw [Nat.div_lt_iff_lt_mul hP0]; omega
  rw [h1, h2]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  generalize r / P = a at ha ⊢
  omega

/-- The circuit sizes of `Thr.select`, for `m` weighted inputs. -/
def selectSize (m : ℕ) : ℕ := 1 + 6 * (1 + (1 + 6 * (1 + 6 * (2 * m + 3))) + (1 + 6 * (2 * m + 3)))

/-- **Selecting among six sums.**  Let `X_i = (A_i + Σ_t [y_t] w_t) mod 2^(M+2)` for six constants `A_i`.  There are
`M + 1` output bits, each a threshold circuit of depth `6` and size `selectSize m`, such that on every input for which
some `X_i` has exactly `M + 1` binary digits, the output bits spell one such `X_i`. -/
theorem Thr.select (ts : List (ℕ × ((ι → Bool) → Bool))) (h0 : ∀ t ∈ ts, Thr 0 0 t.2) (A : Fin 6 → ℕ) (M : ℕ) :
    ∃ out : ℕ → (ι → Bool) → Bool, (∀ j, Thr 6 (selectSize ts.length) (out j)) ∧
      ∀ x, (∃ i, 2 ^ M ≤ (A i + val ts x) % 2 ^ (M + 2) ∧ (A i + val ts x) % 2 ^ (M + 2) < 2 ^ (M + 1)) →
        ∃ i, 2 ^ M ≤ (A i + val ts x) % 2 ^ (M + 2) ∧ (A i + val ts x) % 2 ^ (M + 2) < 2 ^ (M + 1) ∧
          ofBits (fun j => out j x) (M + 1) = (A i + val ts x) % 2 ^ (M + 2) := by
  set s2 := 2 * ts.length + 3 with hs2
  -- digits, the test, the first good candidate
  let bit : Fin 6 → ℕ → (ι → Bool) → Bool := fun i j x => (A i + val ts x).testBit j
  have hbit : ∀ i j, Thr 2 s2 (bit i j) := fun i j => Thr.bit ts h0 (A i) j
  let good : Fin 6 → (ι → Bool) → Bool := fun i x =>
    decide ((1 : ℤ) ≤ ([((1 : ℤ), s2, bit i M), ((-1 : ℤ), s2, bit i (M + 1))].map
      fun c => if c.2.2 x then c.1 else 0).sum)
  have hgood : ∀ i, Thr 3 (1 + 6 * s2) (good i) := by
    intro i
    have g := Thr.gate [((1 : ℤ), s2, bit i M), ((-1 : ℤ), s2, bit i (M + 1))] 1 (by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hbit i M
      · exact hbit i (M + 1))
    exact Thr.mono g le_rfl (by simp; omega)
  have hgood_iff : ∀ i x, good i x = true ↔
      (2 ^ M ≤ (A i + val ts x) % 2 ^ (M + 2) ∧ (A i + val ts x) % 2 ^ (M + 2) < 2 ^ (M + 1)) := by
    intro i x
    rw [range_iff M _ (Nat.mod_lt _ (by positivity))]
    simp only [Nat.testBit_mod_two_pow, good, bit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      decide_eq_true_eq]
    have e1 : M < M + 2 := by omega
    have e2 : M + 1 < M + 2 := by omega
    simp only [e1, e2, decide_true, Bool.true_and]
    cases (A i + val ts x).testBit M <;> cases (A i + val ts x).testBit (M + 1) <;> simp
  let first : Fin 6 → (ι → Bool) → Bool := fun i x =>
    decide ((1 : ℤ) ≤ ∑ i', if good i' x then firstW i i' else 0)
  have hfirst : ∀ i, Thr 4 (1 + 6 * (1 + 6 * s2)) (first i) := fun i => Thr.gate6 (firstW i) good 1 hgood
  have hfirst_iff : ∀ i x, first i x = true ↔ (good i x = true ∧ ∀ i' < i, good i' x = false) := by
    intro i x; simp only [first, decide_eq_true_eq]; exact first_iff (fun i' => good i' x) i
  let and2 : Fin 6 → ℕ → (ι → Bool) → Bool := fun i j x =>
    decide ((2 : ℤ) ≤ ([((1 : ℤ), 1 + 6 * (1 + 6 * s2), first i), ((1 : ℤ), 1 + 6 * s2, bit i j)].map
      fun c => if c.2.2 x then c.1 else 0).sum)
  have hand : ∀ i j, Thr 5 (1 + (1 + 6 * (1 + 6 * s2)) + (1 + 6 * s2)) (and2 i j) := by
    intro i j
    have g := Thr.gate (d := 4) [((1 : ℤ), 1 + 6 * (1 + 6 * s2), first i), ((1 : ℤ), 1 + 6 * s2, bit i j)] 2 (by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hfirst i
      · exact Thr.mono (hbit i j) (by omega) (by dsimp only; omega))
    exact Thr.mono g le_rfl (by simp; omega)
  have hand_iff : ∀ i j x, and2 i j x = true ↔ (first i x = true ∧ bit i j x = true) := by
    intro i j x
    simp only [and2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_eq_true_eq]
    cases first i x <;> cases bit i j x <;> simp
  refine ⟨fun j x => decide ((1 : ℤ) ≤ ∑ i, if and2 i j x then (1 : ℤ) else 0), fun j => ?_, fun x hx => ?_⟩
  · have := Thr.gate6 (fun _ => (1 : ℤ)) (fun i => and2 i j) 1 (fun i => hand i j)
    exact Thr.mono this le_rfl (by simp only [selectSize, hs2]; omega)
  · -- the first good candidate
    have hex : ∃ m : ℕ, ∃ h : m < 6, good ⟨m, h⟩ x = true := by
      obtain ⟨i, hi⟩ := hx
      exact ⟨i.1, i.2, (hgood_iff i x).mpr hi⟩
    classical
    obtain ⟨hm, hg⟩ := Nat.find_spec hex
    set i0 : Fin 6 := ⟨Nat.find hex, hm⟩ with hi0
    have hmin : ∀ i' < i0, good i' x = false := by
      intro i' hi'
      by_contra hne
      have : good i' x = true := by simpa using hne
      exact Nat.find_min hex (show i'.1 < Nat.find hex from hi') ⟨i'.2, this⟩
    have hf0 : first i0 x = true := (hfirst_iff i0 x).mpr ⟨hg, hmin⟩
    have hfu : ∀ i, first i x = true → i = i0 := by
      intro i hi
      obtain ⟨h1, h2⟩ := (hfirst_iff i x).mp hi
      rcases lt_trichotomy i i0 with h | h | h
      · rw [hmin i h] at h1; exact absurd h1 (by simp)
      · exact h
      · rw [h2 i0 h] at hg; exact absurd hg (by simp)
    obtain ⟨hr1, hr2⟩ := (hgood_iff i0 x).mp hg
    refine ⟨i0, hr1, hr2, ?_⟩
    have hout : ∀ j, decide ((1 : ℤ) ≤ ∑ i, if and2 i j x then (1 : ℤ) else 0) = bit i0 j x := by
      intro j
      rw [Bool.eq_iff_iff, decide_eq_true_eq, any_iff (fun i => and2 i j x)]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨h1, h2⟩ := (hand_iff i j x).mp hi
        rw [← hfu i h1]; exact h2
      · intro h; exact ⟨i0, (hand_iff i0 j x).mpr ⟨hf0, h⟩⟩
    rw [ofBits_eq (fun j => decide ((1 : ℤ) ≤ ∑ i, if and2 i j x then (1 : ℤ) else 0)) ((A i0 + val ts x) % 2 ^ (M + 2))
      (M + 1) (fun j hj => by
        rw [hout j, Nat.testBit_mod_two_pow]
        simp [bit, show j < M + 2 by omega])]
    exact Nat.mod_eq_of_lt hr2

end Collatz.Circuit
