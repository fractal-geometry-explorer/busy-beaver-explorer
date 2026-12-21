import EpochB

/-!
# Every epoch up to width 31,814,570,200 (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

`run318`: 305 block steps, checked by the kernel, take the flip of width 13 to the flip of width 318, where the end
is the 3-word counter (it stays one from now on).  `gstep`: from any flip with a 3-word counter at the end,
`Z0 = 40,722,649,898` block digits in front of it, and a number short enough (`Gd`), the block step goes through
and gives a flip of the same kind, as long as the number has room to be cleaned up (`w ≤ Wmax`).
**`no_halt_bound`**: the machine reaches the E→A flip of every width up to 31,814,570,200 without halting.
Kernel only.
-/

namespace H154101

open TM

set_option maxRecDepth 100000 in
theorem run318 : runB 305 s13 = some ⟨318, 200,
    105480841280044942340494899070101338992726149252180383701088474460356529668179780248047510466000,
    40722649698, 3, 7,
    46880373902242196595775510697822817330100510778746837200483766426825124296416013068684349842694⟩ := by
  decide +kernel

/-! ## The clean-up ends within n + 10 steps -/

theorem T3_le (u : Nat) : T3 u ≤ u / 3 + 4 := by unfold T3; split <;> omega

theorem dc_le (u : Nat) : dc u ≤ 2 := by unfold dc; split <;> (try split) <;> omega

theorem small_term : ∀ u, u < 7 → (fate 10 u = 0 ∨ fate 10 u = 5) ∧ stp 10 u ≤ 10 ∧ ccnt 10 u ≤ 20 := by decide

theorem clean_term : ∀ n u, u < 3 ^ n + 6 →
    (fate (n + 10) u = 0 ∨ fate (n + 10) u = 5) ∧ stp (n + 10) u ≤ n + 10 ∧ ccnt (n + 10) u ≤ 2 * (n + 10)
  | 0, u, h => by simpa using small_term u (by simpa using h)
  | n + 1, u, h => by
    by_cases h05 : u = 0 ∨ u = 5
    · have e1 : fate (n + 1 + 10) u = u := by
        rw [show n + 1 + 10 = (n + 10) + 1 by omega]; simp only [fate, h05, ↓reduceIte]
      have e2 : stp (n + 1 + 10) u = 0 := by
        rw [show n + 1 + 10 = (n + 10) + 1 by omega]; simp only [stp, h05, ↓reduceIte]
      have e3 : ccnt (n + 1 + 10) u = 0 := by
        rw [show n + 1 + 10 = (n + 10) + 1 by omega]; simp only [ccnt, h05, ↓reduceIte]
      rw [e1, e2, e3]; omega
    · have hT : T3 u < 3 ^ n + 6 := by
        have := T3_le u; rw [Nat.pow_succ] at h; omega
      obtain ⟨h1, h2, h3⟩ := clean_term n (T3 u) hT
      have e1 : fate (n + 1 + 10) u = fate (n + 10) (T3 u) := by
        rw [show n + 1 + 10 = (n + 10) + 1 by omega]; simp only [fate, h05, ↓reduceIte]
      have e2 : stp (n + 1 + 10) u = 1 + stp (n + 10) (T3 u) := by
        rw [show n + 1 + 10 = (n + 10) + 1 by omega]; simp only [stp, h05, ↓reduceIte]
      have e3 : ccnt (n + 1 + 10) u = dc u + ccnt (n + 10) (T3 u) := by
        rw [show n + 1 + 10 = (n + 10) + 1 by omega]; simp only [ccnt, h05, ↓reduceIte]
      have := dc_le u
      rw [e1, e2, e3]; omega

/-! ## Digits of the next number -/

theorem ndig_ge (x : Nat) : ∀ f n, n ≤ ndig x f n
  | 0, n => Nat.le_refl _
  | f + 1, n => by
    unfold ndig; split
    · omega
    · have := ndig_ge x f (n + 1); omega

theorem ndig_spec (x : Nat) : ∀ f n, x < 3 ^ (n + f) → x < 3 ^ ndig x f n
  | 0, n, h => h
  | f + 1, n, h => by
    unfold ndig; split
    · assumption
    · exact ndig_spec x f (n + 1) (by rw [show n + 1 + f = n + (f + 1) by omega]; exact h)

theorem ndig_le (x N : Nat) (hN : x < 3 ^ N) : ∀ f n, n ≤ N → ndig x f n ≤ N
  | 0, n, h => h
  | f + 1, n, h => by
    unfold ndig; split
    · exact h
    · rename_i hx
      have : n ≠ N := fun e => hx (e ▸ hN)
      exact ndig_le x N hN f (n + 1) (by omega)

theorem lt_three_pow (x : Nat) : x < 3 ^ (2 + x) :=
  Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3)) (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## Bounds on the counts -/

theorem tab_shape : ∀ r, r < 54 →
    (tAA.getD r (0, 0, 0, 0)).2.1 = 0 ∧ (tAA.getD r (0, 0, 0, 0)).1 + (tAA.getD r (0, 0, 0, 0)).2.2.1 ≤ 40 ∧
    (tAE.getD r (0, 0, 0, 0)).2.1 = 16 ∧ (tAE.getD r (0, 0, 0, 0)).2.2.2 ≤ 300 ∧
    (tEA.getD r (0, 0, 0, 0)).1 = 0 ∧ (tEA.getD r (0, 0, 0, 0)).2.1 = 32 ∧ (tEA.getD r (0, 0, 0, 0)).2.2.1 ≤ 24 := by
  decide

theorem aAf_le (w : Nat) : aAf w ≤ 40 := by
  obtain ⟨h1, h2, -⟩ := tab_shape ((w - 13) % 54) (Nat.mod_lt _ (by decide))
  unfold aAf cF; rw [h1]; omega

theorem eAf_ge (w : Nat) : (3 * 2 ^ w - 300) / 81 * 16 ≤ eAf w := by
  obtain ⟨-, -, h1, h2, -⟩ := tab_shape ((w - 13) % 54) (Nat.mod_lt _ (by decide))
  unfold eAf cF; rw [h1]
  have : (3 * 2 ^ w - 300) / 81 ≤ (3 * 2 ^ w - (tAE.getD ((w - 13) % 54) (0, 0, 0, 0)).2.2.2) / 81 :=
    Nat.div_le_div_right (by omega)
  omega

theorem aEf_le (w : Nat) : aEf w + 40 < 81 * 2 ^ w := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := tab_shape ((w - 13) % 54) (Nat.mod_lt _ (by decide))
  unfold aEf cF; rw [h1, h2]
  have : (3 * 2 ^ w - (tEA.getD ((w - 13) % 54) (0, 0, 0, 0)).2.2.2) / 243 ≤ 3 * 2 ^ w / 243 :=
    Nat.div_le_div_right (by omega)
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  omega

/-- The digit bound of the number at width `w`. -/
def nb (w : Nat) : Nat := 16 * (w / 25 + 1) + 4

theorem two_pow_le (w : Nat) : 81 * 2 ^ w ≤ 3 ^ nb w := by
  have h1 : 2 ^ w ≤ 2 ^ (25 * (w / 25 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (25 * (w / 25 + 1)) ≤ 3 ^ (16 * (w / 25 + 1)) := by
    rw [Nat.pow_mul, Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  unfold nb; rw [Nat.pow_add]
  have : (3 : Nat) ^ 4 = 81 := rfl
  rw [this, Nat.mul_comm (3 ^ _) 81]; exact Nat.mul_le_mul_left _ (Nat.le_trans h1 h2)

/-! ## The generic step -/

def Z0 : Nat := 40722649898
def Wmax : Nat := 31814570199

/-- A flip with the 3-word counter at the end. -/
def Gd (s : FS) : Prop :=
  s.k = 3 ∧ s.i < 9 ∧ 5 ≤ s.m ∧ s.n + s.K = Z0 ∧ 2 ≤ s.n ∧ s.v + 40 < 3 ^ s.n ∧ s.n ≤ nb s.w ∧ 318 ≤ s.w

def arr3ok (i : Nat) : Bool :=
  match arrD 3 i with
  | some (S, c0, k', i', cf) => c0 ≤ 5 && k' == 3 && i' < 9 && 3 ≤ cf && S ≤ 29
  | none => false

theorem arr3_tab : ∀ i, i < 9 → arr3ok i = true := by decide

theorem clean_some (n K i m u : Nat) (hi : i < 9) (hm : 5 ≤ m) (hu : u < 3 ^ n + 6) (hK : n + 10 ≤ K) :
    ∃ used k1 i1 m1, clean n K 3 i m u (n + 10) = some (used, k1, i1, m1) ∧ k1 = 3 ∧ i1 < 9 ∧ 3 ≤ m1 ∧
      used ≤ 2 * (n + 10) + (n + K) + 29 := by
  obtain ⟨hf, hs, hc⟩ := clean_term n u hu
  unfold clean
  rcases hf with h0 | h5
  · rw [if_pos h0]; exact ⟨_, _, _, _, rfl, rfl, hi, by omega, by omega⟩
  · rw [if_neg (by omega), if_pos h5]
    have ht := arr3_tab i hi
    unfold arr3ok at ht
    split at ht
    · rename_i S c0 k' i' cf hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
      obtain ⟨⟨⟨⟨hc0, rfl⟩, hi'⟩, hcf⟩, hS⟩ := ht
      have ha : arrv 3 i m = some (S, 3, i', m - c0 + cf) := by
        unfold arrv; simp only [show (3 : Nat) ≠ 0 by decide, ↓reduceIte, hd, show c0 ≤ m by omega]
      rw [ha]; simp only
      rw [if_pos ⟨by decide, Or.inr ⟨Or.inl rfl, by simp only [Lk]; exact hi'⟩⟩]
      exact ⟨_, _, _, _, rfl, rfl, hi', by omega, by omega⟩
    · exact absurd ht (by decide)

theorem big318 : 3 * Z0 + 200 ≤ (3 * 2 ^ 318 - 300) / 81 * 16 := by decide

theorem gstep (s : FS) (hG : Gd s) (hW : s.w ≤ Wmax) : ∃ s', blockStep s = some s' ∧ Gd s' := by
  obtain ⟨hk, hi, hm, hZ, hn, hv, hnb, hw⟩ := hG
  have hnZ : 2 * nb s.w + 10 ≤ Z0 := by unfold nb Z0; unfold Wmax at hW; omega
  have hA := aAf_le s.w
  have hu : s.v + aAf s.w < 3 ^ s.n := by omega
  obtain ⟨hf, hs, -⟩ := clean_term s.n (s.v + aAf s.w) (by omega)
  obtain ⟨used, k1, i1, m1, hc, rfl, hi1, hm1, hU⟩ :=
    clean_some s.n s.K s.i s.m (s.v + aAf s.w) hi hm (by omega) (by omega)
  have hE : 3 * Z0 + 200 ≤ eAf s.w := by
    have h1 := eAf_ge s.w
    have h2 : 2 ^ 318 ≤ 2 ^ s.w := Nat.pow_le_pow_right (by decide) hw
    have h3 : (3 * 2 ^ 318 - 300) / 81 * 16 ≤ (3 * 2 ^ s.w - 300) / 81 * 16 :=
      Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
    have := big318; omega
  have hU' : used + 9 ≤ eAf s.w + eEf s.w := by unfold Z0 at hE hZ; omega
  have hN := two_pow_le s.w
  have hx := aEf_le s.w
  have hn1 : ndig (aEf s.w + 40) (aEf s.w + 40) 2 ≤ nb s.w :=
    ndig_le _ _ (by omega) _ _ (by unfold nb; omega)
  have hn2 : 2 ≤ ndig (aEf s.w + 40) (aEf s.w + 40) 2 := ndig_ge _ _ _
  have hn3 : aEf s.w + 40 < 3 ^ ndig (aEf s.w + 40) (aEf s.w + 40) 2 := ndig_spec _ _ _ (lt_three_pow _)
  have hnb' : nb s.w ≤ nb (s.w + 1) := by unfold nb; have := Nat.div_le_div_right (c := 25) (Nat.le_succ s.w); omega
  unfold blockStep
  simp only
  rw [if_pos ⟨by omega, hn, hu, by omega, Or.inr ⟨Or.inl hk, by rw [hk]; exact hi⟩⟩, hk, hc]
  simp only
  rw [if_pos (by omega)]
  have hvis : (visE (s.n + s.K) 3 i1 m1 (eAf s.w + eEf s.w - used)).1 = s.n + s.K := by simp [visE]
  rw [if_pos ⟨hn2, by omega, by rw [hvis]; omega⟩]
  refine ⟨_, rfl, ?_⟩
  refine ⟨by simp [visE], ?_, ?_, ?_, hn2, hn3, by simp only; omega, by simp only; omega⟩
  · simp only [visE, show (3 : Nat) ≠ 0 by decide, ↓reduceIte, Lk]; exact Nat.mod_lt _ (by decide)
  · simp only [visE, show (3 : Nat) ≠ 0 by decide, ↓reduceIte, Lk]
    have : 1 ≤ (eAf s.w + eEf s.w - used) / 9 := by omega
    omega
  · simp only; rw [hvis]; omega

/-! ## The bound -/

def s318 : FS := ⟨318, 200,
    105480841280044942340494899070101338992726149252180383701088474460356529668179780248047510466000,
    40722649698, 3, 7,
    46880373902242196595775510697822817330100510778746837200483766426825124296416013068684349842694⟩

theorem reach318 : Reaches init (Flip s318) := base13.trans (runB_sound 305 s13 s318 run318)

theorem G318 : Gd s318 := by unfold Gd s318 Z0 nb; decide

theorem reach_all : ∀ j, 318 + j ≤ Wmax + 1 → ∃ s : FS, s.w = 318 + j ∧ Gd s ∧ Reaches init (Flip s)
  | 0, _ => ⟨s318, rfl, G318, reach318⟩
  | j + 1, h => by
    obtain ⟨s, hw, hG, hR⟩ := reach_all j (by omega)
    obtain ⟨s', hs, hG'⟩ := gstep s hG (by omega)
    obtain ⟨-, hw', -⟩ := blockStep_sends s s' hs
    exact ⟨s', by omega, hG', hR.trans (blockStep_sound s s' hs)⟩

/-- **No halt before width 31,814,570,200.**  For every width `W` from 318 to 31,814,570,200 the machine,
started on a blank tape, reaches the E→A flip of width `W` (state A, L the counter `Lf W`); it has not halted
on the way.  The epoch of width `w` alone takes 6·2^w bounces. -/
theorem no_halt_bound (W : Nat) (h1 : 318 ≤ W) (h2 : W ≤ 31814570200) :
    ∃ s : FS, s.w = W ∧ Reaches init (Flip s) := by
  obtain ⟨s, hw, -, hR⟩ := reach_all (W - 318) (by unfold Wmax; omega)
  exact ⟨s, by omega, hR⟩

end H154101
