import Orbit

/-!
# How long one rebuild takes: 1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE

The files up to `Orbit.lean` say that the machine gets from one V = 0 moment to the next, not how long it takes.  A
rebuild that copies the counter ends with V running down from its largest value, and every tick is
at least one step.  So from such a moment with n digits the machine runs for at least 2^n steps (`copy_lasts`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace H14216

open TM

local notation "rf" => List.replicate

/-! ## Every tick takes a step -/

theorem app_at (w : List Bool) (s : Tape) : app w s w.length = s 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.length_cons]; exact ih

/-- A tick changes the lowest digit of V, so the configurations differ. -/
theorem tick_ne (H u v u' : List Bool) (hv : true ∈ v) (L R : Tape) :
    tcfg H u v L R ≠ tcfg H u' (dec v) L R := by
  intro e
  have e2 := congrArg (fun c : Config => c.r H.length) e
  simp only [tcfg, app_at] at e2
  cases v with
  | nil => simp at hv
  | cons b v => cases b <;> simp [dec, encV, dV, app, cons] at e2

theorem tick_ge (H : List Bool) (hH : IsHdr H) (u v : List Bool) (hu : false ∈ u) (hv : true ∈ v) (L R : Tape) :
    ∃ s, 1 ≤ s ∧ steps s (tcfg H u v L R) = some (tcfg H (inc u) (dec v) L R) := by
  obtain ⟨s, hs⟩ := tick H hH u v hu hv L R
  cases s with
  | zero => simp only [steps, TM.steps, Option.some.injEq] at hs; exact absurd hs (tick_ne H u v _ hv L R)
  | succ s => exact ⟨s + 1, by omega, hs⟩

theorem ticks_ge (H : List Bool) (hH : IsHdr H) (L R : Tape) :
    ∀ (k : Nat) (u v : List Bool), (∀ m < k, false ∈ itr inc m u ∧ true ∈ itr dec m v) →
      ∃ s, k ≤ s ∧ steps s (tcfg H u v L R) = some (tcfg H (itr inc k u) (itr dec k v) L R)
  | 0, u, v, _ => ⟨0, Nat.le_refl _, rfl⟩
  | k + 1, u, v, h => by
    obtain ⟨s₁, g₁, h₁⟩ := tick_ge H hH u v (h 0 (by omega)).1 (h 0 (by omega)).2 L R
    obtain ⟨s₂, g₂, h₂⟩ := ticks_ge H hH L R k (inc u) (dec v) (fun m hm => by
      have := h (m + 1) (by omega)
      simpa [itr] using this)
    exact ⟨s₁ + s₂, by omega, steps_seq trans h₁ (by simpa [itr] using h₂)⟩

/-- `phase` (`Phase.lean`) with its number of steps: `k` ticks take at least `k` steps. -/
theorem phase_ge (H : List Bool) (hH : IsHdr H) (u v : List Bool) (L R : Tape) (k : Nat)
    (hk : k ≤ val v) (hu : val u + k < 2 ^ u.length) :
    ∃ u' v' s, k ≤ s ∧ steps s (tcfg H u v L R) = some (tcfg H u' v' L R) ∧
      u'.length = u.length ∧ v'.length = v.length ∧ val u' = val u + k ∧ val v' + k = val v := by
  obtain ⟨s, hg, hs⟩ := ticks_ge H hH L R k u v (fun m hm => by
    obtain ⟨a1, a2⟩ := iter_inc u m (by omega)
    obtain ⟨b1, b2⟩ := iter_dec v m (by omega)
    exact ⟨mem_false_of_lt _ (by rw [a1, a2]; omega), mem_true_of_pos _ (by omega)⟩)
  obtain ⟨a1, a2⟩ := iter_inc u k hu
  obtain ⟨b1, b2⟩ := iter_dec v k hk
  exact ⟨_, _, s, hg, hs, a2, b2, a1, b1⟩

/-- The machine runs for at least `k` steps from `c`. -/
def Lasts (k : Nat) (c : Config) : Prop := ∃ s, k ≤ s ∧ ∃ c', steps s c = some c'

theorem Lasts.after {k : Nat} {c c' : Config} : Reach c c' → Lasts k c' → Lasts k c
  | ⟨s, h⟩, ⟨t, ht, d, hd⟩ => ⟨s + t, by omega, d, steps_seq trans h hd⟩

/-! ## The ticks across the junction -/

theorem jtop_lasts (H : List Bool) (hH : IsHdr H) (R : Tape) (w j : Nat) (v : List Bool) (hv : true ∈ v) :
    Lasts (val v - 1) (tcfg H (rf w true) v (Jt (rf j true)) R) := by
  have h1 := jcarry_top H hH w j v hv R
  have hd := val_dec v hv
  refine Lasts.after h1 ?_
  generalize rf w false ++ false :: rf j false ++ [true] = X
  -- as many leading zeros as the ticks need
  have e : tcfg H X (dec v) blank R = tcfg H (X ++ rf (v.length + 1) false) (dec v) blank R := by
    simp only [tcfg, encU_pad]
  rw [e]
  have hl := val_lt X
  have hvl := val_lt v
  obtain ⟨u', v', s, hg, hs, -⟩ := phase_ge H hH (X ++ rf (v.length + 1) false) (dec v) blank R (val v - 1) (by omega) (by
    rw [val_pad, List.length_append, List.length_replicate, Nat.pow_add, Nat.pow_succ]
    generalize 2 ^ X.length = a at *
    generalize 2 ^ v.length = b at *
    have : a + b ≤ a * (b * 2) := by
      have h1 : a * 1 ≤ a * b := Nat.mul_le_mul_left a (by omega)
      have h2 : 1 * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
      have h3 : a * (b * 2) = a * b * 2 := by rw [Nat.mul_assoc]
      omega
    omega)
  exact ⟨s, hg, _, hs⟩

theorem jphase_lasts (H : List Bool) (hH : IsHdr H) (R : Tape) : ∀ (n : Nat) (A T v : List Bool), T.length ≤ n →
    2 ^ (A.length + 1 + T.length) ≤ val (A ++ true :: T) + val v →
    Lasts (val v - 1 - n) (tcfg H A v (Jt T) R) := by
  intro n
  induction n with
  | zero =>
    intro A T v hTl h1
    obtain rfl : T = [] := List.length_eq_zero_iff.mp (by omega)
    have hA := val_lt A
    have hX : val (A ++ [true]) = val A + 2 ^ A.length := by rw [val_append]; simp [val]
    rw [hX] at h1; simp only [List.length_nil, Nat.add_zero, Nat.pow_succ] at h1
    obtain ⟨A1, v1, s, hg, hs, hl1, hlv1, hvA1, hvv1⟩ := phase_ge H hH A v (Jt []) R (2 ^ A.length - 1 - val A)
      (by omega) (by omega)
    have hA1 : A1 = rf A.length true := ones_of_val A1 A.length hl1 (by omega)
    subst hA1
    obtain ⟨t, ht, c, hc⟩ := jtop_lasts H hH R A.length 0 v1 (mem_true_of_pos v1 (by omega))
    exact ⟨s + t, by omega, c, steps_seq trans hs hc⟩
  | succ n ih =>
    intro A T v hTl h1
    have hX : val (A ++ true :: T) = val A + 2 ^ A.length * (1 + 2 * val T) := by
      rw [val_append]; simp [val]
    have hA := val_lt A
    have hT := val_lt T
    have hP : 2 ^ (A.length + 1 + T.length) = 2 ^ A.length * 2 * 2 ^ T.length := by
      rw [Nat.pow_add, Nat.pow_succ]
    have hfill : 2 ^ A.length * 2 * (1 + val T) ≤ 2 ^ A.length * 2 * 2 ^ T.length :=
      Nat.mul_le_mul_left _ (by omega)
    have hk : 2 ^ A.length - 1 - val A + 1 ≤ val v := by
      rw [hX, hP] at h1
      have : 2 ^ A.length * (1 + 2 * val T) + 2 ^ A.length = 2 ^ A.length * 2 * (1 + val T) := by grind
      omega
    obtain ⟨A1, v1, s, hg, hs, hl1, hlv1, hvA1, hvv1⟩ := phase_ge H hH A v (Jt T) R (2 ^ A.length - 1 - val A)
      (by omega) (by omega)
    have hA1 : A1 = rf A.length true := ones_of_val A1 A.length hl1 (by omega)
    subst hA1
    have hv1 : true ∈ v1 := mem_true_of_pos v1 (by omega)
    have hd := val_dec v1 hv1
    have fin : Lasts (val v1 - 1) (tcfg H (rf A.length true) v1 (Jt T) R) →
        Lasts (val v - 1 - (n + 1)) (tcfg H A v (Jt T) R) := by
      rintro ⟨t, ht, c, hc⟩
      exact ⟨s + t, by omega, c, steps_seq trans hs hc⟩
    obtain ⟨j, Xr, rfl, hXr⟩ := lead_split true T
    rcases hXr with rfl | ⟨Z, rfl⟩
    · refine fin ?_
      rw [List.append_nil]
      exact jtop_lasts H hH R A.length j v1 hv1
    · simp only [Bool.not_true] at *
      obtain ⟨z, Zr, rfl, hZr⟩ := lead_split false Z
      rcases hZr with rfl | ⟨T2, rfl⟩
      · refine fin ?_
        have eJ : Jt (rf j true ++ false :: (rf z false ++ [])) = Jt (rf j true) := by
          simp only [Jt, List.append_nil]
          rw [show rf j true ++ false :: rf z false = rf j true ++ rf (z + 1) false by simp [List.replicate_succ],
            encU_pad]
        rw [eJ]
        exact jtop_lasts H hH R A.length j v1 hv1
      · simp only [Bool.not_false] at *
        have hR1 := jcarry_mid H hH A.length j z T2 v1 hv1 R
        simp only [List.append_assoc, List.cons_append] at hR1
        have hinc : inc (rf A.length true ++ true :: (rf j true ++ false :: (rf z false ++ true :: T2))) =
            (rf A.length false ++ false :: rf j false ++ true :: rf z false) ++ true :: T2 := by
          rw [show rf A.length true ++ true :: (rf j true ++ false :: (rf z false ++ true :: T2)) =
            rf (A.length + 1 + j) true ++ false :: (rf z false ++ true :: T2) by
              rw [show A.length + 1 + j = A.length + (1 + j) by omega, ← List.replicate_append_replicate, ← List.replicate_append_replicate]; simp,
            inc_rt]
          rw [show A.length + 1 + j = A.length + (1 + j) by omega, ← List.replicate_append_replicate, ← List.replicate_append_replicate]; simp [inc]
        have hmem : false ∈ rf A.length true ++ true :: (rf j true ++ false :: (rf z false ++ true :: T2)) := by simp
        have hvi := val_inc _ hmem
        rw [hinc] at hvi
        have hX1 : val (rf A.length true ++ true :: (rf j true ++ false :: (rf z false ++ true :: T2))) =
            val A + (2 ^ A.length - 1 - val A) + 2 ^ A.length * val (true :: (rf j true ++ false :: (rf z false ++ true :: T2))) := by
          rw [val_append]; have := val_rf_true A.length; simp only [List.length_replicate]; omega
        have hX' : val (A ++ true :: (rf j true ++ false :: (rf z false ++ true :: T2))) =
            val A + 2 ^ A.length * val (true :: (rf j true ++ false :: (rf z false ++ true :: T2))) := val_append _ _
        have hl2 : (rf A.length false ++ false :: rf j false ++ true :: rf z false).length + 1 + T2.length =
            A.length + 1 + (rf j true ++ false :: (rf z false ++ true :: T2)).length := by simp; omega
        obtain ⟨t, ht, c, hc⟩ := ih (rf A.length false ++ false :: rf j false ++ true :: rf z false) T2 (dec v1)
          (by simp at hTl; omega) (by rw [hl2, hvi]; omega)
        simp only [List.append_assoc, List.cons_append] at hc
        obtain ⟨t1, ht1⟩ := hR1
        exact ⟨s + (t1 + t), by omega, c, steps_seq trans hs (steps_seq trans ht1 hc)⟩

/-- **A copy from a counter with n digits of V lasts at least 2^n steps.** -/
theorem copy_lasts (n : Nat) (N : List Bool) (hN : N.length ≤ n + 1) (h0 : (p0 N).isSome) (hn : 4 ≤ n) :
    Lasts (2 ^ n) (mcfg false false N n) := by
  obtain ⟨⟨k, T⟩, h0⟩ := Option.isSome_iff_exists.mp h0
  have hN' := p0_spec N k T h0
  subst hN'
  refine Lasts.after (st_copy0_w k T n) ?_
  have hv : val (rf n true ++ [true]) = 2 ^ (n + 1) - 1 := by
    rw [val_append, val_rf_true']; simp [val]; rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
  have hpos := val_flip k T
  have hl : (rf k false).length + 1 + T.length ≤ n + 1 := by simp at hN ⊢; omega
  obtain ⟨t, ht, c, hc⟩ := jphase_lasts hdr2 (Or.inr (Or.inr (Or.inl rfl))) (cons true blank) n (rf k false) T
    (rf n true ++ [true]) (by simp at hN; omega) (by
      rw [hv]; have := pow_mono_le hl; have := Nat.two_pow_pos (n + 1); omega)
  refine ⟨t, ?_, c, hc⟩
  rw [hv, Nat.pow_succ] at ht
  have : n + 2 ≤ 2 ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have := @Nat.lt_two_pow_self m
    rw [Nat.pow_add]; omega
  omega

end H14216
