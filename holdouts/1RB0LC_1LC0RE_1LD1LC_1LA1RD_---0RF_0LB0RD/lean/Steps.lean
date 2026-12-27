import Machine
import Rules
import Wave

/-!
# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD: steps per cycle of the wave iteration

`Wave.lean` proves that the machine halts exactly when the digit iteration `next` reaches `none`, but counts only
cycles.  Here every piece also carries a lower bound on its steps.  Only the zigzags are counted: `k` zigzags
through a digit cost `2 k (n + k)` steps or more (`zig` costs `2 j + 11`), so a wave entering a digit with `n` ones
costs at least `zc n = 2 ⌊n/2⌋ (⌊n/2⌋ + n mod 2)` there.  `waveC` sums this over the digits a wave crosses,
`nextC` over the two waves of a cycle, and `runC` runs the iteration with a step count.  `no_halt_of_runC` turns a
finished run into a step bound from blank tape.
-/

namespace H100296

open TM

/-- `c` reaches `c'` in at least `n` steps. -/
def RGe (c c' : Config) (n : Nat) : Prop := ∃ m, n ≤ m ∧ steps m c = some c'

theorem RGe.trans {a b c : Config} {n k : Nat} (h₁ : RGe a b n) (h₂ : RGe b c k) : RGe a c (n + k) := by
  obtain ⟨m₁, h1, s₁⟩ := h₁; obtain ⟨m₂, h2, s₂⟩ := h₂
  exact ⟨m₁ + m₂, by omega, steps_seq H100296.trans s₁ s₂⟩

theorem RGe.of_reach {a b : Config} (h : Reach a b) : RGe a b 0 := by
  obtain ⟨m, hm⟩ := h; exact ⟨m, by omega, hm⟩

theorem RGe.mono {a b : Config} {n k : Nat} (h : RGe a b n) (hk : k ≤ n) : RGe a b k := by
  obtain ⟨m, hm, s⟩ := h; exact ⟨m, by omega, s⟩

theorem RGe.trans0 {a b c : Config} {k : Nat} (h₁ : Reach a b) (h₂ : RGe b c k) : RGe a c k := by
  have h := (RGe.of_reach h₁).trans h₂; rw [Nat.zero_add] at h; exact h

theorem RGe.trans0' {a b c : Config} {n : Nat} (h₁ : RGe a b n) (h₂ : Reach b c) : RGe a c n :=
  h₁.trans (RGe.of_reach h₂)

theorem sq_step (i n : Nat) : 2 * (i + 1) * (n + (i + 1)) = 2 * i * (n + i) + (2 * n + 4 * i + 2) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega

theorem zigsG (i : Nat) : ∀ (p n r : Nat) (L : Tape) (ds : List Nat),
    RGe (Zp p (n + 2 * i) L (RT (r :: ds))) (Zp (p + i) n L (RT ((r + i) :: ds))) (2 * i * (n + i)) := by
  induction i with
  | zero => intro p n r L ds; exact ⟨0, by omega, rfl⟩
  | succ i ih =>
    intro p n r L ds
    rw [show n + 2 * (i + 1) = (n + 2 * i) + 2 by omega]
    have h1 : RGe (Zp p (n + 2 * i + 2) L (RT (r :: ds))) (Zp (p + 1) (n + 2 * i) L (RT ((r + 1) :: ds)))
        (2 * n + 4 * i + 2) :=
      ⟨_, by omega, zig p (n + 2 * i) r L (RT ds)⟩
    have h := h1.trans (ih (p + 1) n (r + 1) L ds)
    rw [show p + 1 + i = p + (i + 1) by omega, show r + 1 + i = r + (i + 1) by omega] at h
    rw [sq_step]
    exact h.mono (by omega)

/-- Steps of the zigzags of a wave entering a digit with `n` ones. -/
def zc (n : Nat) : Nat := 2 * (n / 2) * (n / 2 + n % 2)

theorem zc_odd (k : Nat) : zc (1 + 2 * k) = 2 * k * (1 + k) := by
  simp only [zc]
  rw [show (1 + 2 * k) / 2 = k by omega, show (1 + 2 * k) % 2 = 1 by omega, Nat.add_comm k 1]

theorem zc_even (k : Nat) : zc (0 + 2 * k) = 2 * k * (0 + k) := by
  simp only [zc]
  rw [show (0 + 2 * k) / 2 = k by omega, show (0 + 2 * k) % 2 = 0 by omega, Nat.add_zero, Nat.zero_add]

/-- Steps of a wave past the last digit. -/
def waveLC (n : Nat) : Nat :=
  if n % 2 = 1 then zc n
  else if n = 0 then 0
  else if n = 2 then zc n
  else zc n + waveLC (n / 2 - 2)
termination_by n
decreasing_by omega

/-- Steps of a wave entering a digit with `n` ones, digits `ds` to its right. -/
def waveC : Nat → List Nat → Nat
  | n, [] => waveLC n
  | n, r :: ds =>
    if n % 2 = 1 then zc n
    else if 2 ≤ r + n / 2 then zc n + waveC (r + n / 2 - 2) ds
    else zc n

theorem waveL_ge (B : Tape) (n : Nat) : ∀ (ss : List Nat) (m : Nat) (R : List Nat), (∀ s ∈ ss, 1 ≤ s) →
    waveL n ss = some (m, R) → RGe (Zp 1 n (SL B ss) (RT [])) (Cc B m (RT R)) (waveLC n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro ss m R hs h
  have hw := waveL_some B n ss m R hs h
  unfold waveL at h
  unfold waveLC
  by_cases h1 : n % 2 = 1
  · simp only [h1, ite_true, Option.some.injEq] at h ⊢
    obtain ⟨k, rfl⟩ : ∃ k, n = 1 + 2 * k := ⟨n / 2, by omega⟩
    have e1 : (1 + 2 * k) / 2 = k := by omega
    rw [e1] at h
    have r1 := zigsG k 1 1 0 (SL B ss) []
    have r2 := zend1' (1 + k) (0 + k) (SL B ss) []
    have r3 := retAll B ss (1 + k + 2) [0 + k + 2] hs
    rw [show 1 + k + 2 = k + 3 by omega, show 0 + k + 2 = k + 2 by omega] at r3
    rw [h] at r3
    rw [RT_pad, zc_odd]
    refine (r1.trans0' r2).trans0' ?_
    rw [show 1 + k + 2 = k + 3 by omega, show 0 + k + 2 = k + 2 by omega]; exact r3
  by_cases h0 : n = 0
  · subst h0; simp at h
  by_cases h2 : n = 2
  · subst h2
    simp only [show (2 : Nat) % 2 = 1 ↔ False by decide, ite_false, ite_true] at h ⊢
    simp at h
    have r1 := zigsG 1 1 0 0 (SL B ss) []
    have r2 := zspec' 2 (SL B ss)
    have r3 := retAll B (2 :: ss) 2 [1] (slots_cons hs (by omega))
    rw [h] at r3
    rw [RT_pad, show zc 2 = 2 * 1 * (0 + 1) by decide]
    exact (r1.trans0' r2).trans0' r3
  · simp only [h1, h0, h2, ite_false] at h ⊢
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨n / 2 - 2, by omega⟩
    have e1 : (2 * k + 4) / 2 = k + 2 := by omega
    rw [e1, show k + 2 - 2 = k by omega] at h
    rw [e1, show k + 2 - 2 = k by omega]
    have r := ih k (by omega) ((k + 2 + 1) :: ss) m R (slots_cons hs (by omega)) h
    have r1 := zigsG (k + 2) 1 0 0 (SL B ss) []
    have r2 := zend0' (1 + (k + 2)) k (SL B ss) []
    rw [show 0 + (k + 2) = k + 2 by omega, show 0 + 2 * (k + 2) = 2 * k + 4 by omega] at r1
    rw [RT_pad]
    rw [show 1 + (k + 2) = k + 2 + 1 by omega] at r1 r2
    have hz : zc (2 * k + 4) = 2 * (k + 2) * (k + 2) := by
      have := zc_even (k + 2); rw [show 0 + 2 * (k + 2) = 2 * k + 4 by omega, Nat.zero_add] at this; exact this
    rw [hz]
    exact (r1.trans0' r2).trans r

theorem wave_ge (B : Tape) (ds : List Nat) : ∀ (n : Nat) (ss : List Nat) (m : Nat) (R : List Nat),
    (∀ s ∈ ss, 1 ≤ s) → Good ds → wave n ds ss = some (m, R) →
    RGe (Zp 1 n (SL B ss) (RT ds)) (Cc B m (RT R)) (waveC n ds) := by
  induction ds with
  | nil => intro n ss m R hs _ h; exact waveL_ge B n ss m R hs h
  | cons r ds ih =>
    intro n ss m R hs hg h
    have hw := wave_some B (r :: ds) n ss m R hs hg h
    simp only [wave] at h
    simp only [waveC]
    by_cases h1 : n % 2 = 1
    · simp only [h1, ite_true, Option.some.injEq] at h ⊢
      obtain ⟨k, rfl⟩ : ∃ k, n = 1 + 2 * k := ⟨n / 2, by omega⟩
      have e1 : (1 + 2 * k) / 2 = k := by omega
      rw [e1] at h
      have r1 := zigsG k 1 1 r (SL B ss) ds
      have r2 := zend1' (1 + k) (r + k) (SL B ss) ds
      have r3 := retAll B ss (1 + k + 2) ((r + k + 2) :: ds) hs
      rw [show 1 + k + 2 = k + 3 by omega] at r2 r3
      rw [h] at r3
      rw [zc_odd]
      exact (r1.trans0' r2).trans0' r3
    · simp only [h1, ite_false] at h ⊢
      obtain ⟨k, rfl⟩ : ∃ k, n = 0 + 2 * k := ⟨n / 2, by omega⟩
      have e1 : (0 + 2 * k) / 2 = k := by omega
      rw [e1] at h ⊢
      have r1 := zigsG k 1 0 r (SL B ss) ds
      by_cases h2 : 2 ≤ r + k
      · simp only [h2, ite_true] at h ⊢
        obtain ⟨y, hy⟩ : ∃ y, r + k = y + 2 := ⟨r + k - 2, by omega⟩
        rw [hy, show y + 2 - 2 = y by omega] at h ⊢
        have r3 := ih y ((k + 1) :: ss) m R (slots_cons hs (by omega)) (good_tail hg) h
        have r2 := zend0' (1 + k) y (SL B ss) ds
        rw [hy] at r1
        rw [show 1 + k = k + 1 by omega] at r1 r2
        rw [zc_even]
        exact (r1.trans0' r2).trans r3
      · simp only [h2, ite_false, Option.some.injEq] at h ⊢
        have hk : k = 0 := by
          cases ds with
          | nil => simp only [Good] at hg; omega
          | cons e ds => have := hg.1; omega
        subst hk
        exact (RGe.of_reach hw.1).mono (by decide)

/-! ## Cycles with step counts -/

/-- Steps of a cycle (at least): 60 for the start, then the two waves. -/
def nextC : List Nat → Option (List Nat × Nat)
  | [] => none
  | x :: ds =>
    match wave (x + 2) ds [] with
    | none => none
    | some (m, R) =>
      match wave m R [] with
      | none => none
      | some (m2, R2) => some ((m2 + 2) :: R2, 60 + waveC (x + 2) ds + waveC m R)

theorem nextC_ge (ds ds' : List Nat) (c : Nat) (hi : Inv ds) (h : nextC ds = some (ds', c)) :
    RGe (S0 ds) (S0 ds') c ∧ Inv ds' := by
  obtain ⟨hne, hg⟩ := hi
  match ds, hne, hg, h with
  | x :: rs, _, hg, h =>
    simp only [nextC] at h
    cases hw : wave (x + 2) rs [] with
    | none => rw [hw] at h; cases h
    | some p =>
      obtain ⟨m, R⟩ := p
      rw [hw] at h
      simp only at h
      cases hw2 : wave m R [] with
      | none => rw [hw2] at h; cases h
      | some q =>
        obtain ⟨m2, R2⟩ := q
        rw [hw2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨_, g1⟩ := wave_some (SL blank [2]) rs (x + 2) [] m R (by simp) (good_tail hg) hw
        obtain ⟨_, g2⟩ := wave_some (SL blank [1]) R m [] m2 R2 (by simp) g1 hw2
        have r1 := wave_ge (SL blank [2]) rs (x + 2) [] m R (by simp) (good_tail hg) hw
        have r2 := wave_ge (SL blank [1]) R m [] m2 R2 (by simp) g1 hw2
        have r0 : RGe (S0 (x :: rs)) _ 60 := ⟨60, by omega, st' x rs⟩
        have t := ((r0.trans r1).trans0' (mid m R)).trans (r2.trans0' (fin m2 R2))
        exact ⟨t, by simp, good_cons (by omega) g2⟩

/-- `k` cycles from the digits `ds` with the step count `acc` so far (tail recursive). -/
def runC : Nat → List Nat → Nat → Option (List Nat × Nat)
  | 0, ds, acc => some (ds, acc)
  | k + 1, ds, acc =>
    match nextC ds with
    | none => none
    | some (ds', c) => runC k ds' (acc + c)

theorem runC_ge (k : Nat) : ∀ (ds : List Nat) (acc : Nat) (ds' : List Nat) (c : Nat), Inv ds →
    runC k ds acc = some (ds', c) → acc ≤ c ∧ RGe (S0 ds) (S0 ds') (c - acc) := by
  induction k with
  | zero =>
    intro ds acc ds' c _ h
    simp only [runC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, ⟨0, by omega, rfl⟩⟩
  | succ k ih =>
    intro ds acc ds' c hi h
    simp only [runC] at h
    cases hn : nextC ds with
    | none => rw [hn] at h; cases h
    | some p =>
      obtain ⟨d1, c1⟩ := p
      rw [hn] at h
      simp only at h
      obtain ⟨r1, i1⟩ := nextC_ge ds d1 c1 hi hn
      obtain ⟨hle, r2⟩ := ih d1 (acc + c1) ds' c i1 h
      refine ⟨by omega, ?_⟩
      have t := r1.trans r2
      exact t.mono (by omega)

/-- A finished counted run from the cycle start at step 544: no halt in the first `544 + c` steps. -/
theorem no_halt_of_runC (k : Nat) (ds : List Nat) (c : Nat) (h : runC k [4, 6, 8, 5] 0 = some (ds, c)) :
    ∃ n, 544 + c ≤ n ∧ steps n init = some (S0 ds) := by
  obtain ⟨_, m, hm, hs⟩ := runC_ge k [4, 6, 8, 5] 0 ds c ⟨by simp, by simp only [Good]; omega⟩ h
  exact ⟨544 + m, by omega, steps_seq H100296.trans start' hs⟩

theorem steps_ne_of_runC (k : Nat) (ds : List Nat) (c : Nat) (h : runC k [4, 6, 8, 5] 0 = some (ds, c)) :
    steps (544 + c) init ≠ none := by
  obtain ⟨n, hn, hs⟩ := no_halt_of_runC k ds c h
  obtain ⟨d, rfl⟩ : ∃ d, n = 544 + c + d := ⟨n - (544 + c), by omega⟩
  obtain ⟨c', hc'⟩ := TM.steps_le H100296.trans hs
  intro h0
  have : steps (544 + c) init = some c' := hc'
  rw [h0] at this; cases this

end H100296
