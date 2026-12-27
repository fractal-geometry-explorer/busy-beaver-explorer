import Map
import TM.PairCount

/-!
# How few pairs `(a, b)` lead to a halt

The map `next` of `Map.lean` has four moves that go on (`o1` to `o4` below) and, for even `a`, seven kinds of special pairs: `b = 1, 3` or
`5` with `a` a multiple of 4, and `b = a - 2, a, a + 2, a + 4` with `b` even.  A halt needs `b = 1`, so it needs a special pair first.

Fix a sequence of moves and one kind of special pair.  The starts with these moves that end there lie on one line, multiples of one step
`(P, R)` apart (`Step`), so at most one of them falls into `P + R` sizes `a + b` in a row.  One more move in front makes `(P, R)` into
`(2P, 3R)`, `(P, P + 3R)` or `(P + 3R, P)`, and the parity of `b` says which moves can stand in front.  The sum of `1 / (P + R)` over
all sequences of moves is finite (`pe_step`, `po_step`).

`rare`: of all pairs with even `a` and `a + b` in `[N, N + 2^k)`, at most `25 · 2^k` meet a special pair within `k` passes.
-/

namespace H13743.Rare

open TM PairCount

abbrev G := Tag → Nat → Nat → Nat

/-- 0 at `U`, 2 at `V`. -/
def c : Tag → Nat
  | .U => 0
  | .V => 2

def flip : Tag → Tag
  | .U => .V
  | .V => .U

/-! ## Walks as sums over moves -/

/-- `g` after the move `b ↦ b - 5`. -/
def o1 (g : G) : G := fun F a b => if a % 4 = 0 ∧ b % 2 = 1 ∧ 7 ≤ b then g F (3 * (a / 2) + 8 + c F) (b - 5) else 0

/-- `g` after the move that keeps `b`. -/
def o2 (g : G) : G := fun F a b => if a % 4 = 2 ∧ b % 2 = 1 then g (flip F) (3 * (a / 2) + 5) (b) else 0

/-- `g` after the move `b ↦ b - a - 3`. -/
def o3 (g : G) : G := fun F a b => if a % 2 = 0 ∧ b % 2 = 0 ∧ a + 6 ≤ b then g F (3 * a + 6 + c F) (b - a - 3) else 0

/-- `g` after the move that swaps. -/
def o4 (g : G) : G := fun F a b => if a % 2 = 0 ∧ b % 2 = 0 ∧ 1 ≤ b ∧ b + 4 ≤ a then g (flip F) (3 * b + 4) (a - b - 1) else 0

/-- `g` summed over all sequences of fewer than `k` moves. -/
def T : Nat → G → G
  | 0, _ => fun _ _ _ => 0
  | k + 1, g => fun F a b => g F a b + (T k (o1 g) F a b + T k (o2 g) F a b) + (T k (o3 g) F a b + T k (o4 g) F a b)

theorem T_front : ∀ (k : Nat) (g : G) (F : Tag) (a b : Nat), T (k + 1) g F a b =
    g F a b + (o1 (T k g) F a b + o2 (T k g) F a b) + (o3 (T k g) F a b + o4 (T k g) F a b)
  | 0, g, F, a, b => by simp [T, o1, o2, o3, o4]
  | k + 1, g, F, a, b => by
    rw [T]
    show g F a b + (T (k + 1) (o1 g) F a b + T (k + 1) (o2 g) F a b) + (T (k + 1) (o3 g) F a b + T (k + 1) (o4 g) F a b) = _
    rw [T_front k (o1 g), T_front k (o2 g), T_front k (o3 g), T_front k (o4 g)]
    have e₁ : ∀ h, o1 h F a b = if a % 4 = 0 ∧ b % 2 = 1 ∧ 7 ≤ b then h F (3 * (a / 2) + 8 + c F) (b - 5) else 0 := fun _ => rfl
    have e₂ : ∀ h, o2 h F a b = if a % 4 = 2 ∧ b % 2 = 1 then h (flip F) (3 * (a / 2) + 5) b else 0 := fun _ => rfl
    have e₃ : ∀ h, o3 h F a b = if a % 2 = 0 ∧ b % 2 = 0 ∧ a + 6 ≤ b then h F (3 * a + 6 + c F) (b - a - 3) else 0 := fun _ => rfl
    have e₄ : ∀ h, o4 h F a b = if a % 2 = 0 ∧ b % 2 = 0 ∧ 1 ≤ b ∧ b + 4 ≤ a then h (flip F) (3 * b + 4) (a - b - 1) else 0 :=
      fun _ => rfl
    simp only [e₁, e₂, e₃, e₄, T]
    split <;> split <;> split <;> split <;> omega

theorem o1_zero : o1 (fun _ _ _ => 0) = fun _ _ _ => 0 := by funext F a b; simp [o1]
theorem o2_zero : o2 (fun _ _ _ => 0) = fun _ _ _ => 0 := by funext F a b; simp [o2]
theorem o3_zero : o3 (fun _ _ _ => 0) = fun _ _ _ => 0 := by funext F a b; simp [o3]
theorem o4_zero : o4 (fun _ _ _ => 0) = fun _ _ _ => 0 := by funext F a b; simp [o4]

theorem T_zero : ∀ k, T k (fun _ _ _ => 0) = fun _ _ _ => 0
  | 0 => rfl
  | k + 1 => by funext F a b; simp only [T, o1_zero, o2_zero, o3_zero, o4_zero, T_zero k]

theorem T_add : ∀ (k : Nat) (g h : G) (F : Tag) (a b : Nat), T k (fun F a b => g F a b + h F a b) F a b = T k g F a b + T k h F a b
  | 0, _, _, _, _, _ => rfl
  | k + 1, g, h, F, a, b => by
    have e₁ : o1 (fun F a b => g F a b + h F a b) = fun F a b => o1 g F a b + o1 h F a b := by funext F a b; simp only [o1]; split <;> rfl
    have e₂ : o2 (fun F a b => g F a b + h F a b) = fun F a b => o2 g F a b + o2 h F a b := by funext F a b; simp only [o2]; split <;> rfl
    have e₃ : o3 (fun F a b => g F a b + h F a b) = fun F a b => o3 g F a b + o3 h F a b := by funext F a b; simp only [o3]; split <;> rfl
    have e₄ : o4 (fun F a b => g F a b + h F a b) = fun F a b => o4 g F a b + o4 h F a b := by funext F a b; simp only [o4]; split <;> rfl
    simp only [T, e₁, e₂, e₃, e₄, T_add k]; omega

/-! ## Each sequence of moves is a line -/

/-- Points a step `(P, R)` apart, with `P` prime to 3 and `b` of parity `r`. -/
structure Ln (r P R : Nat) (g : G) : Prop where
  st : ∀ F, Step P R (g F)
  three : P % 3 ≠ 0
  par : ∀ F a b, 0 < g F a b → b % 2 = r

/-- A multiple of `P` that is divisible by 3. -/
theorem third {P : Nat} (h : P % 3 ≠ 0) {j x : Int} (e : 3 * x = j * P) : ∃ i, j = 3 * i ∧ x = i * P := by
  have d : (3 : Int) ∣ j := by
    have : (j * P) % 3 = 0 := by omega
    rw [Int.mul_emod] at this
    rcases (by omega : (P : Int) % 3 = 1 ∨ (P : Int) % 3 = 2) with p | p <;> rw [p] at this <;> omega
  obtain ⟨i, rfl⟩ := d
  exact ⟨i, rfl, by rw [Int.mul_assoc] at e; omega⟩

theorem ln_o1 {P R : Nat} {g : G} (L : Ln 0 P R g) : Ln 1 (2 * P) (3 * R) (o1 g) where
  st F := by
    refine ⟨by have := (L.st F).pos; omega, fun a b => ?_, fun a b a' b' h h' => ?_⟩
    · unfold o1; split
      · exact (L.st _).le _ _
      · omega
    · unfold o1 at h h'
      split at h
      · split at h'
        · next h₁ h₂ =>
          obtain ⟨j, e₁, e₂⟩ := (L.st _).on _ _ _ _ h h'
          obtain ⟨i, rfl, e₃⟩ := third L.three (x := (a / 2 : Nat) - (a' / 2 : Nat)) (j := j) (by omega)
          refine ⟨i, ?_, ?_⟩
          · push_cast; rw [Int.mul_left_comm]; omega
          · push_cast; rw [Int.mul_left_comm, ← Int.mul_assoc]; omega
        · omega
      · omega
  three := by have := L.three; omega
  par F a b h := by unfold o1 at h; split at h <;> omega

theorem ln_o2 {P R : Nat} {g : G} (L : Ln 1 P R g) : Ln 1 (2 * P) (3 * R) (o2 g) where
  st F := by
    refine ⟨by have := (L.st F).pos; omega, fun a b => ?_, fun a b a' b' h h' => ?_⟩
    · unfold o2; split
      · exact (L.st _).le _ _
      · omega
    · unfold o2 at h h'
      split at h
      · split at h'
        · next h₁ h₂ =>
          obtain ⟨j, e₁, e₂⟩ := (L.st _).on _ _ _ _ h h'
          obtain ⟨i, rfl, e₃⟩ := third L.three (x := (a / 2 : Nat) - (a' / 2 : Nat)) (j := j) (by omega)
          refine ⟨i, ?_, ?_⟩
          · push_cast; rw [Int.mul_left_comm]; omega
          · push_cast; rw [Int.mul_left_comm, ← Int.mul_assoc]; omega
        · omega
      · omega
  three := by have := L.three; omega
  par F a b h := by unfold o2 at h; split at h <;> omega

theorem ln_o3 {P R : Nat} {g : G} (L : Ln 1 P R g) : Ln 0 (P) (P + 3 * R) (o3 g) where
  st F := by
    refine ⟨by have := (L.st F).pos; omega, fun a b => ?_, fun a b a' b' h h' => ?_⟩
    · unfold o3; split
      · exact (L.st _).le _ _
      · omega
    · unfold o3 at h h'
      split at h
      · split at h'
        · next h₁ h₂ =>
          obtain ⟨j, e₁, e₂⟩ := (L.st _).on _ _ _ _ h h'
          obtain ⟨i, rfl, e₃⟩ := third L.three (x := (a : Int) - a') (j := j) (by omega)
          refine ⟨i, by omega, ?_⟩
          push_cast; rw [Int.mul_add, Int.mul_left_comm, ← Int.mul_assoc]; omega
        · omega
      · omega
  three := by have := L.three; omega
  par F a b h := by unfold o3 at h; split at h <;> omega

theorem ln_o4 {P R : Nat} {g : G} (L : Ln 1 P R g) : Ln 0 (P + 3 * R) (P) (o4 g) where
  st F := by
    refine ⟨by have := (L.st F).pos; omega, fun a b => ?_, fun a b a' b' h h' => ?_⟩
    · unfold o4; split
      · exact (L.st _).le _ _
      · omega
    · unfold o4 at h h'
      split at h
      · split at h'
        · next h₁ h₂ =>
          obtain ⟨j, e₁, e₂⟩ := (L.st _).on _ _ _ _ h h'
          obtain ⟨i, rfl, e₃⟩ := third L.three (x := (b : Int) - b') (j := j) (by omega)
          refine ⟨i, ?_, by omega⟩
          push_cast; rw [Int.mul_add, Int.mul_left_comm, ← Int.mul_assoc]; omega
        · omega
      · omega
  three := by have := L.three; omega
  par F a b h := by unfold o4 at h; split at h <;> omega

/-- Before an even `b` comes only the move `o1`. -/
theorem even_only {P R : Nat} {g : G} (L : Ln 0 P R g) :
    o2 g = (fun _ _ _ => 0) ∧ o3 g = (fun _ _ _ => 0) ∧ o4 g = (fun _ _ _ => 0) := by
  have key : ∀ F a b, b % 2 = 1 → g F a b = 0 := fun F a b h => by
    have := L.par F a b; omega
  refine ⟨?_, ?_, ?_⟩ <;> funext F a b
  · unfold o2; split
    · exact key _ _ _ (by omega)
    · rfl
  · unfold o3; split
    · exact key _ _ _ (by omega)
    · rfl
  · unfold o4; split
    · exact key _ _ _ (by omega)
    · rfl

/-- Before an odd `b` the move `o1` cannot come. -/
theorem odd_not {P R : Nat} {g : G} (L : Ln 1 P R g) : o1 g = fun _ _ _ => 0 := by
  funext F a b
  unfold o1; split
  · have := L.par F (3 * (a / 2) + 8 + c F) (b - 5); omega
  · rfl

/-! ## The sum over all sequences of moves -/

/-- Bounds for the sum of `1 / (P + R)` over all moves in front, before an even and before an odd `b`. -/
def pe (P R : Rat) : Rat := (46 * (P + R)⁻¹ + 26 * (P + 2 * R)⁻¹ + 78 * (P + 3 * R)⁻¹) / 20
def po (P R : Rat) : Rat := (104 * (P + R)⁻¹ + 73 * (P + 2 * R)⁻¹ + 83 * (P + 3 * R)⁻¹) / 20

section
variable (P R : Rat) (hP : 0 < P) (hR : 0 ≤ R)
include hP hR

theorem po_one : po (2 * P) (3 * R) ≤ (26 * (P + R)⁻¹ + 26 * (P + 2 * R)⁻¹ + 78 * (P + 3 * R)⁻¹) / 20 := by
  have m₁ := inv_mix (P + R) (P + 2 * R) 1 (by grind) (by grind) (by decide)
  have m₂ : (2 * (P + 3 * R) + 3 * R)⁻¹ ≤ (2 * (P + 3 * R))⁻¹ := inv_mono (by grind) (by grind)
  unfold po
  rw [show 2 * P + 3 * R = P + R + 1 * (P + 2 * R) by grind, show 2 * P + 2 * (3 * R) = 2 * (P + 3 * R) by grind,
    show 2 * P + 3 * (3 * R) = 2 * (P + 3 * R) + 3 * R by grind]
  rw [inv_scale 2] at m₂ ⊢
  grind

theorem pe_three : pe P (P + 3 * R) ≤ (46 * ((P + R)⁻¹ + (P + 2 * R)⁻¹) / 4 + 26 * (P + 2 * R)⁻¹ / 3 +
    78 * (3 * (P + 2 * R)⁻¹ + (P + 3 * R)⁻¹) / 16) / 20 := by
  have m₁ := inv_mix (P + R) (P + 2 * R) 1 (by grind) (by grind) (by decide)
  have m₂ := inv_mix (P + 3 * R) (P + 2 * R) 3 (by grind) (by grind) (by decide)
  unfold pe
  rw [show P + (P + 3 * R) = P + R + 1 * (P + 2 * R) by grind, show P + 2 * (P + 3 * R) = 3 * (P + 2 * R) by grind,
    show P + 3 * (P + 3 * R) = P + 3 * R + 3 * (P + 2 * R) by grind, inv_scale 3]
  grind

theorem pe_four : pe (P + 3 * R) P ≤ (46 * ((P + R)⁻¹ + (P + 2 * R)⁻¹) / 4 + 26 * (P + R)⁻¹ / 3 + 78 * (P + R)⁻¹ / 3) / 20 := by
  have m₁ := inv_mix (P + R) (P + 2 * R) 1 (by grind) (by grind) (by decide)
  have m₂ : (3 * (P + R) + P)⁻¹ ≤ (3 * (P + R))⁻¹ := inv_mono (by grind) (by grind)
  unfold pe
  rw [show P + 3 * R + P = P + R + 1 * (P + 2 * R) by grind, show P + 3 * R + 2 * P = 3 * (P + R) by grind,
    show P + 3 * R + 3 * P = 3 * (P + R) + P by grind]
  rw [inv_scale 3] at m₂ ⊢
  grind

theorem inv3 : 0 < (P + R)⁻¹ ∧ 0 < (P + 2 * R)⁻¹ ∧ 0 < (P + 3 * R)⁻¹ :=
  ⟨Rat.inv_pos.2 (by grind), Rat.inv_pos.2 (by grind), Rat.inv_pos.2 (by grind)⟩

theorem pe_step : (P + R)⁻¹ + po (2 * P) (3 * R) ≤ pe P R := by
  have h := po_one P R hP hR
  have := inv3 P R hP hR
  unfold pe; grind

theorem po_step : (P + R)⁻¹ + po (2 * P) (3 * R) + pe P (P + 3 * R) + pe (P + 3 * R) P ≤ po P R := by
  have h₁ := po_one P R hP hR
  have h₂ := pe_three P R hP hR
  have h₃ := pe_four P R hP hR
  have := inv3 P R hP hR
  unfold po at h₁ ⊢; grind

theorem pe_nonneg : 0 ≤ pe P R := by have := inv3 P R hP hR; unfold pe; grind
theorem po_nonneg : 0 ≤ po P R := by have := inv3 P R hP hR; unfold po; grind
end

theorem total_zero (N M : Nat) : total (fun _ _ => 0) N M = 0 := by simp [total, row, TM.FairShare.S_const]

theorem T_total (k : Nat) (g : G) (F : Tag) (N M : Nat) : total (T (k + 1) g F) N M =
    total (g F) N M + (total (T k (o1 g) F) N M + total (T k (o2 g) F) N M) + (total (T k (o3 g) F) N M + total (T k (o4 g) F) N M) := by
  rw [← total_add, ← total_add, ← total_add, ← total_add]; rfl

theorem T_count (F : Tag) (N M : Nat) : ∀ k, (∀ P R g, Ln 0 P R g → ((total (T k g F) N M : Nat) : Rat) + 1 ≤ M * pe P R + ((2 ^ k : Nat) : Rat)) ∧
    (∀ P R g, Ln 1 P R g → ((total (T k g F) N M : Nat) : Rat) + 2 ≤ M * po P R + ((2 ^ (k + 1) : Nat) : Rat))
  | 0 => by
    refine ⟨fun P R g L => ?_, fun P R g L => ?_⟩
    all_goals
      have hP : (0 : Rat) < P := by exact_mod_cast (L.st F).pos
      have hR : (0 : Rat) ≤ R := Rat.natCast_nonneg
      have : total (T 0 g F) N M = 0 := total_zero N M
      rw [this]
      have h₁ := Rat.mul_nonneg (Rat.natCast_nonneg (a := M)) (pe_nonneg P R hP hR)
      have h₂ := Rat.mul_nonneg (Rat.natCast_nonneg (a := M)) (po_nonneg P R hP hR)
      simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      push_cast; grind
  | k + 1 => by
    obtain ⟨ie, io⟩ := T_count F N M k
    refine ⟨fun P R g L => ?_, fun P R g L => ?_⟩
    · have hP : (0 : Rat) < P := by exact_mod_cast (L.st F).pos
      have hR : (0 : Rat) ≤ R := Rat.natCast_nonneg
      have i₁ := io _ _ _ (ln_o1 L)
      obtain ⟨z₂, z₃, z₄⟩ := even_only L
      have z : total ((fun _ _ _ => 0 : G) F) N M = 0 := total_zero N M
      rw [T_total, z₂, z₃, z₄, T_zero, z]
      have l := step_count_rat (L.st F) N M
      have s := Rat.mul_le_mul_of_nonneg_left (pe_step P R hP hR) (Rat.natCast_nonneg (a := M))
      push_cast at i₁ l s ⊢
      grind
    · have hP : (0 : Rat) < P := by exact_mod_cast (L.st F).pos
      have hR : (0 : Rat) ≤ R := Rat.natCast_nonneg
      have i₂ := io _ _ _ (ln_o2 L)
      have i₃ := ie _ _ _ (ln_o3 L)
      have i₄ := ie _ _ _ (ln_o4 L)
      have z : total ((fun _ _ _ => 0 : G) F) N M = 0 := total_zero N M
      rw [T_total, odd_not L, T_zero, z]
      have l := step_count_rat (L.st F) N M
      have s := Rat.mul_le_mul_of_nonneg_left (po_step P R hP hR) (Rat.natCast_nonneg (a := M))
      rw [Nat.pow_succ] at i₂
      rw [Nat.pow_succ, Nat.pow_succ]
      push_cast at i₂ i₃ i₄ l s ⊢
      grind

/-! ## The special pairs -/

/-- `b = d` with `a` a multiple of 4 (used for `d = 1, 3, 5`). -/
def flat (d : Nat) : G := fun _ a b => if a % 4 = 0 ∧ b = d then 1 else 0

/-- `b + 2 = a + d` with `a`, `b` even (used for `d = 0, 2, 4, 6`). -/
def diag (d : Nat) : G := fun _ a b => if a % 2 = 0 ∧ b % 2 = 0 ∧ b + 2 = a + d then 1 else 0

theorem ln_flat (d : Nat) (h : d % 2 = 1) : Ln 1 4 0 (flat d) where
  st F := ⟨by decide, fun a b => by unfold flat; split <;> omega, fun a b a' b' h h' => by
    unfold flat at h h'; split at h <;> split at h' <;> first | omega | exact ⟨((a : Int) - a') / 4, by omega, by omega⟩⟩
  three := by decide
  par F a b h := by unfold flat at h; split at h <;> omega

theorem ln_diag (d : Nat) : Ln 0 2 2 (diag d) where
  st F := ⟨by decide, fun a b => by unfold diag; split <;> omega, fun a b a' b' h h' => by
    unfold diag at h h'; split at h <;> split at h' <;> first | omega | exact ⟨((a : Int) - a') / 2, by omega, by omega⟩⟩
  three := by decide
  par F a b h := by unfold diag at h; split at h <;> omega

/-- Counts all special pairs. -/
def spec : G := fun F a b => ((flat 1 F a b + flat 3 F a b) + flat 5 F a b) + ((diag 0 F a b + diag 2 F a b) + (diag 4 F a b + diag 6 F a b))

/-- 1 if the walk meets a special pair within `k` passes. -/
def meets : Nat → Tag → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, F, a, b =>
    if spec F a b ≠ 0 then 1
    else if a % 4 = 0 ∧ b % 2 = 1 ∧ 7 ≤ b then meets k F (3 * (a / 2) + 8 + c F) (b - 5)
    else if a % 4 = 2 ∧ b % 2 = 1 then meets k (flip F) (3 * (a / 2) + 5) b
    else if a % 2 = 0 ∧ b % 2 = 0 ∧ a + 6 ≤ b then meets k F (3 * a + 6 + c F) (b - a - 3)
    else if a % 2 = 0 ∧ b % 2 = 0 ∧ 1 ≤ b ∧ b + 4 ≤ a then meets k (flip F) (3 * b + 4) (a - b - 1)
    else 0

theorem meets_le : ∀ k F a b, meets k F a b ≤ T k spec F a b
  | 0, _, _, _ => Nat.le_refl _
  | k + 1, F, a, b => by
    rw [T_front, meets]
    split
    · omega
    split
    · next h => have := meets_le k F (3 * (a / 2) + 8 + c F) (b - 5); rw [show o1 (T k spec) F a b = _ from ite_eq_left h]; omega
    split
    · next h => have := meets_le k (flip F) (3 * (a / 2) + 5) b; rw [show o2 (T k spec) F a b = _ from ite_eq_left h]; omega
    split
    · next h => have := meets_le k F (3 * a + 6 + c F) (b - a - 3); rw [show o3 (T k spec) F a b = _ from ite_eq_left h]; omega
    split
    · next h => have := meets_le k (flip F) (3 * b + 4) (a - b - 1); rw [show o4 (T k spec) F a b = _ from ite_eq_left h]; omega
    · omega

theorem pe_start : pe 2 2 ≤ 13 / 10 := by decide +kernel
theorem po_start : po 4 0 ≤ 13 / 4 := by decide +kernel

/-- **The count.**  Of all pairs with even `a` and `N ≤ a + b < N + M`, at most `15 M + 10 · 2^k` meet a special pair within `k`
passes. -/
theorem count (F : Tag) (k N M : Nat) : total (meets k F) N M ≤ 15 * M + 10 * 2 ^ k := by
  have h := T_count F N M k
  have f₁ := h.2 _ _ _ (ln_flat 1 rfl)
  have f₂ := h.2 _ _ _ (ln_flat 3 rfl)
  have f₃ := h.2 _ _ _ (ln_flat 5 rfl)
  have d₁ := h.1 _ _ _ (ln_diag 0)
  have d₂ := h.1 _ _ _ (ln_diag 2)
  have d₃ := h.1 _ _ _ (ln_diag 4)
  have d₄ := h.1 _ _ _ (ln_diag 6)
  have e : total (T k spec F) N M = ((total (T k (flat 1) F) N M + total (T k (flat 3) F) N M) + total (T k (flat 5) F) N M) +
      ((total (T k (diag 0) F) N M + total (T k (diag 2) F) N M) + (total (T k (diag 4) F) N M + total (T k (diag 6) F) N M)) := by
    simp only [← total_add]
    congr 1; funext a b
    unfold spec
    simp only [T_add]
  have h₁ := total_le (meets_le k F) N M
  have p₁ := Rat.mul_le_mul_of_nonneg_left pe_start (Rat.natCast_nonneg (a := M))
  have p₂ := Rat.mul_le_mul_of_nonneg_left po_start (Rat.natCast_nonneg (a := M))
  rw [Nat.pow_succ] at f₁ f₂ f₃
  have h₃ : ((total (T k spec F) N M : Nat) : Rat) ≤ ((15 * M + 10 * 2 ^ k : Nat) : Rat) := by
    rw [e]; push_cast at f₁ f₂ f₃ d₁ d₂ d₃ d₄ p₁ p₂ ⊢; grind
  have : total (T k spec F) N M ≤ 15 * M + 10 * 2 ^ k := by exact_mod_cast h₃
  omega

/-- **Few pairs halt.**  Of all pairs with even `a` and `a + b` in `[N, N + 2^k)`, at most `25 · 2^k` meet a special pair within `k`
passes. -/
theorem rare (F : Tag) (k N : Nat) : total (meets k F) N (2 ^ k) ≤ 25 * 2 ^ k := by
  have := count F k N (2 ^ k); omega

/-- 1 at the pairs the map is used for: `a` even, `a ≥ 2`, `b ≥ 1`. -/
def valid (a b : Nat) : Nat := if a % 2 = 0 ∧ 2 ≤ a ∧ 1 ≤ b then 1 else 0

theorem row_valid (s : Nat) : s ≤ 2 * row valid s + 2 := by
  have key : ∀ n, n ≤ s → n ≤ 2 * TM.FairShare.S n (fun p => valid p (s - p)) + 2 ∧
      (n % 2 = 1 → n ≤ 2 * TM.FairShare.S n (fun p => valid p (s - p)) + 1) := by
    intro n
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hn
      have i := ih (by omega)
      show n + 1 ≤ 2 * (TM.FairShare.S n _ + valid n (s - n)) + 2 ∧ (_ → n + 1 ≤ 2 * (TM.FairShare.S n _ + valid n (s - n)) + 1)
      have v : valid n (s - n) = if n % 2 = 0 ∧ 2 ≤ n ∧ 1 ≤ s - n then 1 else 0 := rfl
      split at v <;> omega
  have := (key s (Nat.le_refl _)).1
  show s ≤ 2 * (TM.FairShare.S s (fun p => valid p (s - p)) + valid s (s - s)) + 2
  omega

/-- There are at least `M (N - 2) / 2` such pairs of the sizes `N, ..., N + M - 1`. -/
theorem pairs (N : Nat) : ∀ M, M * (N - 2) ≤ 2 * total valid N M
  | 0 => by simp
  | M + 1 => by
    have := pairs N M
    have r := row_valid (N + M)
    show (M + 1) * (N - 2) ≤ 2 * (total valid N M + row valid (N + M))
    rw [Nat.succ_mul]; omega

/-! ## What it says about the machine -/

theorem ite_some {α : Type} {p : Prop} [Decidable p] {x r : α} {y : Option α} (h : (if p then some x else y) = some r) :
    (p ∧ x = r) ∨ y = some r := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact .inl ⟨hp, Option.some.inj h⟩
  · rw [ite_eq_right hp] at h; exact .inr h

theorem next_eq {F : Tag} {a b : Nat} {r : Tag × Nat × Nat × Nat} (h : next F a b = some r) (hs : spec F a b = 0) (h2 : a % 2 = 0)
    (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (a % 4 = 0 ∧ b % 2 = 1 ∧ 7 ≤ b ∧ r.1 = F ∧ r.2.1 = 3 * (a / 2) + 8 + c F ∧ r.2.2.1 = b - 5) ∨
    (a % 4 = 2 ∧ b % 2 = 1 ∧ r.1 = flip F ∧ r.2.1 = 3 * (a / 2) + 5 ∧ r.2.2.1 = b) ∨
    (b % 2 = 0 ∧ a + 6 ≤ b ∧ r.1 = F ∧ r.2.1 = 3 * a + 6 + c F ∧ r.2.2.1 = b - a - 3) ∨
    (b % 2 = 0 ∧ b + 4 ≤ a ∧ r.1 = flip F ∧ r.2.1 = 3 * b + 4 ∧ r.2.2.1 = a - b - 1) := by
  have hs' : ¬ (a % 4 = 0 ∧ (b = 1 ∨ b = 3 ∨ b = 5)) ∧ ¬ (b % 2 = 0 ∧ (b + 2 = a ∨ b = a ∨ b = a + 2 ∨ b = a + 4)) := by
    unfold spec flat diag at hs
    constructor
    · rintro ⟨h₁, rfl | rfl | rfl⟩ <;> simp [h₁] at hs
    · rintro ⟨h₁, h₃ | h₃ | h₃ | h₃⟩ <;> simp [h₁, h2, h₃] at hs <;> omega
  cases F <;> simp only [next, nextU, nextV] at h <;> simp only [flip, c]
  all_goals
    repeat' (replace h := ite_some h; rcases h with ⟨_, rfl⟩ | h)
    all_goals first | (exfalso; omega) | (simp; omega) | cases h

/-- **All other pairs run on**: without a special pair within `k` passes the machine makes at least `k` steps from `Ev F a b`. -/
theorem runs : ∀ {k : Nat} {F : Tag} {a b : Nat}, a % 2 = 0 → 2 ≤ a → 1 ≤ b → meets k F a b = 0 →
    ∃ n x, k ≤ n ∧ steps n (Ev F a b) = some x
  | 0, _, _, _, _, _, _, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | k + 1, F, a, b, h2, ha, hb, h => by
    have hs : spec F a b = 0 := by
      apply Classical.byContradiction; intro hs
      rw [meets, ite_eq_left hs] at h; cases h
    have hh : ¬ (a % 4 = 0 ∧ b = 1) := by
      rintro ⟨h₁, rfl⟩; unfold spec flat at hs; simp [h₁] at hs
    obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (next_isSome F a b h2 ha hb hh)
    have s := next_sound F a b r e
    have p := next_pos F a b r e
    obtain ⟨F', a', b', t⟩ := r
    have go : meets k F' a' b' = 0 → a' % 2 = 0 → 2 ≤ a' → 1 ≤ b' → ∃ n x, k + 1 ≤ n ∧ steps n (Ev F a b) = some x := by
      intro h₁ h₂ h₃ h₄
      obtain ⟨m, x, hm, s'⟩ := runs h₂ h₃ h₄ h₁
      exact ⟨t + m, x, by simp only at p; omega, steps_seq trans s s'⟩
    rw [meets, ite_eq_right (by omega)] at h
    have hc : c F % 2 = 0 := by cases F <;> rfl
    rcases next_eq e hs h2 ha hb with ⟨h₁, h₃, h₄, e₁, e₂, e₃⟩ | ⟨h₁, h₃, e₁, e₂, e₃⟩ | ⟨h₁, h₃, e₁, e₂, e₃⟩ | ⟨h₁, h₃, e₁, e₂, e₃⟩ <;>
      simp only at e₁ e₂ e₃ <;> subst e₁ e₂ e₃
    · rw [ite_eq_left ⟨h₁, h₃, h₄⟩] at h
      exact go h (by omega) (by omega) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_left ⟨h₁, h₃⟩] at h
      exact go h (by omega) (by omega) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h2, h₁, h₃⟩] at h
      exact go h (by omega) (by omega) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h2, h₁, hb, h₃⟩] at h
      exact go h (by omega) (by omega) (by omega)

#print axioms rare
#print axioms runs
#print axioms pairs

end H13743.Rare
