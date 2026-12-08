import Window

/-!
# L's law for 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC: 3·2^w bounces in A, then 3·2^w in E

The counter L left of the seam (`Dense.lean`) as a binary number in its four phases (`fA`, `fB`, `fA'`, `fB'` of a
digit list, lowest digit first: `bin n v`).  Whatever the tape right of the seam does on each bounce (`RB`: entered
in state s from L, it hands the head back to L in B or D), L counts the bounces: from the E→A flip of width w
(`Lf w`, L = `fA (bin (w+1) (2^w))`), the first `3·2^w` bounces are entered in A, the next `3·2^w` in E, and then L
is at the flip of width w + 1 (`epoch_L`).  Kernel only.
-/

namespace H154101

open TM

/-- The tape right of the seam, entered in state `s` from the left, comes back to L in B or D as `R'`. -/
def RB (s : St) (R R' : Tape) : Prop :=
  ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, R, s⟩ = some (onL L R' q)

/-- A list of sends into the block, in the given states, one after the other. -/
inductive Sends : List St → Tape → Tape → Prop
  | nil (c : Tape) : Sends [] c c
  | cons {s : St} {ss : List St} {c c' c'' : Tape} : RB s c c' → Sends ss c' c'' → Sends (s :: ss) c c''

theorem Sends.append : ∀ {xs ys : List St} {a b c : Tape}, Sends xs a b → Sends ys b c → Sends (xs ++ ys) a c
  | [], _, _, _, _, .nil _, h2 => h2
  | _ :: _, _, _, _, _, .cons h h1, h2 => .cons h (Sends.append h1 h2)

theorem Sends.split : ∀ {xs ys : List St} {a c : Tape}, Sends (xs ++ ys) a c → ∃ b, Sends xs a b ∧ Sends ys b c
  | [], _, a, _, h => ⟨a, .nil a, h⟩
  | _ :: _, _, _, _, .cons h h1 => let ⟨b, p, q⟩ := Sends.split h1; ⟨b, .cons h p, q⟩

/-- `c` reaches `c'`. -/
def Reaches (c c' : Config) : Prop := ∃ k, steps k c = some c'

theorem Reaches.refl (c : Config) : Reaches c c := ⟨0, rfl⟩

theorem Reaches.trans {a b c : Config} (h1 : Reaches a b) (h2 : Reaches b c) : Reaches a c := by
  obtain ⟨k1, h1⟩ := h1; obtain ⟨k2, h2⟩ := h2; exact ⟨k1 + k2, steps_seq H154101.trans h1 h2⟩

/-! ## Binary numbers, lowest digit first -/

def bin : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, v => (v % 2 == 1) :: bin n (v / 2)

theorem bin_inc : ∀ (n v : Nat), v + 1 < 2 ^ n →
    ∃ i rest, bin n v = List.replicate i true ++ false :: rest ∧
      bin n (v + 1) = List.replicate i false ++ true :: rest
  | 0, v, h => by simp at h
  | n + 1, v, h => by
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · refine ⟨0, bin n (v / 2), ?_, ?_⟩
      · simp [bin, h0]
      · have e1 : (v + 1) % 2 = 1 := by omega
        have e2 : (v + 1) / 2 = v / 2 := by omega
        simp [bin, e1, e2]
    · have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      obtain ⟨i, rest, a, b⟩ := bin_inc n (v / 2) (by omega)
      refine ⟨i + 1, rest, ?_, ?_⟩
      · simp [bin, h1, a, List.replicate_succ]
      · have e1 : (v + 1) % 2 = 0 := by omega
        have e2 : (v + 1) / 2 = v / 2 + 1 := by omega
        simp [bin, e1, e2, b, List.replicate_succ]

theorem bin_ones : ∀ n : Nat, bin n (2 ^ n - 1) = List.replicate n true
  | 0 => rfl
  | n + 1 => by
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e1 : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
    have e2 : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
    simp [bin, e1, e2, bin_ones n, List.replicate_succ]

theorem bin_zero : ∀ n : Nat, bin n 0 = List.replicate n false
  | 0 => rfl
  | n + 1 => by simp [bin, bin_zero n, List.replicate_succ]

theorem bin_top : ∀ n : Nat, bin (n + 1) (2 ^ n) = List.replicate n false ++ [true]
  | 0 => rfl
  | n + 1 => by
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have e1 : 2 ^ (n + 1) % 2 = 0 := by omega
    have e2 : 2 ^ (n + 1) / 2 = 2 ^ n := by omega
    show (2 ^ (n + 1) % 2 == 1) :: bin (n + 1) (2 ^ (n + 1) / 2) = _
    rw [e1, e2, bin_top n]; rfl

/-! ## The four phases as forms of a digit list -/

/-- Digits at the even places (phase A). -/
def fA : List Bool → List Bool
  | [] => []
  | d :: ds => d :: pr ds

/-- Phase B: as A under a lone word 0. -/
def fB (ds : List Bool) : List Bool := fA ds ++ [false]
/-- Phase A': digits at the odd places. -/
def fA' (ds : List Bool) : List Bool := pr ds
/-- Phase B'. -/
def fB' (ds : List Bool) : List Bool := pr ds ++ [false]

theorem pr_ones_zero (i : Nat) (rest : List Bool) :
    pr (List.replicate i true ++ false :: rest) = List.replicate (2 * i + 1) true ++ false :: pr rest := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by omega]
    simp only [List.replicate_succ, List.cons_append, pr, ih]

theorem fA_ones_zero (i : Nat) (rest : List Bool) :
    fA (List.replicate i true ++ false :: rest) = List.replicate (2 * i) true ++ false :: pr rest := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.replicate_succ, List.cons_append, fA, pr_ones_zero]
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.replicate_succ]; rfl

theorem pr_append (a b : List Bool) : pr (a ++ b) = pr a ++ pr b := by
  induction a with
  | nil => rfl
  | cons d a ih => simp only [List.cons_append, pr, ih]

theorem pr_zeros_one (i : Nat) (rest : List Bool) :
    pr (List.replicate i false ++ true :: rest) = alt true (2 * i + 1) ++ true :: pr rest := by
  have : alt true (2 * i + 1) = alt false (2 * i) ++ [true] := rfl
  rw [this, alt_false_even, List.append_assoc, pr_append]; rfl

theorem fA_zeros_one (i : Nat) (rest : List Bool) :
    fA (List.replicate i false ++ true :: rest) = alt true (2 * i) ++ true :: pr rest := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, alt_two, alt_true_even, List.append_assoc]
    simp only [Bool.not_true, List.cons_append, List.nil_append]
    rw [flat_false]
    simp only [List.replicate_succ, List.cons_append, fA, pr_append, pr]

/-- One increment in each phase (the number not full): A and B come back in A, A' and B' in E. -/
theorem inc_form (F : List Bool → List Bool) (a : Bool)
    (hF : ∀ i rest, (∃ pre, F (List.replicate i true ++ false :: rest) = List.replicate pre true ++ false :: pr rest ++ (F [] ) ∧
      F (List.replicate i false ++ true :: rest) = alt true pre ++ true :: pr rest ++ F [] ∧ fl true pre = a))
    (n v : Nat) (hv : v + 1 < 2 ^ n) (R : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    Reaches (onL (dw (F (bin n v)) blank) R q) ⟨dw (F (bin n (v + 1))) blank, R, ae a⟩ := by
  obtain ⟨i, rest, e1, e2⟩ := bin_inc n v hv
  obtain ⟨pre, f1, f2, fa⟩ := hF i rest
  rw [e1, e2, f1, f2, ← fa]
  have h := inc_zero pre (pr rest ++ F []) blank R q hq
  simp only [List.append_assoc, List.cons_append] at h ⊢
  exact ⟨_, h⟩

theorem inc_A (n v : Nat) (hv : v + 1 < 2 ^ n) (R : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    Reaches (onL (dw (fA (bin n v)) blank) R q) ⟨dw (fA (bin n (v + 1))) blank, R, ae true⟩ :=
  inc_form fA true (fun i rest => ⟨2 * i, by rw [fA_ones_zero]; simp [fA], by rw [fA_zeros_one]; simp [fA], fl_even true i⟩) n v hv R q hq

theorem inc_B (n v : Nat) (hv : v + 1 < 2 ^ n) (R : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    Reaches (onL (dw (fB (bin n v)) blank) R q) ⟨dw (fB (bin n (v + 1))) blank, R, ae true⟩ :=
  inc_form fB true (fun i rest => ⟨2 * i, by simp only [fB]; rw [fA_ones_zero]; simp [fA], by simp only [fB]; rw [fA_zeros_one]; simp [fA], fl_even true i⟩)
    n v hv R q hq

theorem inc_A' (n v : Nat) (hv : v + 1 < 2 ^ n) (R : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    Reaches (onL (dw (fA' (bin n v)) blank) R q) ⟨dw (fA' (bin n (v + 1))) blank, R, ae false⟩ :=
  inc_form fA' false (fun i rest => ⟨2 * i + 1, by simp [fA', pr_ones_zero, pr], by simp [fA', pr_zeros_one, pr],
    fl_odd true i⟩) n v hv R q hq

theorem inc_B' (n v : Nat) (hv : v + 1 < 2 ^ n) (R : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    Reaches (onL (dw (fB' (bin n v)) blank) R q) ⟨dw (fB' (bin n (v + 1))) blank, R, ae false⟩ :=
  inc_form fB' false (fun i rest => ⟨2 * i + 1, by simp [fB', pr_ones_zero, pr], by simp [fB', pr_zeros_one, pr],
    fl_odd true i⟩) n v hv R q hq

/-! ## An epoch of L -/

/-- The state in which the `k`-th bounce of the epoch of width `w` enters the window. -/
def mode (w k : Nat) : St := if k < 3 * 2 ^ w ∨ 6 * 2 ^ w ≤ k then .A else .E

/-- L at the E→A flip of width `w`. -/
def Lf (w : Nat) : Tape := dw (fA (bin (w + 1) (2 ^ w))) blank

section
variable (w : Nat) (P : Nat → Tape → Prop)
  (H : ∀ k R, k < 6 * 2 ^ w → P k R → ∃ R', RB (mode w k) R R' ∧ P (k + 1) R')
include H

/-- One bounce and the move of L after it. -/
theorem round {X Y : Tape} {s : St} (k : Nat) (hk : k < 6 * 2 ^ w) (R : Tape) (hP : P k R)
    (hL : ∀ R q, (q = St.B ∨ q = St.D) → Reaches (onL X R q) ⟨Y, R, s⟩) :
    ∃ R', P (k + 1) R' ∧ Reaches ⟨X, R, mode w k⟩ ⟨Y, R', s⟩ := by
  obtain ⟨R', hB, hP'⟩ := H k R hk hP
  obtain ⟨k1, q, hq, h1⟩ := hB X
  exact ⟨R', hP', (Reaches.trans ⟨k1, h1⟩ (hL R' q hq))⟩

/-- A run of `d` bounces inside one phase. -/
theorem run (F : List Bool → List Bool) (a : Bool) (n : Nat)
    (hinc : ∀ v, v + 1 < 2 ^ n → ∀ R q, (q = St.B ∨ q = St.D) →
      Reaches (onL (dw (F (bin n v)) blank) R q) ⟨dw (F (bin n (v + 1))) blank, R, ae a⟩) :
    ∀ d k v R, v + d < 2 ^ n → k + d ≤ 6 * 2 ^ w → (∀ j, k < j → j ≤ k + d → mode w j = ae a) → P k R →
      ∃ R', P (k + d) R' ∧ Reaches ⟨dw (F (bin n v)) blank, R, mode w k⟩ ⟨dw (F (bin n (v + d))) blank, R', mode w (k + d)⟩ := by
  intro d
  induction d with
  | zero => intro k v R _ _ _ hP; exact ⟨R, hP, Reaches.refl _⟩
  | succ d ih =>
    intro k v R hv hk hm hP
    obtain ⟨R1, hP1, h1⟩ := ih k v R (by omega) (by omega) (fun j a b => hm j a (by omega)) hP
    obtain ⟨R2, hP2, h2⟩ := round w P H (k + d) (by omega) R1 hP1 (hinc (v + d) (by omega))
    rw [← hm (k + d + 1) (by omega) (by omega)] at h2
    exact ⟨R2, hP2, h1.trans h2⟩

/-- **L's law**: from the flip of width `w`, the first `3·2^w` bounces are entered in A and the next `3·2^w` in E;
then L is at the flip of width `w + 1`. -/
theorem epoch_L (R0 : Tape) (h0 : P 0 R0) :
    ∃ R, P (6 * 2 ^ w) R ∧ Reaches ⟨Lf w, R0, .A⟩ ⟨Lf (w + 1), R, .A⟩ := by
  have hN : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hN2 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
  have hN3 : 2 ^ (w + 1 + 1) = 2 * 2 ^ (w + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have mA : ∀ j, j < 3 * 2 ^ w → mode w j = .A := fun j h => by simp [mode, h]
  have mE : ∀ j, 3 * 2 ^ w ≤ j → j < 6 * 2 ^ w → mode w j = .E := fun j h1 h2 => by
    simp only [mode]; split
    · exfalso; omega
    · rfl
  have e1 : 2 ^ w + (2 ^ w - 1) = 2 ^ (w + 1) - 1 := by omega
  -- phase A
  obtain ⟨R1, P1, r1⟩ := run w P H fA true (w + 1) (inc_A (w + 1)) (2 ^ w - 1) 0 (2 ^ w) R0 (by omega) (by omega)
    (fun j _ b => by rw [mA j (by omega)]; rfl) h0
  rw [e1, bin_ones, List.replicate_succ, mA 0 (by omega), mA _ (by omega)] at r1
  obtain ⟨R2, P2, r2⟩ := round w P H (0 + (2 ^ w - 1)) (by omega) R1 P1
    (fun R q hq => ⟨_, ovf_A w R q hq⟩)
  rw [mA _ (by omega)] at r2
  -- phase B
  have e2 : 0 + (2 ^ w - 1) + 1 = 2 ^ w := by omega
  rw [e2] at P2
  have f2 : false :: pr (List.replicate w false) ++ [false] = fB (bin (w + 1) 0) := by
    rw [bin_zero]; rfl
  rw [f2] at r2
  obtain ⟨R3, P3, r3⟩ := run w P H fB true (w + 1) (inc_B (w + 1)) (2 ^ (w + 1) - 1) (2 ^ w) 0 R2 (by omega)
    (by omega) (fun j _ b => by rw [mA j (by omega)]; rfl) P2
  rw [Nat.zero_add, bin_ones, List.replicate_succ, mA (2 ^ w) (by omega), mA _ (by omega)] at r3
  obtain ⟨R4, P4, r4⟩ := round w P H (2 ^ w + (2 ^ (w + 1) - 1)) (by omega) R3 P3
    (fun R q hq => ⟨_, ovf_B w R q hq⟩)
  rw [mA _ (by omega)] at r4
  -- phase A'
  have e4 : 2 ^ w + (2 ^ (w + 1) - 1) + 1 = 3 * 2 ^ w := by omega
  rw [e4] at P4
  have f4 : pr (List.replicate w false ++ [true]) = fA' (bin (w + 1) (2 ^ w)) := by rw [bin_top]; rfl
  rw [f4] at r4
  obtain ⟨R5, P5, r5⟩ := run w P H fA' false (w + 1) (inc_A' (w + 1)) (2 ^ w - 1) (3 * 2 ^ w) (2 ^ w) R4
    (by omega) (by omega) (fun j a b => by rw [mE j (by omega) (by omega)]; rfl) P4
  rw [e1, bin_ones, mE (3 * 2 ^ w) (by omega) (by omega), mE _ (by omega) (by omega)] at r5
  obtain ⟨R6, P6, r6⟩ := round w P H (3 * 2 ^ w + (2 ^ w - 1)) (by omega) R5 P5
    (fun R q hq => ⟨_, ovf_A' w R q hq⟩)
  rw [mE _ (by omega) (by omega)] at r6
  -- phase B'
  have e6 : 3 * 2 ^ w + (2 ^ w - 1) + 1 = 4 * 2 ^ w := by omega
  rw [e6] at P6
  have f6 : pr (List.replicate (w + 1) false) ++ [false] = fB' (bin (w + 1) 0) := by rw [bin_zero]; rfl
  rw [f6] at r6
  obtain ⟨R7, P7, r7⟩ := run w P H fB' false (w + 1) (inc_B' (w + 1)) (2 ^ (w + 1) - 1) (4 * 2 ^ w) 0 R6
    (by omega) (by omega) (fun j a b => by rw [mE j (by omega) (by omega)]; rfl) P6
  rw [Nat.zero_add, bin_ones, mE (4 * 2 ^ w) (by omega) (by omega), mE _ (by omega) (by omega)] at r7
  obtain ⟨R8, P8, r8⟩ := round w P H (4 * 2 ^ w + (2 ^ (w + 1) - 1)) (by omega) R7 P7
    (fun R q hq => ⟨_, ovf_B' w R q hq⟩)
  rw [mE _ (by omega) (by omega)] at r8
  have e8 : 4 * 2 ^ w + (2 ^ (w + 1) - 1) + 1 = 6 * 2 ^ w := by omega
  rw [e8] at P8
  have f8 : false :: pr (List.replicate w false ++ [true]) = fA (bin (w + 1 + 1) (2 ^ (w + 1))) := by
    rw [bin_top]; rfl
  rw [f8] at r8
  exact ⟨R8, P8, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans r8))))))⟩

end

end H154101
