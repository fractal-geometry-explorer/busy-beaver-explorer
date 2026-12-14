import Phase
import Junction

/-!
# The end of a rebuild: ticks across the junction

After the reading of a rebuild the up-counter is `A` (aligned with the gap) below the untouched top part `1 T` of the
old counter, whose cells are one cell short at the bottom: the junction `10` instead of the digit `100` (`Jt T`).
-/

namespace H14216

open TM

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

local notation "rf" => List.replicate

/-- `c` reaches `c'`. -/
def Reach (c c' : Config) : Prop := ∃ s, steps s c = some c'

theorem Reach.trans {a b c : Config} : Reach a b → Reach b c → Reach a c
  | ⟨s₁, h₁⟩, ⟨s₂, h₂⟩ => ⟨s₁ + s₂, steps_seq H14216.trans h₁ h₂⟩

theorem reach_scongr {a a' b b' : Config} {s : Nat} (h : steps s a = some b) (ha : a = a') (hb : b = b') :
    Reach a' b' := ⟨s, ha ▸ hb ▸ h⟩

theorem encU_append (a b : List Bool) (L : Tape) : encU (a ++ b) L = encU a (encU b L) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [encU, ih]

theorem encU_rf (w : Nat) (b : Bool) (L : Tape) : encU (rf w b) L = rep w (dU b) L := by
  induction w with
  | zero => rfl
  | succ w ih => rw [List.replicate_succ, encU, ih]; rfl

theorem encV_append (a b : List Bool) (R : Tape) : encV (a ++ b) R = encV a (encV b R) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [encV, ih]

/-! ## Bit lists -/

theorem val_append (a b : List Bool) : val (a ++ b) = val a + 2 ^ a.length * val b := by
  induction a with
  | nil => simp [val]
  | cons x a ih =>
    have e : 2 ^ (a.length + 1) * val b = 2 * (2 ^ a.length * val b) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]
    cases x <;> simp [val, ih, e] <;> omega

theorem val_rf_false (w : Nat) : val (rf w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, val, ih]

theorem val_rf_true (w : Nat) : val (rf w true) + 1 = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, val, Nat.pow_succ]; omega

theorem val_inj : ∀ u v : List Bool, u.length = v.length → val u = val v → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: u, b :: v, h, hv => by
    have hl : u.length = v.length := by simpa using h
    cases a <;> cases b <;> simp [val] at hv
    · rw [val_inj u v hl (by omega)]
    · omega
    · omega
    · rw [val_inj u v hl (by omega)]

theorem ones_of_val (x : List Bool) (w : Nat) (hl : x.length = w) (hv : val x + 1 = 2 ^ w) : x = rf w true :=
  val_inj _ _ (by simp [hl]) (by have := val_rf_true w; omega)

theorem inc_rt (a : Nat) (x : List Bool) : inc (rf a true ++ x) = rf a false ++ inc x := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, inc, ih]

theorem lead_split (b : Bool) : ∀ X : List Bool, ∃ t Xr, X = rf t b ++ Xr ∧ (Xr = [] ∨ ∃ Z, Xr = (!b) :: Z)
  | [] => ⟨0, [], rfl, Or.inl rfl⟩
  | x :: xs => by
    by_cases hx : x = b
    · obtain ⟨t, Xr, h1, h2⟩ := lead_split b xs
      exact ⟨t + 1, Xr, by rw [hx, h1, List.replicate_succ, List.cons_append], h2⟩
    · refine ⟨0, x :: xs, rfl, Or.inr ⟨xs, ?_⟩⟩
      cases x <;> cases b <;> simp_all

theorem encU_pad (X : List Bool) (k : Nat) : encU (X ++ rf k false) blank = encU X blank := by
  rw [encU_append, encU_rf]
  have : rep k (dU false) blank = blank := by
    induction k with
    | zero => rfl
    | succ k ih => rw [rep_succ, ih]; simp only [dU, app, cons_false_blank]
  rw [this]

theorem val_pad (X : List Bool) (k : Nat) : val (X ++ rf k false) = val X := by
  rw [val_append, val_rf_false]; simp

/-- The top part above the junction: the cells `10` of its lowest digit 1, then the digits `T` above it. -/
def Jt (T : List Bool) : Tape := cons false (cons true (encU T blank))

theorem rep_succ_r (w : List Bool) : ∀ (n : Nat) (s : Tape), rep (n + 1) w s = rep n w (app w s)
  | 0, _ => rfl
  | n + 1, s => by rw [rep_succ, rep_succ_r w n s]; rfl

theorem encV_rf (w : Nat) (b : Bool) (R : Tape) : encV (rf w b) R = rep w (dV b) R := by
  induction w with
  | zero => rfl
  | succ w ih => rw [List.replicate_succ, encV, ih]; rfl

/-- A carry across the junction: A = 1^w, the top part 1 1^j 0 0^z 1 T2. The digits up to the written 1 and the zeros
above it become aligned with the gap; the junction moves up to the next 1. -/
theorem jcarry_mid (H : List Bool) (hH : IsHdr H) (w j z : Nat) (T2 v : List Bool) (hv : true ∈ v) (R : Tape) :
    Reach (tcfg H (rf w true) v (Jt (rf j true ++ false :: rf z false ++ true :: T2)) R)
      (tcfg H (rf w false ++ false :: rf j false ++ true :: rf z false) (dec v) (Jt T2) R) := by
  obtain ⟨i, v', rfl, hd⟩ := split_dec v hv
  rw [hd]
  rcases hH with rfl | rfl | rfl | rfl
  · rcases i with _ | i
    · rcases w with _ | w
      · rcases z with _ | z
        · exact reach_scongr (j0_mid_odd j (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j0_midz_odd j z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · rcases z with _ | z
        · exact reach_scongr (j0_midw_odd j w (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j0_midzw_odd j w z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
    · rcases w with _ | w
      · rcases z with _ | z
        · exact reach_scongr (j0_mid_even i j (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j0_midz_even i j z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · rcases z with _ | z
        · exact reach_scongr (j0_midw_even i j w (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j0_midzw_even i j w z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
  · rcases i with _ | i
    · rcases w with _ | w
      · rcases z with _ | z
        · exact reach_scongr (j1_mid_odd j (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j1_midz_odd j z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · rcases z with _ | z
        · exact reach_scongr (j1_midw_odd j w (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j1_midzw_odd j w z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
    · rcases w with _ | w
      · rcases z with _ | z
        · exact reach_scongr (j1_mid_even i j (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j1_midz_even i j z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · rcases z with _ | z
        · exact reach_scongr (j1_midw_even i j w (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j1_midzw_even i j w z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
  · rcases i with _ | i
    · rcases w with _ | w
      · rcases z with _ | z
        · exact reach_scongr (j2_mid_odd j (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j2_midz_odd j z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · rcases z with _ | z
        · exact reach_scongr (j2_midw_odd j w (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j2_midzw_odd j w z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
    · rcases w with _ | w
      · rcases z with _ | z
        · exact reach_scongr (j2_mid_even i j (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j2_midz_even i j z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · rcases z with _ | z
        · exact reach_scongr (j2_midw_even i j w (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j2_midzw_even i j w z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
  · rcases i with _ | i
    · rcases w with _ | w
      · rcases z with _ | z
        · exact reach_scongr (j3_mid_odd j (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j3_midz_odd j z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · rcases z with _ | z
        · exact reach_scongr (j3_midw_odd j w (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j3_midzw_odd j w z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
    · rcases w with _ | w
      · rcases z with _ | z
        · exact reach_scongr (j3_mid_even i j (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j3_midz_even i j z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · rcases z with _ | z
        · exact reach_scongr (j3_midw_even i j w (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
        · exact reach_scongr (j3_midzw_even i j w z (encU T2 blank) (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])

/-- A carry across the junction out of the top part 1 1^j: the whole counter is aligned again, 2^(w+j+1). -/
theorem jcarry_top (H : List Bool) (hH : IsHdr H) (w j : Nat) (v : List Bool) (hv : true ∈ v) (R : Tape) :
    Reach (tcfg H (rf w true) v (Jt (rf j true)) R)
      (tcfg H (rf w false ++ false :: rf j false ++ [true]) (dec v) blank R) := by
  obtain ⟨i, v', rfl, hd⟩ := split_dec v hv
  rw [hd]
  rcases hH with rfl | rfl | rfl | rfl
  · rcases i with _ | i
    · rcases w with _ | w
      · exact reach_scongr (j0_top_odd j (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · exact reach_scongr (j0_topw_odd j w (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
    · rcases w with _ | w
      · exact reach_scongr (j0_top_even i j (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · exact reach_scongr (j0_topw_even i j w (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
  · rcases i with _ | i
    · rcases w with _ | w
      · exact reach_scongr (j1_top_odd j (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · exact reach_scongr (j1_topw_odd j w (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
    · rcases w with _ | w
      · exact reach_scongr (j1_top_even i j (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · exact reach_scongr (j1_topw_even i j w (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
  · rcases i with _ | i
    · rcases w with _ | w
      · exact reach_scongr (j2_top_odd j (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · exact reach_scongr (j2_topw_odd j w (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
    · rcases w with _ | w
      · exact reach_scongr (j2_top_even i j (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · exact reach_scongr (j2_topw_even i j w (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
  · rcases i with _ | i
    · rcases w with _ | w
      · exact reach_scongr (j3_top_odd j (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · exact reach_scongr (j3_topw_odd j w (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
    · rcases w with _ | w
      · exact reach_scongr (j3_top_even i j (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])
      · exact reach_scongr (j3_topw_even i j w (encV v' R)) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r]) (by simp only [tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, dU, dV, app, hdr0, hdr1, hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, rot_000, rot_01, List.replicate_zero, rep_succ_r])

/-! ## The ticks to the end of the rebuild -/

/-- The run ends at the aligned counter 2^m (the carry left the top part `1 1^j`); then the rest of V is added. -/
theorem jtop_finish (H : List Bool) (hH : IsHdr H) (R : Tape) (K w j : Nat) (v : List Bool) (hv : true ∈ v)
    (hK : w + 1 + j < K) (hs : 2 ^ (w + 1 + j) + val v ≤ 2 ^ K) :
    ∃ u, Reach (tcfg H (rf w true) v (Jt (rf j true)) R) (tcfg H u (rf v.length false) blank R) ∧
      u.length = K ∧ val u + 1 = 2 ^ (w + 1 + j) + val v := by
  have h1 := jcarry_top H hH w j v hv R
  have hd := val_dec v hv
  have hld := length_dec v
  have e : rf w false ++ false :: rf j false ++ [true] = rf (w + 1 + j) false ++ [true] := by
    rw [show w + 1 + j = w + (1 + j) by omega, ← List.replicate_append_replicate, ← List.replicate_append_replicate]; simp
  rw [e] at h1
  have hvl : val (rf (w + 1 + j) false ++ [true] ++ rf (K - (w + 1 + j) - 1) false) = 2 ^ (w + 1 + j) := by
    rw [val_pad, val_append, val_rf_false]; simp [val]
  have hl0 : (rf (w + 1 + j) false ++ [true] ++ rf (K - (w + 1 + j) - 1) false).length = K := by simp; omega
  obtain ⟨u, s, hs2, hul, huv⟩ := phase_to_zero H hH (rf (w + 1 + j) false ++ [true] ++ rf (K - (w + 1 + j) - 1) false)
    (dec v) blank R (by rw [hvl, hl0]; omega)
  refine ⟨u, h1.trans ⟨s, ?_⟩, by omega, by omega⟩
  rw [hld] at hs2
  simpa only [tcfg, encU_pad] using hs2

/-- One round of `jphase`: fill A, carry across the junction, and either finish or go on with a shorter top part. -/
theorem jphase_step (H : List Bool) (hH : IsHdr H) (R : Tape) (K : Nat) (A T v : List Bool)
    (h1 : 2 ^ (A.length + 1 + T.length) ≤ val (A ++ true :: T) + val v)
    (h2 : val (A ++ true :: T) + val v < 2 ^ K) (h3 : A.length + 1 + T.length < K)
    (IH : ∀ A2 T2 v2 : List Bool, T2.length < T.length →
      2 ^ (A2.length + 1 + T2.length) ≤ val (A2 ++ true :: T2) + val v2 →
      val (A2 ++ true :: T2) + val v2 < 2 ^ K → A2.length + 1 + T2.length < K →
      ∃ u, Reach (tcfg H A2 v2 (Jt T2) R) (tcfg H u (rf v2.length false) blank R) ∧ u.length = K ∧
        val u = val (A2 ++ true :: T2) + val v2) :
    ∃ u, Reach (tcfg H A v (Jt T) R) (tcfg H u (rf v.length false) blank R) ∧ u.length = K ∧
      val u = val (A ++ true :: T) + val v := by
  have hX : val (A ++ true :: T) = val A + 2 ^ A.length * (1 + 2 * val T) := by
    rw [val_append]; simp [val]
  have hA := val_lt A
  have hT := val_lt T
  have hP : 2 ^ (A.length + 1 + T.length) = 2 ^ A.length * 2 * 2 ^ T.length := by
    rw [Nat.pow_add, Nat.pow_succ]
  -- the ticks that fill A
  have hfill : 2 ^ A.length * 2 * (1 + val T) ≤ 2 ^ A.length * 2 * 2 ^ T.length :=
    Nat.mul_le_mul_left _ (by omega)
  have hk : 2 ^ A.length - 1 - val A + 1 ≤ val v := by
    rw [hX, hP] at h1
    have : 2 ^ A.length * (1 + 2 * val T) + 2 ^ A.length = 2 ^ A.length * 2 * (1 + val T) := by grind
    omega
  obtain ⟨A1, v1, s, hs, hl1, hlv1, hvA1, hvv1⟩ := phase H hH A v (Jt T) R (2 ^ A.length - 1 - val A) (by omega)
    (by omega)
  have hA1 : A1 = rf A.length true := ones_of_val A1 A.length hl1 (by omega)
  subst hA1
  have hv1 : true ∈ v1 := mem_true_of_pos v1 (by omega)
  have hd := val_dec v1 hv1
  have hld := length_dec v1
  obtain ⟨j, Xr, rfl, hXr⟩ := lead_split true T
  rcases hXr with rfl | ⟨Z, rfl⟩
  · -- the carry leaves the top
    simp only [List.append_nil] at *
    obtain ⟨u, hR, hul, huv⟩ := jtop_finish H hH R K A.length j v1 hv1 (by simp at h3; omega) (by
      have := val_rf_true j
      rw [hX] at h2; simp at h2 hT ⊢
      have e : 2 ^ (A.length + 1 + j) = 2 ^ A.length * 2 * 2 ^ j := by rw [Nat.pow_add, Nat.pow_succ]
      rw [e]
      have : 2 ^ A.length * (1 + 2 * val (rf j true)) + 2 ^ A.length = 2 ^ A.length * 2 * 2 ^ j := by grind
      omega)
    rw [hlv1] at hR
    refine ⟨u, Reach.trans ⟨s, hs⟩ hR, hul, ?_⟩
    rw [hlv1] at *
    have := val_rf_true j
    rw [hX]; simp only [List.length_replicate] at *
    have e : 2 ^ (A.length + 1 + j) = 2 ^ A.length * 2 * 2 ^ j := by rw [Nat.pow_add, Nat.pow_succ]
    have : 2 ^ A.length * (1 + 2 * val (rf j true)) + 2 ^ A.length = 2 ^ A.length * 2 * 2 ^ j := by grind
    omega
  · simp only [Bool.not_true] at *
    obtain ⟨z, Zr, rfl, hZr⟩ := lead_split false Z
    rcases hZr with rfl | ⟨T2, rfl⟩
    · -- only zeros above: the same cells as the top part 1 1^j
      simp only [List.append_nil] at *
      have eJ : Jt (rf j true ++ false :: rf z false) = Jt (rf j true) := by
        simp only [Jt]; rw [show rf j true ++ false :: rf z false = rf j true ++ rf (z + 1) false by simp [List.replicate_succ],
          encU_pad]
      have eV : val (rf j true ++ false :: rf z false) = val (rf j true) := by
        rw [show rf j true ++ false :: rf z false = rf j true ++ rf (z + 1) false by simp [List.replicate_succ], val_pad]
      rw [eJ] at hs ⊢
      have hTl : (rf j true ++ false :: rf z false).length = j + 1 + z := by simp; omega
      obtain ⟨u, hR, hul, huv⟩ := jtop_finish H hH R K A.length j v1 hv1 (by rw [hTl] at h3; omega) (by
        have := val_rf_true j
        rw [hX, eV] at h2
        have e : 2 ^ (A.length + 1 + j) = 2 ^ A.length * 2 * 2 ^ j := by rw [Nat.pow_add, Nat.pow_succ]
        rw [e]
        have : 2 ^ A.length * (1 + 2 * val (rf j true)) + 2 ^ A.length = 2 ^ A.length * 2 * 2 ^ j := by grind
        have : 2 ^ (A.length + 1 + j) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by rw [hTl] at h3; omega)
        omega)
      rw [hlv1] at hR
      refine ⟨u, Reach.trans ⟨s, hs⟩ hR, hul, ?_⟩
      rw [hlv1] at *
      have := val_rf_true j
      rw [hX, eV]
      have e : 2 ^ (A.length + 1 + j) = 2 ^ A.length * 2 * 2 ^ j := by rw [Nat.pow_add, Nat.pow_succ]
      have : 2 ^ A.length * (1 + 2 * val (rf j true)) + 2 ^ A.length = 2 ^ A.length * 2 * 2 ^ j := by grind
      omega
    · -- the junction moves up to the next 1
      simp only [Bool.not_false] at *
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
      obtain ⟨u, hR, hul, huv⟩ := IH _ T2 (dec v1) (by simp; omega) (by rw [hl2, hvi]; omega)
        (by rw [hvi]; omega) (by rw [hl2]; omega)
      refine ⟨u, Reach.trans ⟨s, hs⟩ (hR1.trans ?_), hul, by rw [huv, hvi]; omega⟩
      rw [hld, hlv1] at hR; simpa only [List.append_assoc, List.cons_append] using hR

/-- **The end of a rebuild.**  From the junction form (aligned low part A, top part `1 T`), if V is large enough to
carry out of the top (2^m ≤ X + V, m the width, X the counter's value) the machine reaches the aligned counter with
V = 0: the up-counter is X + V, written with K digits. -/
theorem jphase (H : List Bool) (hH : IsHdr H) (R : Tape) (K : Nat) : ∀ (n : Nat) (A T v : List Bool),
    T.length ≤ n → 2 ^ (A.length + 1 + T.length) ≤ val (A ++ true :: T) + val v →
    val (A ++ true :: T) + val v < 2 ^ K → A.length + 1 + T.length < K →
    ∃ u, Reach (tcfg H A v (Jt T) R) (tcfg H u (rf v.length false) blank R) ∧ u.length = K ∧
      val u = val (A ++ true :: T) + val v := by
  intro n
  induction n with
  | zero =>
    intro A T v hT h1 h2 h3
    obtain rfl : T = [] := List.length_eq_zero_iff.mp (by omega)
    exact jphase_step H hH R K A [] v h1 h2 h3 (fun A2 T2 v2 hT2 => by simp at hT2)
  | succ n ih =>
    intro A T v hT h1 h2 h3
    exact jphase_step H hH R K A T v h1 h2 h3 (fun A2 T2 v2 hT2 => ih A2 T2 v2 (by omega))

end H14216
