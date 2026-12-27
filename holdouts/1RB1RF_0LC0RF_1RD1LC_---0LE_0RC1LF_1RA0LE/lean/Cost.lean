import Sweep

/-! # Exact step counts of the frame map, and long runs with whole sweeps at once

`Phases.lean` proves that each case of the frame map `next` is a run of the machine (`next_sound`, with some
positive number of steps). Here every case gets its exact step count, `cost p`, taken from its piece in
`Pieces.lean` (`next_cost`), and the sweep of `Sweep.lean` gets its count too: k sweep steps from
`e L (J + 1 + k) (R + 1 + 2k)` take 2k² + (4J + 12)k steps (`sweep_cost`). `go` follows the orbit from `Ph.g 0 1`
(step 6 of the run from blank tape), jumps every sweep as far as it goes (`jump`), and adds up the counts;
`runs_of_go` turns the total into a run of the machine from blank tape. `Long.lean` evaluates it far, with
compiled code. -/

namespace H151878

open TM

set_option linter.unusedVariables false in
/-- The step count of each case of `next` (the count of its piece in `Pieces.lean`; 0 where `next` is `none`). -/
def cost : Ph → Nat
  | .e l 0 0 => 0
  | .e 0 0 1 => 4
  | .e 0 0 (r + 2) => 4
  | .e (l + 1) 0 1 => 2 * l + 18
  | .e (l + 1) 0 2 => 2 * l + 22
  | .e (l + 1) 0 (r + 3) => 8
  | .e 0 1 0 => 4
  | .e (l + 1) 1 0 => 2 * l + 18
  | .e l (j + 2) 0 => 2 * j + 11
  | .e l 1 1 => 11
  | .e l (j + 2) 1 => 2 * j + 13
  | .e l 1 (r + 2) => 9
  | .e l (j + 2) (r + 2) => 2 * j + 11
  | .E l 0 0 => 0
  | .E l 0 1 => 2 * l + 17
  | .E l 0 2 => 2 * l + 21
  | .E l 0 (r + 3) => 8
  | .E l 1 0 => 2 * l + 17
  | .E l (j + 2) 0 => 2 * j + 11
  | .E l 1 1 => 11
  | .E l (j + 2) 1 => 2 * j + 13
  | .E l 1 (r + 2) => 9
  | .E l (j + 2) (r + 2) => 2 * j + 11
  | .f l 0 => 2 * l + 8
  | .f 0 1 => 0
  | .f (l + 1) 1 => 2 * l + 3
  | .f 0 (r + 2) => 1
  | .f (l + 1) (r + 2) => 2 * l + 3
  | .F l 0 => 2 * l + 9
  | .F l 1 => 2 * l + 2
  | .F 0 (r + 2) => 2
  | .F (l + 1) (r + 2) => 2 * l + 4
  | .g j 0 => 4 * j + 8
  | .g j 1 => 4 * j + 12
  | .g j (r + 2) => 2 * j + 2
  | .h 0 m 0 => 2 * m + 8
  | .h (l + 1) m 0 => 2
  | .h l 0 1 => 0
  | .h l (m + 1) 1 => 2 * m + 3
  | .h l 0 (r + 2) => 1
  | .h l (m + 1) (r + 2) => 2 * m + 3
  | .H 0 m 0 => 2 * m + 9
  | .H 0 m 1 => 2 * m + 2
  | .H 0 0 (r + 2) => 2
  | .H 0 (m + 1) (r + 2) => 2 * m + 4
  | .H (l + 1) m 0 => 2
  | .H (l + 1) m 1 => 2 * l + 6 * m + 16
  | .H (l + 1) m 2 => 2 * l + 6 * m + 20
  | .H (l + 1) 0 (r + 3) => 6
  | .H (l + 1) (m + 1) (r + 3) => 4 * m + 10
  | .i l m 0 => 2
  | .i l 0 1 => 0
  | .i l (m + 1) 1 => 2 * m + 3
  | .i l 0 (r + 2) => 1
  | .i l (m + 1) (r + 2) => 2 * m + 3
  | .I l m 0 => 2
  | .I l m 1 => 2 * l + 6 * m + 15
  | .I l m 2 => 2 * l + 6 * m + 19
  | .I l 0 (r + 3) => 6
  | .I l (m + 1) (r + 3) => 4 * m + 10
  | .k l 0 => 0
  | .k l 1 => 2 * l + 5
  | .k l (m + 2) => 2 * l + m + 6
  | .K l 0 => 0
  | .K l 1 => 2 * l + 6
  | .K l (m + 2) => 2 * l + m + 7

macro "cpiece" t:term:max : tactic =>
  `(tactic| focus
    simp only [next, Option.some.injEq] at *
    subst_vars
    simp only [Ph.cfg, Fre, FrE, Frf, FrF, Frg, Frh, FrH, Fri, FrI, Frk, FrK, cost]
    exact steps_eq_of ($t) (cfg_eq (by tape_eq) (by tape_eq)) (cfg_eq (by tape_eq) (by tape_eq)))

/-- **Every case of the frame map with its exact step count.** -/
theorem next_cost : ∀ p p', next p = some p' → steps (cost p) p.cfg = some p'.cfg
  | .e l 0 0, _, h => by simp [next] at h
  | .e 0 0 1, _, h => by cpiece pc_e1
  | .e 0 0 (r + 2), _, h => by cpiece (pc_e2 r)
  | .e (l + 1) 0 1, _, h => by cpiece (pc_e3 l)
  | .e (l + 1) 0 2, _, h => by cpiece (pc_e4 l)
  | .e (l + 1) 0 (r + 3), _, h => by cpiece (pc_e5 l r)
  | .e 0 1 0, _, h => by cpiece pc_e6
  | .e (l + 1) 1 0, _, h => by cpiece (pc_e7 l)
  | .e l (j + 2) 0, _, h => by cpiece (pc_e8 j l)
  | .e l 1 1, _, h => by cpiece (pc_e9a l)
  | .e l (j + 2) 1, _, h => by cpiece (pc_e9b j l)
  | .e l 1 (r + 2), _, h => by cpiece (pc_e10a l r)
  | .e l (j + 2) (r + 2), _, h => by cpiece (pc_e10b j l r)
  | .E l 0 0, _, h => by simp [next] at h
  | .E l 0 1, _, h => by cpiece (pc_E1 l)
  | .E l 0 2, _, h => by cpiece (pc_E2 l)
  | .E l 0 (r + 3), _, h => by cpiece (pc_E3 l r)
  | .E l 1 0, _, h => by cpiece (pc_E4 l)
  | .E l (j + 2) 0, _, h => by cpiece (pc_E5 j l)
  | .E l 1 1, _, h => by cpiece (pc_E6a l)
  | .E l (j + 2) 1, _, h => by cpiece (pc_E6b j l)
  | .E l 1 (r + 2), _, h => by cpiece (pc_E7a l r)
  | .E l (j + 2) (r + 2), _, h => by cpiece (pc_E7b j l r)
  | .f l 0, _, h => by cpiece (pc_f0 l)
  | .f 0 1, _, h => by simp [next] at h
  | .f (l + 1) 1, _, h => by cpiece (pc_f2 l)
  | .f 0 (r + 2), _, h => by cpiece (pc_f3a r)
  | .f (l + 1) (r + 2), _, h => by cpiece (pc_f3b l r)
  | .F l 0, _, h => by cpiece (pc_F0 l)
  | .F l 1, _, h => by cpiece (pc_F1 l)
  | .F 0 (r + 2), _, h => by cpiece (pc_F2a r)
  | .F (l + 1) (r + 2), _, h => by cpiece (pc_F2b l r)
  | .g j 0, _, h => by cpiece (pc_g0 j)
  | .g j 1, _, h => by cpiece (pc_g1 j)
  | .g j (r + 2), _, h => by cpiece (pc_g2 j r)
  | .h 0 m 0, _, h => by cpiece (pc_h0 m)
  | .h (l + 1) m 0, _, h => by cpiece (pc_h1 l m)
  | .h l 0 1, _, h => by simp [next] at h
  | .h l (m + 1) 1, _, h => by cpiece (pc_h3 l m)
  | .h l 0 (r + 2), _, h => by cpiece (pc_h4a l r)
  | .h l (m + 1) (r + 2), _, h => by cpiece (pc_h4b l m r)
  | .H 0 m 0, _, h => by cpiece (pc_H0 m)
  | .H 0 m 1, _, h => by cpiece (pc_H1 m)
  | .H 0 0 (r + 2), _, h => by cpiece (pc_H2a r)
  | .H 0 (m + 1) (r + 2), _, h => by cpiece (pc_H2b m r)
  | .H (l + 1) m 0, _, h => by cpiece (pc_H3 l m)
  | .H (l + 1) m 1, _, h => by cpiece (pc_H4 l m)
  | .H (l + 1) m 2, _, h => by cpiece (pc_H5 l m)
  | .H (l + 1) 0 (r + 3), _, h => by cpiece (pc_H6a l r)
  | .H (l + 1) (m + 1) (r + 3), _, h => by cpiece (pc_H6b l m r)
  | .i l m 0, _, h => by cpiece (pc_i0 l m)
  | .i l 0 1, _, h => by simp [next] at h
  | .i l (m + 1) 1, _, h => by cpiece (pc_i2 l m)
  | .i l 0 (r + 2), _, h => by cpiece (pc_i3a l r)
  | .i l (m + 1) (r + 2), _, h => by cpiece (pc_i3b l m r)
  | .I l m 0, _, h => by cpiece (pc_I0 l m)
  | .I l m 1, _, h => by cpiece (pc_I1 l m)
  | .I l m 2, _, h => by cpiece (pc_I2 l m)
  | .I l 0 (r + 3), _, h => by cpiece (pc_I3a l r)
  | .I l (m + 1) (r + 3), _, h => by cpiece (pc_I3b l m r)
  | .k l 0, _, h => by simp [next] at h
  | .k l 1, _, h => by cpiece (pc_k1 l)
  | .k l (m + 2), _, h => by cpiece (pc_k2 l m)
  | .K l 0, _, h => by simp [next] at h
  | .K l 1, _, h => by cpiece (pc_K1 l)
  | .K l (m + 2), _, h => by cpiece (pc_K2 l m)


/-- One sweep step with its count: two frames, `e L (J + 2) (R + 3)` to `e (L + 2) (J + 1) (R + 1)`. -/
theorem pair_cost (L J R : Nat) :
    steps (4 * J + 14) (Ph.e L (J + 2) (R + 3)).cfg = some (Ph.e (L + 2) (J + 1) (R + 1)).cfg := by
  have h1 := next_cost (Ph.e L (J + 2) (R + 3)) (Ph.h (L + 2) (J + 1) (R + 2)) rfl
  have h2 := next_cost (Ph.h (L + 2) (J + 1) (R + 2)) (Ph.e (L + 2) (J + 1) (R + 1)) rfl
  have e1 : cost (Ph.e L (J + 2) (R + 3)) = 2 * J + 11 := rfl
  have e2 : cost (Ph.h (L + 2) (J + 1) (R + 2)) = 2 * J + 3 := rfl
  rw [e1] at h1
  rw [e2] at h2
  exact steps_congr trans (by omega) (steps_seq trans h1 h2)

/-- **k sweep steps with their count**: 2k frames from `e L (J + 1 + k) (R + 1 + 2k)` to `e (L + 2k) (J + 1) (R + 1)`
in 2k² + (4J + 12)k steps. -/
theorem sweep_cost (k : Nat) : ∀ L J R : Nat,
    steps (2 * k * k + (4 * J + 12) * k) (Ph.e L (J + 1 + k) (R + 1 + 2 * k)).cfg =
      some (Ph.e (L + 2 * k) (J + 1) (R + 1)).cfg := by
  induction k with
  | zero => intro L J R; exact rfl
  | succ k ih =>
    intro L J R
    have h1 := pair_cost L (J + k) (R + 2 * k)
    have h2 := ih (L + 2) J R
    rw [show J + 1 + (k + 1) = J + k + 2 by omega, show R + 1 + 2 * (k + 1) = R + 2 * k + 3 by omega]
    rw [show J + k + 1 = J + 1 + k by omega, show R + 2 * k + 1 = R + 1 + 2 * k by omega] at h1
    rw [show L + 2 + 2 * k = L + 2 * (k + 1) by omega] at h2
    refine steps_congr trans ?_ (steps_seq trans h1 h2)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

/-- A sweep jump: from `e L J R`, as many sweep steps as there are (k = min (J - 1) ((R - 1) / 2)), with their
count; `none` if there is none. -/
def jump : Ph → Option (Ph × Nat)
  | .e L J R =>
    if min (J - 1) ((R - 1) / 2) = 0 then none
    else some (.e (L + 2 * min (J - 1) ((R - 1) / 2)) (J - min (J - 1) ((R - 1) / 2)) (R - 2 * min (J - 1) ((R - 1) / 2)),
      2 * min (J - 1) ((R - 1) / 2) * min (J - 1) ((R - 1) / 2) +
        (4 * (J - 1 - min (J - 1) ((R - 1) / 2)) + 12) * min (J - 1) ((R - 1) / 2))
  | _ => none

theorem jump_cost (p q : Ph) (c : Nat) (h : jump p = some (q, c)) : steps c p.cfg = some q.cfg := by
  cases p with
  | e L J R =>
    simp only [jump] at h
    generalize hk : min (J - 1) ((R - 1) / 2) = k at h
    by_cases h0 : k = 0
    · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h
      cases h
      have hJ : J = (J - 1 - k) + 1 + k := by omega
      have hR : R = (R - 1 - 2 * k) + 1 + 2 * k := by omega
      have h1 := sweep_cost k L (J - 1 - k) (R - 1 - 2 * k)
      rw [← hJ, ← hR, show J - 1 - k + 1 = J - k by omega, show R - 1 - 2 * k + 1 = R - 2 * k by omega] at h1
      exact h1
  | _ => simp [jump] at h

/-! ## Many frames -/

/-- n moves of the frame map from p (a sweep jump where there is one, else one case of `next`), their step counts
added to T; 0 if the map stops (a halt) on the way. -/
def go : Nat → Ph → Nat → Nat
  | 0, _, T => T
  | n + 1, p, T =>
    match jump p with
    | some (q, c) => go n q (T + c)
    | none =>
      match next p with
      | none => 0
      | some q => go n q (T + cost p)

theorem go_sound (n : Nat) : ∀ (p : Ph) (T : Nat), 0 < go n p T →
    ∃ m d, go n p T = T + m ∧ steps m p.cfg = some d := by
  induction n with
  | zero => intro p T _; exact ⟨0, p.cfg, rfl, rfl⟩
  | succ n ih =>
    intro p T hpos
    cases hj : jump p with
    | some qc =>
      obtain ⟨q, c⟩ := qc
      simp only [go, hj] at hpos ⊢
      obtain ⟨m, d, e, hd⟩ := ih q (T + c) hpos
      exact ⟨c + m, d, by rw [e]; omega, steps_seq trans (jump_cost p q c hj) hd⟩
    | none =>
      cases hn : next p with
      | none => simp only [go, hj, hn] at hpos; exact absurd hpos (by decide)
      | some q =>
        simp only [go, hj, hn] at hpos ⊢
        obtain ⟨m, d, e, hd⟩ := ih q (T + cost p) hpos
        exact ⟨cost p + m, d, by rw [e]; omega, steps_seq trans (next_cost p q hn) hd⟩

/-- **A value of `go` is a run of the machine from blank tape** (`Ph.g 0 1` is reached after 6 steps). -/
theorem runs_of_go {n B : Nat} (h : decide (B ≤ go n (Ph.g 0 1) 6) = true) : ∃ d, steps B init = some d := by
  have hB := of_decide_eq_true h
  by_cases h0 : go n (Ph.g 0 1) 6 = 0
  · have : B = 0 := by omega
    subst this
    exact ⟨init, rfl⟩
  · obtain ⟨m, d, e, hd⟩ := go_sound n (Ph.g 0 1) 6 (by omega)
    have h2 := steps_seq trans init_start hd
    exact steps_le trans (a := B) (b := 6 + m - B) (by rw [show B + (6 + m - B) = 6 + m by omega]; exact h2)

end H151878

namespace H151878

open TM

/-- **No halt in the first 996,210,298 steps**: 10,000 moves of the map, evaluated by the kernel (about 4 s). -/
theorem no_halt_kernel : ∃ d, steps 996210298 init = some d := runs_of_go (n := 10000) (by decide +kernel)

end H151878
