import Jump

/-! # Exact step counts of the frame map, and long runs with whole sweeps and zigzags at once

`Phases.lean` proves that each case of the frame map `next` is a run of the machine (`next_sound`, with some
positive number of steps). Here every case gets its exact step count, `cost p`, taken from its pieces in
`Pieces.lean` (`next_cost`). The sweeps and zigzags of `Jump.lean` get their counts too: k steps of a w/W sweep
take 6k steps, of a u/U sweep 4k, and k zigzag rounds from `y(a + 3k, j, r + 1 + k)` (or Y) take
4k² + (4j + 5)k (`w_sweep_c`, `u_sweep_c`, `y_zigzag_c` and twins). `cjump` makes the same jumps as `jump` of
`Jump.lean`, with step counts; `go` follows the orbit from `Ph.z 0 0 2` (step 2 of the run from blank tape) and
adds up the counts; `runs_of_go` turns the total into a run of the machine from blank tape. `Long.lean` evaluates
it far, with compiled code. -/

namespace H97525

open TM

set_option linter.unusedVariables false in
/-- The step count of each case of `next` (the counts of its pieces in `Pieces.lean`; 0 where `next` is `none`). -/
def cost : Ph → Nat
  | .z 0 0 0 => 9
  | .z (l + 1) 0 0 => 5
  | .z l (j + 1) 0 => 5
  | .z 0 0 (r + 1) => 2
  | .z 0 (j + 1) (r + 1) => 2 * j + 4
  | .z 1 0 (r + 1) => 6
  | .z 1 1 1 => 0
  | .z 1 1 2 => 21
  | .z 1 1 3 => 25
  | .z 1 1 (r + 4) => 19
  | .z 1 2 1 => 22
  | .z 1 2 2 => 26
  | .z 1 2 (r + 3) => 22
  | .z 1 (j + 3) (r + 1) => 2 * j + 24
  | .z (l + 2) 0 (r + 1) => 2
  | .z (l + 2) (j + 1) (r + 1) => 2 * j + 4
  | .y 0 0 0 => 10
  | .y 0 (j + 1) 0 => (2 * j + 6) + (2)
  | .y 0 j 1 => 2 * j + 8
  | .y 0 j (r + 2) => 2 * j + 3
  | .y (l + 1) 0 0 => 6
  | .y (l + 1) (j + 1) 0 => (2 * j + 6) + (2)
  | .y (l + 1) j 1 => 2 * j + 8
  | .y (l + 1) j (r + 2) => 2 * j + 3
  | .w 0 0 0 => 9
  | .w (l + 1) 0 0 => 5
  | .w l 0 1 => 0
  | .w l 0 2 => 7
  | .w l 0 3 => 11
  | .w l 0 (r + 4) => 5
  | .w l 1 0 => 0
  | .w l 1 1 => 6
  | .w l 1 2 => 10
  | .w l 1 (r + 3) => 6
  | .w l 2 0 => 6
  | .w l (j + 3) 0 => 6
  | .w l (j + 2) (r + 1) => 6
  | .u 0 0 r => 8
  | .u (l + 1) 0 r => 4
  | .u l (j + 1) r => 4
  | .Z 0 0 0 => 5
  | .Z 0 (j + 1) 0 => 5
  | .Z 0 0 (r + 1) => 4
  | .Z 0 (j + 1) (r + 1) => 2 * j + 6
  | .Z (l + 1) 0 0 => 5
  | .Z (l + 1) (j + 1) 0 => 5
  | .Z 1 0 (r + 1) => 2
  | .Z 1 (j + 1) (r + 1) => 2 * j + 30
  | .Z (l + 2) 0 (r + 1) => 2
  | .Z (l + 2) (j + 1) (r + 1) => 2 * j + 4
  | .Y 0 j 0 => 6 * j + 12
  | .Y 0 j 1 => 6 * j + 18
  | .Y 0 j (r + 2) => 4 * j + 7
  | .Y 1 0 0 => 6
  | .Y 1 (j + 1) 0 => (2 * j + 6) + (2)
  | .Y 1 j 1 => 2 * j + 8
  | .Y 1 j (r + 2) => 2 * j + 3
  | .Y (l + 2) 0 0 => 6
  | .Y (l + 2) (j + 1) 0 => (2 * j + 6) + (2)
  | .Y (l + 2) j 1 => 2 * j + 8
  | .Y (l + 2) j (r + 2) => 2 * j + 3
  | .W 0 0 0 => 5
  | .W (l + 1) 0 0 => 5
  | .W l 0 1 => 0
  | .W l 0 2 => 7
  | .W l 0 3 => 11
  | .W l 0 (r + 4) => 5
  | .W l 1 0 => 0
  | .W l 1 1 => 6
  | .W l 1 2 => 10
  | .W l 1 (r + 3) => 6
  | .W l 2 0 => 6
  | .W l (j + 3) 0 => 6
  | .W l (j + 2) (r + 1) => 6
  | .U 0 0 r => 4
  | .U 0 (j + 1) r => 4
  | .U (l + 1) 0 r => 4
  | .U (l + 1) (j + 1) r => 4

macro "cpiece" t:term:max : tactic =>
  `(tactic| focus
    simp only [next, Option.some.injEq] at *
    subst_vars
    simp only [Ph.cfg, Frz, Fry, Frw, Fru, FrZ, FrY, FrW, FrU, cost]
    exact steps_eq_of ($t) (cfg_eq (by tape_eq) (by tape_eq)) (cfg_eq (by tape_eq) (by tape_eq)))

macro "cpiece2" t:term:max u:term:max : tactic =>
  `(tactic| focus
    simp only [next, Option.some.injEq] at *
    subst_vars
    simp only [Ph.cfg, Frz, Fry, Frw, Fru, FrZ, FrY, FrW, FrU, cost]
    exact steps_eq_of (steps_seq trans ($t) (steps_eq_of ($u) (cfg_eq (by tape_eq) (by tape_eq)) rfl))
      (cfg_eq (by tape_eq) (by tape_eq)) (cfg_eq (by tape_eq) (by tape_eq)))

/-- **Every case of the frame map with its exact step count.** -/
theorem next_cost : ∀ p p', next p = some p' → steps (cost p) p.cfg = some p'.cfg
  | .z 0 0 0, _, h => by cpiece pc_z0
  | .z (l + 1) 0 0, _, h => by cpiece (pc_z1 l)
  | .z l (j + 1) 0, _, h => by cpiece (pc_z2 j l)
  | .z 0 0 (r + 1), _, h => by cpiece (pc_z3a r)
  | .z 0 (j + 1) (r + 1), _, h => by cpiece (pc_z3b j r)
  | .z 1 0 (r + 1), _, h => by cpiece (pc_z4 r)
  | .z 1 1 1, _, h => by simp [next] at h
  | .z 1 1 2, _, h => by cpiece pc_z6
  | .z 1 1 3, _, h => by cpiece pc_z7
  | .z 1 1 (r + 4), _, h => by cpiece (pc_z8 r)
  | .z 1 2 1, _, h => by cpiece pc_z9
  | .z 1 2 2, _, h => by cpiece pc_z10
  | .z 1 2 (r + 3), _, h => by cpiece (pc_z11 r)
  | .z 1 (j + 3) (r + 1), _, h => by cpiece (pc_z12 j r)
  | .z (l + 2) 0 (r + 1), _, h => by cpiece (pc_z13a l r)
  | .z (l + 2) (j + 1) (r + 1), _, h => by cpiece (pc_z13b j l r)
  | .y 0 0 0, _, h => by cpiece pc_y0
  | .y 0 (j + 1) 0, _, h => by cpiece2 (pc_y1 j) (pc_y1z j)
  | .y 0 j 1, _, h => by cpiece (pc_y2 j)
  | .y 0 j (r + 2), _, h => by cpiece (pc_y3 j r)
  | .y (l + 1) 0 0, _, h => by cpiece (pc_y4a l)
  | .y (l + 1) (j + 1) 0, _, h => by cpiece2 (pc_y4b j l) (pc_y4bz j l)
  | .y (l + 1) j 1, _, h => by cpiece (pc_y5 j l)
  | .y (l + 1) j (r + 2), _, h => by cpiece (pc_y6 j l r)
  | .w 0 0 0, _, h => by cpiece pc_w0
  | .w (l + 1) 0 0, _, h => by cpiece (pc_w1 l)
  | .w l 0 1, _, h => by simp [next] at h
  | .w l 0 2, _, h => by cpiece (pc_w3 l)
  | .w l 0 3, _, h => by cpiece (pc_w4 l)
  | .w l 0 (r + 4), _, h => by cpiece (pc_w5 l r)
  | .w l 1 0, _, h => by simp [next] at h
  | .w l 1 1, _, h => by cpiece (pc_w7 l)
  | .w l 1 2, _, h => by cpiece (pc_w8 l)
  | .w l 1 (r + 3), _, h => by cpiece (pc_w9 l r)
  | .w l 2 0, _, h => by cpiece (pc_w10 l)
  | .w l (j + 3) 0, _, h => by cpiece (pc_w11 j l)
  | .w l (j + 2) (r + 1), _, h => by cpiece (pc_w12 j l r)
  | .u 0 0 r, _, h => by cpiece (pc_u0 r)
  | .u (l + 1) 0 r, _, h => by cpiece (pc_u1 l r)
  | .u l (j + 1) r, _, h => by cpiece (pc_u2 j l r)
  | .Z 0 0 0, _, h => by cpiece pc_Z0a
  | .Z 0 (j + 1) 0, _, h => by cpiece (pc_Z0b j)
  | .Z 0 0 (r + 1), _, h => by cpiece (pc_Z1a r)
  | .Z 0 (j + 1) (r + 1), _, h => by cpiece (pc_Z1b j r)
  | .Z (l + 1) 0 0, _, h => by cpiece (pc_Z2 l)
  | .Z (l + 1) (j + 1) 0, _, h => by cpiece (pc_Z3 j l)
  | .Z 1 0 (r + 1), _, h => by cpiece (pc_Z4 r)
  | .Z 1 (j + 1) (r + 1), _, h => by cpiece (pc_Z5 j r)
  | .Z (l + 2) 0 (r + 1), _, h => by cpiece (pc_Z6a l r)
  | .Z (l + 2) (j + 1) (r + 1), _, h => by cpiece (pc_Z6b j l r)
  | .Y 0 j 0, _, h => by cpiece (pc_Y0 j)
  | .Y 0 j 1, _, h => by cpiece (pc_Y1 j)
  | .Y 0 j (r + 2), _, h => by cpiece (pc_Y2 j r)
  | .Y 1 0 0, _, h => by cpiece pc_Y3a
  | .Y 1 (j + 1) 0, _, h => by cpiece2 (pc_Y3b j) (pc_Y3bz j)
  | .Y 1 j 1, _, h => by cpiece (pc_Y4 j)
  | .Y 1 j (r + 2), _, h => by cpiece (pc_Y5 j r)
  | .Y (l + 2) 0 0, _, h => by cpiece (pc_Y6a l)
  | .Y (l + 2) (j + 1) 0, _, h => by cpiece2 (pc_Y6b j l) (pc_Y6bz j l)
  | .Y (l + 2) j 1, _, h => by cpiece (pc_Y7 j l)
  | .Y (l + 2) j (r + 2), _, h => by cpiece (pc_Y8 j l r)
  | .W 0 0 0, _, h => by cpiece pc_W0
  | .W (l + 1) 0 0, _, h => by cpiece (pc_W1 l)
  | .W l 0 1, _, h => by simp [next] at h
  | .W l 0 2, _, h => by cpiece (pc_W3 l)
  | .W l 0 3, _, h => by cpiece (pc_W4 l)
  | .W l 0 (r + 4), _, h => by cpiece (pc_W5 l r)
  | .W l 1 0, _, h => by simp [next] at h
  | .W l 1 1, _, h => by cpiece (pc_W7 l)
  | .W l 1 2, _, h => by cpiece (pc_W8 l)
  | .W l 1 (r + 3), _, h => by cpiece (pc_W9 l r)
  | .W l 2 0, _, h => by cpiece (pc_W10 l)
  | .W l (j + 3) 0, _, h => by cpiece (pc_W11 j l)
  | .W l (j + 2) (r + 1), _, h => by cpiece (pc_W12 j l r)
  | .U 0 0 r, _, h => by cpiece (pc_U0a r)
  | .U 0 (j + 1) r, _, h => by cpiece (pc_U0b j r)
  | .U (l + 1) 0 r, _, h => by cpiece (pc_U1 l r)
  | .U (l + 1) (j + 1) r, _, h => by cpiece (pc_U2 j l r)


/-! ## Sweeps and zigzags with their step counts -/

theorem w_sweep_c (l j r : Nat) : ∀ k, steps (6 * k) (Ph.w l (j + 2 * k) (r + 1)).cfg = some (Ph.w (l + 4 * k) j (r + 1)).cfg
  | 0 => rfl
  | k + 1 => by
    have h1 := next_cost _ _ (nw l (j + 2 * k) r)
    have e1 : cost (Ph.w l (j + 2 * k + 2) (r + 1)) = 6 := by simp [cost]
    rw [e1] at h1
    have h2 := w_sweep_c (l + 4) j r k
    rw [show j + 2 * (k + 1) = j + 2 * k + 2 by omega, show l + 4 * (k + 1) = l + 4 + 4 * k by omega]
    exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem W_sweep_c (l j r : Nat) : ∀ k, steps (6 * k) (Ph.W l (j + 2 * k) (r + 1)).cfg = some (Ph.W (l + 4 * k) j (r + 1)).cfg
  | 0 => rfl
  | k + 1 => by
    have h1 := next_cost _ _ (nW l (j + 2 * k) r)
    have e1 : cost (Ph.W l (j + 2 * k + 2) (r + 1)) = 6 := by simp [cost]
    rw [e1] at h1
    have h2 := W_sweep_c (l + 4) j r k
    rw [show j + 2 * (k + 1) = j + 2 * k + 2 by omega, show l + 4 * (k + 1) = l + 4 + 4 * k by omega]
    exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem u_sweep_c (l j : Nat) : ∀ k r, steps (4 * k) (Ph.u l (j + k) r).cfg = some (Ph.u l j (r + 2 * k)).cfg
  | 0, r => rfl
  | k + 1, r => by
    have h1 := next_cost _ _ (nu l (j + k) r)
    have e1 : cost (Ph.u l (j + k + 1) r) = 4 := by simp [cost]
    rw [e1] at h1
    have h2 := u_sweep_c l j k (r + 2)
    rw [show j + (k + 1) = j + k + 1 by omega, show r + 2 * (k + 1) = r + 2 + 2 * k by omega]
    exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem U_sweep_c (l j : Nat) : ∀ k r, steps (4 * k) (Ph.U (l + 1) (j + k) r).cfg = some (Ph.U (l + 1) j (r + 2 * k)).cfg
  | 0, r => rfl
  | k + 1, r => by
    have h1 := next_cost _ _ (nU l (j + k) r)
    have e1 : cost (Ph.U (l + 1) (j + k + 1) r) = 4 := by simp [cost]
    rw [e1] at h1
    have h2 := U_sweep_c l j k (r + 2)
    rw [show j + (k + 1) = j + k + 1 by omega, show r + 2 * (k + 1) = r + 2 + 2 * k by omega]
    exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem y_round_c (a j r : Nat) : steps (4 * j + 9) (Ph.y (a + 3) j (r + 2)).cfg = some (Ph.y a (j + 2) (r + 1)).cfg := by
  have h1 := next_cost _ _ (ny (a + 2) j r)
  have h2 := next_cost _ _ (nz a (j + 1) r)
  have e1 : cost (Ph.y (a + 3) j (r + 2)) = 2 * j + 3 := by simp [cost]
  have e2 : cost (Ph.z (a + 2) (j + 2) (r + 1)) = 2 * (j + 1) + 4 := by simp [cost]
  rw [e1] at h1
  rw [e2] at h2
  exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem Y_round_c (a j r : Nat) : steps (4 * j + 9) (Ph.Y (a + 3) j (r + 2)).cfg = some (Ph.Y a (j + 2) (r + 1)).cfg := by
  have h1 := next_cost _ _ (nY (a + 1) j r)
  have h2 := next_cost _ _ (nZ a (j + 1) r)
  have e1 : cost (Ph.Y (a + 3) j (r + 2)) = 2 * j + 3 := by simp [cost]
  have e2 : cost (Ph.Z (a + 2) (j + 2) (r + 1)) = 2 * (j + 1) + 4 := by simp [cost]
  rw [e1] at h1
  rw [e2] at h2
  exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem y_zigzag_c (a r : Nat) : ∀ k j, steps (4 * k * k + (4 * j + 5) * k) (Ph.y (a + 3 * k) j (r + 1 + k)).cfg =
    some (Ph.y a (j + 2 * k) (r + 1)).cfg
  | 0, j => rfl
  | k + 1, j => by
    have h1 := y_round_c (a + 3 * k) j (r + k)
    have h2 := y_zigzag_c a r k (j + 2)
    rw [show a + 3 * (k + 1) = a + 3 * k + 3 by omega, show r + 1 + (k + 1) = r + k + 2 by omega,
      show j + 2 * (k + 1) = j + 2 + 2 * k by omega]
    rw [show r + k + 1 = r + 1 + k by omega] at h1
    refine steps_congr trans ?_ (steps_seq trans h1 h2)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

theorem Y_zigzag_c (a r : Nat) : ∀ k j, steps (4 * k * k + (4 * j + 5) * k) (Ph.Y (a + 3 * k) j (r + 1 + k)).cfg =
    some (Ph.Y a (j + 2 * k) (r + 1)).cfg
  | 0, j => rfl
  | k + 1, j => by
    have h1 := Y_round_c (a + 3 * k) j (r + k)
    have h2 := Y_zigzag_c a r k (j + 2)
    rw [show a + 3 * (k + 1) = a + 3 * k + 3 by omega, show r + 1 + (k + 1) = r + k + 2 by omega,
      show j + 2 * (k + 1) = j + 2 + 2 * k by omega]
    rw [show r + k + 1 = r + 1 + k by omega] at h1
    refine steps_congr trans ?_ (steps_seq trans h1 h2)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

/-! ## The jumps of `Jump.lean`, with step counts -/

/-- One case of `next` with its count. -/
def one (p : Ph) : Option (Ph × Nat) := (next p).map (·, cost p)

theorem one_cost {p q : Ph} {c : Nat} (h : one p = some (q, c)) : steps c p.cfg = some q.cfg := by
  unfold one at h
  cases hp : next p with
  | none => simp [hp] at h
  | some q' =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact next_cost p q' hp

/-- A whole sweep or zigzag (the largest count that applies, as `jump` in `Jump.lean`) with its step count, else
one case of `next`; `none` where `next` is `none`. -/
def cjump : Ph → Option (Ph × Nat)
  | .w l j (r + 1) => if 2 ≤ j then some (.w (l + 4 * (j / 2)) (j % 2) (r + 1), 6 * (j / 2)) else one (.w l j (r + 1))
  | .W l j (r + 1) => if 2 ≤ j then some (.W (l + 4 * (j / 2)) (j % 2) (r + 1), 6 * (j / 2)) else one (.W l j (r + 1))
  | .u l (j + 1) r => some (.u l 0 (r + 2 * (j + 1)), 4 * (j + 1))
  | .U (l + 1) (j + 1) r => some (.U (l + 1) 0 (r + 2 * (j + 1)), 4 * (j + 1))
  | .y a j (r + 2) => if 3 ≤ a then
        some (.y (a - 3 * min (a / 3) (r + 1)) (j + 2 * min (a / 3) (r + 1)) (r + 2 - min (a / 3) (r + 1)),
          4 * min (a / 3) (r + 1) * min (a / 3) (r + 1) + (4 * j + 5) * min (a / 3) (r + 1))
      else one (.y a j (r + 2))
  | .Y a j (r + 2) => if 3 ≤ a then
        some (.Y (a - 3 * min (a / 3) (r + 1)) (j + 2 * min (a / 3) (r + 1)) (r + 2 - min (a / 3) (r + 1)),
          4 * min (a / 3) (r + 1) * min (a / 3) (r + 1) + (4 * j + 5) * min (a / 3) (r + 1))
      else one (.Y a j (r + 2))
  | p => one p

theorem cjump_cost : ∀ p q c, cjump p = some (q, c) → steps c p.cfg = some q.cfg
  | .w l j (r + 1), q, c, h => by
    simp only [cjump] at h
    by_cases hj : 2 ≤ j
    · rw [if_pos hj] at h
      cases h
      have e := w_sweep_c l (j % 2) r (j / 2)
      rw [show j % 2 + 2 * (j / 2) = j by omega] at e
      exact e
    · rw [if_neg hj] at h; exact one_cost h
  | .W l j (r + 1), q, c, h => by
    simp only [cjump] at h
    by_cases hj : 2 ≤ j
    · rw [if_pos hj] at h
      cases h
      have e := W_sweep_c l (j % 2) r (j / 2)
      rw [show j % 2 + 2 * (j / 2) = j by omega] at e
      exact e
    · rw [if_neg hj] at h; exact one_cost h
  | .u l (j + 1) r, q, c, h => by
    simp only [cjump, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e := u_sweep_c l 0 (j + 1) r
    rw [Nat.zero_add] at e
    exact e
  | .U (l + 1) (j + 1) r, q, c, h => by
    simp only [cjump, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e := U_sweep_c l 0 (j + 1) r
    rw [Nat.zero_add] at e
    exact e
  | .y a j (r + 2), q, c, h => by
    simp only [cjump] at h
    by_cases ha : 3 ≤ a
    · rw [if_pos ha] at h
      cases h
      generalize hk : min (a / 3) (r + 1) = k
      have hk1 : 3 * k ≤ a := by omega
      have hk2 : k ≤ r + 1 := by omega
      have e := y_zigzag_c (a - 3 * k) (r + 1 - k) k j
      rw [show a - 3 * k + 3 * k = a by omega, show r + 1 - k + 1 + k = r + 2 by omega,
        show r + 1 - k + 1 = r + 2 - k by omega] at e
      exact e
    · rw [if_neg ha] at h; exact one_cost h
  | .Y a j (r + 2), q, c, h => by
    simp only [cjump] at h
    by_cases ha : 3 ≤ a
    · rw [if_pos ha] at h
      cases h
      generalize hk : min (a / 3) (r + 1) = k
      have hk1 : 3 * k ≤ a := by omega
      have hk2 : k ≤ r + 1 := by omega
      have e := Y_zigzag_c (a - 3 * k) (r + 1 - k) k j
      rw [show a - 3 * k + 3 * k = a by omega, show r + 1 - k + 1 + k = r + 2 by omega,
        show r + 1 - k + 1 = r + 2 - k by omega] at e
      exact e
    · rw [if_neg ha] at h; exact one_cost h
  | .z a b c', q, c, h => one_cost h
  | .w l j 0, q, c, h => one_cost h
  | .W l j 0, q, c, h => one_cost h
  | .u l 0 r, q, c, h => one_cost h
  | .U 0 j r, q, c, h => one_cost h
  | .U (l + 1) 0 r, q, c, h => one_cost h
  | .y a j 0, q, c, h => one_cost h
  | .y a j 1, q, c, h => one_cost h
  | .Y a j 0, q, c, h => one_cost h
  | .Y a j 1, q, c, h => one_cost h
  | .Z a b c', q, c, h => one_cost h

/-! ## Many jumps -/

/-- n jumps from p, their step counts added to T; 0 if the map stops (a halt) on the way. -/
def go : Nat → Ph → Nat → Nat
  | 0, _, T => T
  | n + 1, p, T =>
    match cjump p with
    | none => 0
    | some (q, c) => go n q (T + c)

theorem go_sound (n : Nat) : ∀ (p : Ph) (T : Nat), 0 < go n p T →
    ∃ m d, go n p T = T + m ∧ steps m p.cfg = some d := by
  induction n with
  | zero => intro p T _; exact ⟨0, p.cfg, rfl, rfl⟩
  | succ n ih =>
    intro p T hpos
    cases hj : cjump p with
    | none => simp only [go, hj] at hpos; exact absurd hpos (by decide)
    | some qc =>
      obtain ⟨q, c⟩ := qc
      simp only [go, hj] at hpos ⊢
      obtain ⟨m, d, e, hd⟩ := ih q (T + c) hpos
      exact ⟨c + m, d, by rw [e]; omega, steps_seq trans (cjump_cost p q c hj) hd⟩

/-- **A value of `go` is a run of the machine from blank tape** (`Ph.z 0 0 2` is reached after 2 steps). -/
theorem runs_of_go {n B : Nat} (h : decide (B ≤ go n (Ph.z 0 0 2) 2) = true) : ∃ d, steps B init = some d := by
  have hB := of_decide_eq_true h
  by_cases h0 : go n (Ph.z 0 0 2) 2 = 0
  · have : B = 0 := by omega
    subst this
    exact ⟨init, rfl⟩
  · obtain ⟨m, d, e, hd⟩ := go_sound n (Ph.z 0 0 2) 2 (by omega)
    have h2 := steps_seq trans init_start hd
    exact steps_le trans (a := B) (b := 2 + m - B) (by rw [show B + (2 + m - B) = 2 + m by omega]; exact h2)

/-- **No halt in the first 816,911,523 steps**: 10,000 jumps, evaluated by the kernel. -/
theorem no_halt_kernel : ∃ d, steps 816911523 init = some d := runs_of_go (n := 10000) (by decide +kernel)

end H97525
