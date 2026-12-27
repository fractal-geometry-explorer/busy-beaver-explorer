import Model

/-!
# 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD: step counts on the counter map

`nxtC` is the counter map `nxt` of `Model.lean` with the exact number of machine steps of each rule (`nxtC_sound`).
`J` does three loops in one step: `X(a+4,b,c+1) → X(a+1,b+2,c)` repeated (`xbulk`), `X(2,b,c+1) → X(2,b+2,c)` repeated
(`xtwo`) and `Y(a,b+1,c+1) → Y(a+3,b,c)` repeated (`ybulk`), with the summed step counts.  `runC` follows `J` and adds
the counts; `runs_of_reachesT` turns the total into a run of the machine from blank tape without a halt (the first
state `X 2 0 2` is reached after 29 steps, `blank_to_X`).
-/

set_option autoImplicit false

namespace H28830

open TM

/-- `nxt` with the step count of each rule. -/
def nxtC : St3 → Option (St3 × Nat)
  | .X (a + 4) b (c + 1) => some (.X (a + 1) (b + 2) c, 4 * b + 13)
  | .X 3 b (c + 1) => some (.X 1 (b + 1) c, 4 * b + 13)
  | .X 2 b (c + 1) => some (.X 2 (b + 2) c, 4 * b + 25)
  | .X 1 b (c + 1) => some (.Y 0 b c, 4 * b + 13)
  | .X 0 0 (c + 1) => some (.Z 0 c, 9)
  | .X 0 (b + 1) (c + 1) => some (.Y 0 b c, 4 * b + 13)
  | .X (a + 5) b 0 => some (.X a 0 (2 * b + 8), 8 * b + 37)
  | .X 4 b 0 => some (.X 4 0 (2 * b + 6), 8 * b + 47)
  | .X 3 b 0 => some (.X 4 0 (2 * b + 4), 8 * b + 43)
  | .X 2 b 0 => some (.X 0 0 (2 * b + 8), 8 * b + 49)
  | .X 1 b 0 => some (.X 1 0 (2 * b + 4), 8 * b + 33)
  | .X 0 0 0 => some (.X 1 0 2, 25)
  | .X 0 (b + 1) 0 => some (.X 1 0 (2 * b + 4), 8 * b + 33)
  | .Y a (b + 1) (c + 1) => some (.Y (a + 3) b c, 4 * b + 13)
  | .Y a 0 (c + 1) => some (.Z (a + 3) c, 9)
  | .Y a b 0 => some (.X (a + 3) 1 (2 * b + 2), 8 * b + 25)
  | .Z a (c + 5) => some (.X (a + 7) 0 c, 11)
  | .Z a 0 => some (.X (a + 3) 1 0, 17)
  | .Z _ 1 => none
  | .Z a 2 => some (.X (a + 3) 0 4, 29)
  | .Z a 3 => some (.X (a + 5) 0 2, 21)
  | .Z a 4 => some (.X (a + 5) 0 4, 27)

theorem nxtC_sound : ∀ (s s' : St3) (n : Nat), nxtC s = some (s', n) → steps n (cfg s) = some (cfg s')
  | .X (a + 4) b (c + 1), _, _, h => by cases h; exact r_x_bulk a b c
  | .X 3 b (c + 1), _, _, h => by cases h; exact r_x_three b c
  | .X 2 b (c + 1), _, _, h => by cases h; exact r_x_two b c
  | .X 1 b (c + 1), _, _, h => by cases h; exact r_x_one b c
  | .X 0 0 (c + 1), _, _, h => by cases h; exact r_x_zero0 c
  | .X 0 (b + 1) (c + 1), _, _, h => by cases h; rw [x0_eq]; exact r_x_one b c
  | .X (a + 5) b 0, _, _, h => by cases h; exact r_xe_big a b
  | .X 4 b 0, _, _, h => by cases h; exact r_xe_4 b
  | .X 3 b 0, _, _, h => by cases h; exact r_xe_3 b
  | .X 2 b 0, _, _, h => by cases h; exact r_xe_2 b
  | .X 1 b 0, _, _, h => by cases h; exact r_xe_1 b
  | .X 0 0 0, _, _, h => by cases h; exact r_xe_00
  | .X 0 (b + 1) 0, _, _, h => by cases h; rw [x0_eq]; exact r_xe_1 b
  | .Y a (b + 1) (c + 1), _, _, h => by cases h; exact r_y_bulk a b c
  | .Y a 0 (c + 1), _, _, h => by cases h; exact r_y_zero a c
  | .Y a 0 0, _, _, h => by cases h; exact r_ye a 0
  | .Y a (b + 1) 0, _, _, h => by cases h; exact r_ye a (b + 1)
  | .Z a (c + 5), _, _, h => by cases h; exact r_z_big a c
  | .Z a 0, _, _, h => by cases h; exact r_z_1 a
  | .Z _ 1, _, _, h => by cases h
  | .Z a 2, _, _, h => by cases h; exact r_z_3 a
  | .Z a 3, _, _, h => by cases h; exact r_z_4 a
  | .Z a 4, _, _, h => by cases h; exact r_z_5 a

/-! ## Loops in one step -/

def XB (j b : Nat) : Nat := 4 * j * b + 4 * j * j + 9 * j
def X2 (j b : Nat) : Nat := 4 * j * b + 4 * j * j + 21 * j
def YB (j b : Nat) : Nat := 4 * j * b + 2 * j * j + 11 * j

theorem xbulk : ∀ (j a b c : Nat), steps (XB j b) (cfg (.X (a + 3 * j + 1) b (c + j))) = some (cfg (.X (a + 1) (b + 2 * j) c))
  | 0, a, b, c => by simp [XB]
  | j + 1, a, b, c => by
    have h1 := r_x_bulk (a + 3 * j) b (c + j)
    have h2 := xbulk j a (b + 2) c
    rw [show a + 3 * (j + 1) + 1 = a + 3 * j + 4 by omega, show c + (j + 1) = c + j + 1 by omega]
    rw [show a + 3 * j + 1 = a + 3 * j + 1 from rfl, show b + 2 + 2 * j = b + 2 * (j + 1) by omega] at h2
    have := steps_seq trans h1 h2
    rw [show 4 * b + 13 + XB j (b + 2) = XB (j + 1) b by
      simp only [XB, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]; omega] at this
    exact this

theorem xtwo : ∀ (j b c : Nat), steps (X2 j b) (cfg (.X 2 b (c + j))) = some (cfg (.X 2 (b + 2 * j) c))
  | 0, b, c => by simp [X2]
  | j + 1, b, c => by
    have h1 := r_x_two b (c + j)
    have h2 := xtwo j (b + 2) c
    rw [show c + (j + 1) = c + j + 1 by omega]
    rw [show b + 2 + 2 * j = b + 2 * (j + 1) by omega] at h2
    have := steps_seq trans h1 h2
    rw [show 4 * b + 25 + X2 j (b + 2) = X2 (j + 1) b by
      simp only [X2, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]; omega] at this
    exact this

theorem ybulk : ∀ (j a b c : Nat), steps (YB j b) (cfg (.Y a (b + j) (c + j))) = some (cfg (.Y (a + 3 * j) b c))
  | 0, a, b, c => by simp [YB]
  | j + 1, a, b, c => by
    have h1 := r_y_bulk a (b + j) (c + j)
    have h2 := ybulk j (a + 3) b c
    rw [show b + (j + 1) = b + j + 1 by omega, show c + (j + 1) = c + j + 1 by omega]
    rw [show a + 3 + 3 * j = a + 3 * (j + 1) by omega] at h2
    have := steps_seq trans h1 h2
    rw [show 4 * (b + j) + 13 + YB j b = YB (j + 1) b by
      simp only [YB, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]; omega] at this
    exact this

/-- The map with the three loops in one step. -/
def J : St3 → Option (St3 × Nat)
  | .X a b c =>
    if 4 ≤ a ∧ 1 ≤ c then
      some (.X (a - 3 * min ((a - 4) / 3 + 1) c) (b + 2 * min ((a - 4) / 3 + 1) c) (c - min ((a - 4) / 3 + 1) c),
        XB (min ((a - 4) / 3 + 1) c) b)
    else if a = 2 ∧ 1 ≤ c then some (.X 2 (b + 2 * c) 0, X2 c b)
    else nxtC (.X a b c)
  | .Y a b c =>
    if 1 ≤ b ∧ 1 ≤ c then some (.Y (a + 3 * min b c) (b - min b c) (c - min b c), YB (min b c) (b - min b c))
    else nxtC (.Y a b c)
  | s => nxtC s

theorem J_sound (s s' : St3) (n : Nat) (h : J s = some (s', n)) : steps n (cfg s) = some (cfg s') := by
  unfold J at h
  split at h
  · rename_i a b c
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have := xbulk (min ((a - 4) / 3 + 1) c) (a - 3 * min ((a - 4) / 3 + 1) c - 1) b (c - min ((a - 4) / 3 + 1) c)
      have hj1 : min ((a - 4) / 3 + 1) c ≤ (a - 4) / 3 + 1 := Nat.min_le_left _ _
      have hj2 : min ((a - 4) / 3 + 1) c ≤ c := Nat.min_le_right _ _
      rw [show a - 3 * min ((a - 4) / 3 + 1) c - 1 + 3 * min ((a - 4) / 3 + 1) c + 1 = a by omega,
        show c - min ((a - 4) / 3 + 1) c + min ((a - 4) / 3 + 1) c = c by omega,
        show a - 3 * min ((a - 4) / 3 + 1) c - 1 + 1 = a - 3 * min ((a - 4) / 3 + 1) c by omega] at this
      exact this
    · split at h
      · next _ hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, -⟩ := hc
        have := xtwo c b 0
        rw [Nat.zero_add] at this
        exact this
      · exact nxtC_sound _ _ _ h
  · rename_i a b c
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have := ybulk (min b c) a (b - min b c) (c - min b c)
      have hj1 : min b c ≤ b := Nat.min_le_left _ _
      have hj2 : min b c ≤ c := Nat.min_le_right _ _
      rw [show b - min b c + min b c = b by omega, show c - min b c + min b c = c by omega] at this
      exact this
    · exact nxtC_sound _ _ _ h
  · exact nxtC_sound _ _ _ h

/-- `k` steps of `J` from `x`, adding up the counts to `T`. -/
def runC : Nat → St3 → Nat → Option (St3 × Nat)
  | 0, x, T => some (x, T)
  | k + 1, x, T => match J x with
    | none => none
    | some (y, c) => runC k y (T + c)

theorem runC_sound : ∀ k x T x' T', runC k x T = some (x', T') → ∃ n, T' ≤ T + n ∧ steps n (cfg x) = some (cfg x')
  | 0, x, T, x', T', h => by
    simp only [runC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨0, by omega, rfl⟩
  | k + 1, x, T, x', T', h => by
    simp only [runC] at h
    cases hx : J x with
    | none => rw [hx] at h; cases h
    | some yc =>
      obtain ⟨y, c⟩ := yc
      rw [hx] at h
      have h1 := J_sound x y c hx
      obtain ⟨n2, hn2, h2⟩ := runC_sound k y _ x' T' h
      exact ⟨c + n2, by omega, steps_seq trans h1 h2⟩

/-- `runC k` from `X 2 0 2` (blank tape after 29 steps) is defined and totals at least `T`. -/
def reachesT (k T : Nat) : Bool :=
  match runC k (.X 2 0 2) 0 with
  | some (_, T') => decide (T ≤ T')
  | none => false

theorem runs_of_reachesT {k T : Nat} (h : reachesT k T = true) : ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  unfold reachesT at h
  split at h
  · next x T' hr =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨n, hn, hs⟩ := runC_sound k _ 0 x T' hr
    intro s hs'
    have h2 := steps_seq trans blank_to_X hs
    obtain ⟨d, e⟩ : ∃ d, 29 + n = s + d := ⟨29 + n - s, by omega⟩
    rw [e] at h2
    exact steps_le trans h2
  · cases h

/-- Check: 10^5 steps of `J` pass 10^130 machine steps. -/
theorem no_halt_native : ∀ s, s ≤ 10 ^ 130 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 100000) (by native_decide)

end H28830
