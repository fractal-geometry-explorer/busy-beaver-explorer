import Levels

/-!
# A long run, level by level

`advance` is a jump along the map: a law of `Levels.lean` where one applies, and otherwise one leap and one step.  It is proved for every state
(`advance_to`), so a run of jumps gives a run of the machine (`no_halt_of_far`).  The number of machine steps is bounded below by
the length of the tape: a machine needs a step for every new cell (`far_blank`).
-/

set_option autoImplicit false

namespace H113170

open TM DM

/-! ## Jumps -/

/-- `n` doublings, if there is room for them. -/
def leapBy (n : Nat) : State → Option State
  | .A a b => let P := 2 ^ n * (a + 2); if P ≤ b + n + (a + 2) then some (.A (P - 2) (b + n + (a + 2) - P)) else none
  | .B a b c => let P := 2 ^ n * (a + 2); if P ≤ b + n + (a + 2) then some (.B (P - 2) (b + n + (a + 2) - P) c) else none

theorem leapBy_to {n : Nat} {s t : State} (h : leapBy n s = some t) : To s t := by
  cases s with
  | A a b =>
    simp only [leapBy] at h
    split at h
    · cases h; exact leapA n a b _ (by omega)
    · cases h
  | B a b c =>
    simp only [leapBy] at h
    split at h
    · cases h; exact leapB n a b c _ (by omega)
    · cases h

/-- About as many doublings as there is room for. -/
def guess : State → Nat
  | .A a b => (b + a + 2).log2 - (a + 2).log2
  | .B a b _ => (b + a + 2).log2 - (a + 2).log2

def leap (s : State) : State := ((leapBy (guess s) s).or (leapBy (guess s - 1) s)).getD s

theorem leap_to (s : State) : To s (leap s) := by
  unfold leap
  cases h : leapBy (guess s) s with
  | some t => exact leapBy_to h
  | none =>
    cases h' : leapBy (guess s - 1) s with
    | some t => exact leapBy_to h'
    | none => exact .refl _

/-- The end of an even level. -/
def evenJump (i v q : Nat) : Option State :=
  let T := (2 * i + 8).log2 + 1
  let P := 2 ^ (i + 2)
  let x := P - 4 - i - v
  if i % 2 = 0 ∧ v + 4 + i ≤ P ∧ 2 * i + 8 ≤ 2 ^ T ∧ x % 2 ^ T = 0 ∧ x + 2 ^ T ≤ P ∧ T ≤ i + 2 ∧ 2 ^ (q + 2) ≤ i + q + 5 ∧ i + q + 8 ≤ 2 ^ (q + 3) then
    some (Lev (i + 1) (2 ^ (q + 3) - i - 3)) else none

theorem evenJump_to {i v q : Nat} {t : State} (h : evenJump i v q = some t) : To (Lev i v) t := by
  simp only [evenJump] at h
  split at h
  · next c =>
    obtain ⟨hi, hv, h8, hd, hx, hT, h₁, h₂⟩ := c
    cases h
    have e : Lev i v = Top i (2 ^ (i + 2) - 4 - i - v) := by unfold Lev Top; congr 1; omega
    rw [e]
    exact (even_level i hi _ _ _ (Nat.add_sub_cancel' hT) h8 (Nat.dvd_of_mod_eq_zero hd) hx).trans (even_exit i q hi (by omega) h₂)
  · cases h

/-- Two levels from a small start of an odd one. -/
def pairJump (i v q : Nat) : Option State :=
  let T := (2 * i + 10).log2 + 1
  if i % 2 = 1 ∧ v % 2 = 1 ∧ 3 * v ≤ i ∧ 2 * i + 10 ≤ 2 ^ T ∧ (4 * v + 2 * i + 14) * 2 ^ T ≤ 2 ^ (i + 3) ∧ 2 ^ (q + 2) ≤ i + q + 6 ∧
      i + q + 9 ≤ 2 ^ (q + 3) then some (Lev (i + 2) (2 ^ (q + 3) - i - 4)) else none

theorem pairJump_to {i v q : Nat} {t : State} (h : pairJump i v q = some t) : To (Lev i v) t := by
  simp only [pairJump] at h
  split at h
  · next c =>
    obtain ⟨hi, hv, h3, hT, hr, h₁, h₂⟩ := c
    cases h
    exact two_levels i v q _ hi hv h3 hT hr (by omega) h₂
  · cases h

/-- Many rounds at the start of an odd level. -/
def oddJump (i v : Nat) : Option State :=
  let W := 3 * v + 8 + i
  let t := (i + 2 - W.log2) / 2
  let Z := 4 ^ t * W
  let u := (Z - 8 - i) / 3
  if i % 2 = 1 ∧ v % 2 = 1 ∧ i + 1 < 3 * v ∧ 1 ≤ t ∧ Z ≤ 2 ^ (i + 3) ∧ 3 * u + 8 + i = Z then some (Lev i u) else none

theorem oddJump_to {i v : Nat} {t : State} (h : oddJump i v = some t) : To (Lev i v) t := by
  simp only [oddJump] at h
  split at h
  · next c =>
    obtain ⟨hi, hv, h3, _, hZ, hu⟩ := c
    cases h
    exact odd_run i hi _ v _ hv h3 hu hZ
  · cases h

/-- The level of `A(2, b)`. -/
def levelOf (b : Nat) : Nat :=
  let j := (b + 4).log2 - 2
  if 2 ^ (j + 3) ≤ b + 5 + j then j + 1 else if 2 ^ (j + 2) ≤ b + 4 + j then j else j - 1

/-- The jumps of the levels, at `A(2, b)`. -/
def levelJump (b : Nat) : Option State :=
  let i := levelOf b
  let v := b + 4 + i - 2 ^ (i + 2)
  if 2 ^ (i + 2) + v - 4 - i = b then
    if i % 2 = 0 then
      let q := i.log2 - 2
      (evenJump i v q).or (evenJump i v (q + 1))
    else if 3 * v ≤ i then
      let q := i.log2 - 2
      (pairJump i v q).or (pairJump i v (q + 1))
    else oddJump i v
  else none

theorem levelJump_to {b : Nat} {t : State} (h : levelJump b = some t) : To (.A 2 b) t := by
  simp only [levelJump] at h
  split at h
  · next e =>
    rw [show State.A 2 b = Lev _ _ from congrArg (State.A 2) e.symm]
    split at h
    · rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩ <;> exact evenJump_to h
    · split at h
      · rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩ <;> exact pairJump_to h
      · exact oddJump_to h
  · cases h

/-- One jump. -/
def advance (s : State) : Option State :=
  match (match s with | .A 2 b => levelJump b | _ => none) with
  | some t => some t
  | none => next (leap s)

theorem advance_to {s t : State} (h : advance s = some t) : To s t := by
  unfold advance at h
  split at h
  · next u e =>
    cases h
    split at e
    · exact levelJump_to e
    · cases e
  · exact (leap_to s).trans (.one h)

/-- Is it a state `A(a, b)` with `N ≤ b`? -/
def big (N : Nat) : State → Bool
  | .A _ b => decide (N ≤ b)
  | .B _ _ _ => false

/-- Does a run of at most `n` jumps meet a state `A(a, b)` with `N ≤ b`? -/
def far (N : Nat) : Nat → State → Bool
  | 0, _ => false
  | n + 1, s =>
    if big N s = true then true
    else match advance s with
      | some t => far N n t
      | none => false

theorem far_to (N n : Nat) : ∀ {s : State}, far N n s = true → ∃ a b, N ≤ b ∧ To s (.A a b) := by
  induction n with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    simp only [far] at h
    split at h
    · next c =>
      cases s with
      | A a b => exact ⟨a, b, of_decide_eq_true c, .refl _⟩
      | B => cases c
    · split at h
      · next e =>
        obtain ⟨a, b, hb, k⟩ := ih h
        exact ⟨a, b, hb, (advance_to e).trans k⟩
      · cases h

/-! ## Machine steps -/

theorem steps_of_to {s t : State} (h : To s t) : ∃ n, steps n (enc s) = some (enc t) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @step s t u e _ ih =>
    have l := step_rel s (enc s) rfl
    rw [e] at l
    obtain ⟨c, ⟨n, hn⟩, rfl⟩ := l
    obtain ⟨m, hm⟩ := ih
    exact ⟨n + 1 + m, steps_seq trans hn hm⟩

/-- After `n` steps nothing is written further than `n` cells away. -/
theorem far_blank (n : Nat) : ∀ (k : Nat) (c d : Config), (∀ m, k ≤ m → c.l m = false) → (∀ m, k + 1 ≤ m → c.r m = false) →
    steps n c = some d → ∀ m, k + n + 1 ≤ m → d.r m = false := by
  induction n with
  | zero => intro k c d _ hr h m hm; cases h; exact hr m hm
  | succ n ih =>
    intro k c d hl hr h m hm
    simp only [steps, TM.steps] at h
    split at h
    · cases h
    · next c' e =>
      refine ih (k + 1) c' d ?_ ?_ h m (by omega)
      · intro m hm
        simp only [TM.step] at e
        split at e
        · cases e
        · cases e
          cases m with
          | zero => omega
          | succ m => exact hl m (by omega)
        · cases e; exact hl (m + 1) (by omega)
      · intro m hm
        simp only [TM.step] at e
        split at e
        · cases e
        · cases e; exact hr (m + 1) (by omega)
        · cases e
          match m, hm with
          | m + 2, hm => exact hr (m + 1) (by omega)

theorem rep_far (n : Nat) (T : Tape) (m : Nat) : rep n [true, false] T (2 * n + m) = T m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + m = 2 * n + m + 1 + 1 by omega]
    exact ih

theorem enc_far (a b : Nat) : (enc (.A a b)).r (2 * a + 2 * b + 2) = true := by
  simp only [enc]
  cases b with
  | zero =>
    show rep a [true, false] _ (2 * a + 1) = true
    rw [rep_far]; rfl
  | succ b =>
    rw [show 2 * a + 2 * (b + 1) + 2 = 2 * a + (2 * b + 3) + 1 by omega]
    show rep a [true, false] _ (2 * a + (2 * b + 3)) = true
    rw [rep_far]
    show rep (b + 1) [true, false] _ (2 * b) = true
    clear a
    induction b with
    | zero => rfl
    | succ b ih => exact ih

/-- **If the map leads to some `A(a, b)` with `N ≤ b`**, the machine does not halt in its first `2N` steps. -/
theorem no_halt_of_to {N a b : Nat} (hb : N ≤ b) (k : To start (.A a b)) : ∃ c, steps (2 * N) init = some c := by
  obtain ⟨m, hm⟩ := steps_of_to k
  have h0 : steps 15 init = some (enc start) := by
    rw [show init = ⟨blank, blank, .A⟩ from rfl, blank_A]
    simp only [start, enc]; cfg_rfl
  have h1 : steps (15 + m) init = some (enc (.A a b)) := steps_seq trans h0 hm
  have hN : 2 * N ≤ 15 + m := by
    apply Classical.byContradiction
    intro hlt
    have := far_blank (15 + m) 0 init _ (fun _ _ => rfl) (fun _ _ => rfl) h1 (2 * a + 2 * b + 2) (by omega)
    rw [enc_far] at this
    cases this
  obtain ⟨k, hk⟩ : ∃ k, 15 + m = 2 * N + k := ⟨15 + m - 2 * N, by omega⟩
  rw [hk] at h1
  exact steps_le trans h1

/-- A run of jumps to some `A(a, b)` with `N ≤ b`. -/
theorem no_halt_of_far {N n : Nat} (h : far N n start = true) : ∃ c, steps (2 * N) init = some c := by
  obtain ⟨a, b, hb, k⟩ := far_to N n h
  exact no_halt_of_to hb k

/-- No halt in the first `10^70` steps, by the kernel alone. -/
theorem short_run : ∃ c, steps (2 * 10 ^ 70) init = some c := no_halt_of_far (n := 5000) (by decide +kernel)

end H113170

#print axioms H113170.short_run
