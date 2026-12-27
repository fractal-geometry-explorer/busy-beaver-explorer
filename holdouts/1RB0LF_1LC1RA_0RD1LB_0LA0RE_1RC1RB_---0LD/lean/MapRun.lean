import NormalForm

/-!
# 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD: running the proved map on lists

`next` is the map of `ListMap.lean` as a program on lists of numbers, with a whole run of the line `count` done at
once; `next_sound` says that the machine makes each of its moves.  A run of t `count` lines takes at least 15 t² steps,
as J grows by 3 in each and the line takes 10 J steps.  So a state with J > 0 and N, k ≥ B on the machine's way gives no
halt in the first 15 B² steps (`no_halt`).  `runs B n` looks for such a state in the first n moves from the tape at step 5328.
-/

namespace H69875

open TM

/-- The state (J, N, l; k, r, b) of the configuration `cfg (J :: N :: l) k r b`. -/
structure MSt where
  J : Nat
  N : Nat
  l : List Nat
  k : Nat
  r : List (Bool × Nat)
  b : Bool

def MSt.conf (s : MSt) : Config := cfg (s.J :: s.N :: s.l) s.k s.r s.b

/-- An empty list on the left acts as a single 0. -/
theorem cfg_nil (J k : Nat) (r : List (Bool × Nat)) (b : Bool) : cfg [J] k r b = cfg [J, 0] k r b := by
  unfold cfg
  rw [show lst [J] = lst [J, 0] from congrArg (fun t => rep J u (cons false t)) lst_zero.symm]

/-- The state after `mid l k r b`. -/
@[inline] def ofMid (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) : Option MSt :=
  match l with
  | [] => if 2 ≤ k then some ⟨6, 0, [], k - 2, r, b⟩ else none
  | P :: l => if P = 0 then (if 2 ≤ k then some ⟨6, 0, l, k - 2, r, b⟩ else none) else some ⟨3, P - 1, l, k, r, b⟩

/-- The state after `fin J l`, J even or odd, all bounces done. -/
@[inline] def ofFin (J : Nat) (l : List Nat) : Option MSt :=
  if J < 2 then none
  else if J % 2 = 0 then ofMid l ((J - 2) / 2 + 1) [] false
  else ofMid l ((J - 3) / 2) [] true

/-- The map; `none` where the lines of `ListMap.lean` do not apply. -/
def next (s : MSt) : Option MSt :=
  match s with
  | ⟨J, N, l, k, r, b⟩ =>
    if J = 0 then none
    else if k = 0 then
      match r with
      | (false, q) :: r => some ⟨3, J, N :: l, q, r, b⟩
      | (true, q) :: r => some ⟨6, J, N :: l, q, r, b⟩
      | [] => if b then ofFin (4 + 2 * J) (N :: l) else ofFin (J + 1 + 2 * N) l
    else if N = 0 then
      if 3 ≤ k then
        if J % 2 = 0 then ofMid l ((J - 2) / 2) ((true, k - 3) :: r) b
        else ofMid l ((J - 1) / 2 + 1) ((false, k - 3) :: r) b
      else match k, r, b with
        | 1, [], false => if J % 2 = 0 then ofMid l ((J - 2) / 2 + 2) [] false else ofMid l ((J - 1) / 2) [] true
        | _, _, _ => none
    else if N ≤ k then some ⟨J + 3 * N, 0, l, k - N, r, b⟩
    else some ⟨J + 3 * k, N - k, l, 0, r, b⟩

/-- t lines `count` at once, and the number of steps they take. -/
theorem counts (l : List Nat) (r : List (Bool × Nat)) (b : Bool) : ∀ (t J N k : Nat),
    ∃ m, 15 * (t * t) + 10 * J * t ≤ m ∧
      steps m (cfg ((J + 1) :: (N + t) :: l) (k + t) r b) = some (cfg ((J + 1 + 3 * t) :: N :: l) k r b)
  | 0, _, _, _ => ⟨0, by simp, rfl⟩
  | t + 1, J, N, k => by
    obtain ⟨m, h₁, h₃⟩ := counts l r b t (J + 3) N k
    have c := countSteps J (N + t) l (k + t) r b
    refine ⟨10 * J + 32 + m, ?_, ?_⟩
    · have e₁ : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
      have e₂ : 10 * (J + 3) * t = 10 * J * t + 30 * t := by rw [Nat.mul_add, Nat.add_mul]
      have e₃ : 10 * J * (t + 1) = 10 * J * t + 10 * J := Nat.mul_succ _ _
      omega
    · rw [show N + (t + 1) = N + t + 1 from rfl, show k + (t + 1) = k + t + 1 from rfl, steps_split _ m c,
        show J + 4 = J + 3 + 1 from rfl, h₃]
      congr 3; omega

theorem ofMid_sound {l : List Nat} {k : Nat} {r : List (Bool × Nat)} {b : Bool} {s : MSt} (h : ofMid l k r b = some s) :
    Star trans (mid l k r b) s.conf := by
  have refill : ∀ l, 2 ≤ k → Star trans (mid (0 :: l) k r b) (cfg (6 :: 0 :: l) (k - 2) r b) := by
    intro l h
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    exact (mid_refill l k r b).star
  unfold ofMid at h
  split at h
  · split at h
    · cases h; rw [mid_nil]; exact refill [] (by assumption)
    · cases h
  · split at h
    · split at h
      · cases h; subst_vars; exact refill _ (by assumption)
      · cases h
    · cases h
      rename_i P l hP
      obtain ⟨P, rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
      exact (mid_pop P l k r b).star

theorem ofFin_sound {J : Nat} {l : List Nat} {s : MSt} (h : ofFin J l = some s) : Star trans (fin J (0 :: l)) s.conf := by
  unfold ofFin at h
  split at h
  · cases h
  · split at h
    · obtain ⟨i, rfl⟩ : ∃ i, J = 2 * i + 2 := ⟨(J - 2) / 2, by omega⟩
      rw [show (2 * i + 2 - 2) / 2 = i by omega] at h
      exact (fin_even i l).star.trans (ofMid_sound h)
    · obtain ⟨i, rfl⟩ : ∃ i, J = 2 * i + 3 := ⟨(J - 3) / 2, by omega⟩
      rw [show (2 * i + 3 - 3) / 2 = i by omega] at h
      exact (fin_odd i l).star.trans (ofMid_sound h)

/-- The machine makes every move of the map. -/
theorem next_sound {s s' : MSt} (h : next s = some s') : Star trans s.conf s'.conf := by
  obtain ⟨J, N, l, k, r, b⟩ := s
  unfold next at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  show Star trans (cfg ((J + 1) :: N :: l) k r b) _
  split at h
  · subst_vars
    split at h
    · cases h; exact (pushS J _ _ _ b).star
    · cases h; exact (pushT J _ _ _ b).star
    · split at h
      · subst_vars
        refine (tail_b J (N :: l)).star.trans ((fin_bounces (J + 1) 3 (N :: l)).trans ?_)
        exact ofFin_sound h
      · rename_i hb
        rw [Bool.not_eq_true] at hb; subst hb
        refine (tail_a J (N :: l)).star.trans ((fin_bounces N (J + 1) l).trans ?_)
        exact ofFin_sound h
  · split at h
    · subst_vars
      split at h
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        split at h
        · obtain ⟨i, rfl⟩ : ∃ i, J = 2 * i + 1 := ⟨(J - 1) / 2, by omega⟩
          rw [show (2 * i + 1 + 1 - 2) / 2 = i by omega] at h
          exact (popT i l k r b).star.trans (ofMid_sound h)
        · obtain ⟨i, rfl⟩ : ∃ i, J = 2 * i := ⟨J / 2, by omega⟩
          rw [show (2 * i + 1 - 1) / 2 = i by omega] at h
          exact (popS i l k r b).star.trans (ofMid_sound h)
      · split at h
        · split at h
          · obtain ⟨i, rfl⟩ : ∃ i, J = 2 * i + 1 := ⟨(J - 1) / 2, by omega⟩
            rw [show (2 * i + 1 + 1 - 2) / 2 = i by omega] at h
            exact (one_even i l).star.trans (ofMid_sound h)
          · obtain ⟨i, rfl⟩ : ∃ i, J = 2 * i := ⟨J / 2, by omega⟩
            rw [show (2 * i + 1 - 1) / 2 = i by omega] at h
            exact (one_odd i l).star.trans (ofMid_sound h)
        · cases h
    · split at h
      · cases h
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + N := ⟨k - N, by omega⟩
        obtain ⟨m, _, hm⟩ := counts l r b N J 0 k
        rw [Nat.zero_add] at hm
        exact ⟨m, hm.trans (by simp [MSt.conf])⟩
      · cases h
        obtain ⟨n, rfl⟩ : ∃ n, N = n + k := ⟨N - k, by omega⟩
        obtain ⟨m, _, hm⟩ := counts l r b k J n 0
        rw [Nat.zero_add] at hm
        exact ⟨m, hm.trans (by simp [MSt.conf])⟩

/-- Does the map meet a state with J > 0 and N, k ≥ B in its first n moves from s? -/
def meets (B : Nat) : Nat → MSt → Bool
  | 0, _ => false
  | n + 1, s =>
    if B ≤ s.k && B ≤ s.N && 0 < s.J then true
    else match next s with
      | none => false
      | some s => meets B n s

theorem meets_sound {B n : Nat} : ∀ {s : MSt}, meets B n s = true → ∃ m c, 15 * (B * B) ≤ m ∧ steps m s.conf = some c := by
  induction n with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    unfold meets at h
    split at h
    · rename_i hB
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
      obtain ⟨J, N, l, k, r, b⟩ := s
      obtain ⟨⟨h₂, h₃⟩, h₁⟩ := hB
      dsimp only at h₁ h₂ h₃
      obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + B := ⟨k - B, by omega⟩
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + B := ⟨N - B, by omega⟩
      obtain ⟨m, hm, h⟩ := counts l r b B J N k
      exact ⟨m, _, by omega, h⟩
    · split at h
      · cases h
      · rename_i s' hs
        obtain ⟨m, c, hm, hc⟩ := ih h
        obtain ⟨a, ha⟩ := next_sound hs
        exact ⟨a + m, c, by omega, by rw [steps_split a m ha, hc]⟩

/-- A run that is long enough passes every step number before its end. -/
theorem steps_prefix : ∀ (a m : Nat) {c d : Config}, steps (a + m) c = some d → ∃ e, steps a c = some e
  | 0, _, c, _, _ => ⟨c, rfl⟩
  | a + 1, m, c, d, h => by
    cases hs : TM.step trans c with
    | none => rw [show a + 1 + m = a + m + 1 by omega] at h; simp [steps, TM.steps, hs] at h
    | some c' =>
      rw [show a + 1 + m = a + m + 1 by omega, steps, steps_succ_of_step trans _ hs] at h
      rw [steps, steps_succ_of_step trans _ hs]
      exact steps_prefix a m h

/-- The state at step 5328. -/
def start : MSt := ⟨21, 1, [], 0, [], true⟩

def runs (B n : Nat) : Bool := meets B n start

/-- No halt in the first 15 B² steps. -/
theorem no_halt {B n : Nat} (h : runs B n = true) : ∃ c, steps (15 * (B * B)) init = some c := by
  obtain ⟨m, c, hm, hc⟩ := meets_sound h
  have h := (steps_split 5328 m blank_normal).trans hc
  exact steps_prefix (15 * (B * B)) (5328 + m - 15 * (B * B))
    (by rw [show 15 * (B * B) + (5328 + m - 15 * (B * B)) = 5328 + m by omega]; exact h)

end H69875
