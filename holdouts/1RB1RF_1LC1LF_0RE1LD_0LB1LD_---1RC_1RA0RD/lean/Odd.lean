import Phases

/-!
# 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD: where a halt can come from

`halts_iff` of `Phases.lean` says the machine halts from blank tape iff the phase map reaches `PS a c` with
`c ≤ 1`.  This file sharpens it to one explicit family of pass starts:

    HaltsFromBlank ↔ ∃ k t, iter k (PS 0 2) = PS 0 (T t + 3)            (`halts_iff_start`)

where `T 0 = 0`, `T (t+1) = T t + 2^(t+3) - 2`, so `T t + 3 = 2^(t+3) - 2t - 5` (`T_closed`):
3, 9, 23, 53, 115, 241, 495, 1005, ...

Why.  The parity of `c` never changes inside a pass or from one plain pass to the next; it changes only at the
rare end cases of `next`.  Every way into odd `c` lands on a pass start `PS 0 c0` (`ev_next`).  From there the
run is a pure doubling chain `PS 2^(k+2)-2 C`, `C ↦ C - 2^(k+3) + 2` (`Inv`, closed under `next` by `inv_next`)
until it leaves odd `c` or comes back to some `PS 0 _`; it reaches `c = 1`, a halt, exactly when `c0 = T t + 3`
(`inv_halt` one way, `chain` the other).  So the machine halts iff some odd stretch starts exactly at width
`2^(t+3) - 2t - 5`.
-/

namespace H149707

open TM

/-! ## `next` on `Q` in closed form -/

/-- `next (Q R m c)` for `m ≥ 2`, `c ≥ 1`, written with `if`s instead of patterns. -/
def qn (R m c : Nat) : Ph :=
  if 1 ≤ R ∧ 3 ≤ c then .q (R - min R ((c - 1) / 2)) (m + 2 * min R ((c - 1) / 2)) (c - 2 * min R ((c - 1) / 2))
  else if R = 0 ∧ 5 ≤ c then .ps (m + 2) (c - 4)
  else if R = 0 then .ps 0 (if c = 1 then 2 * m + 4 else if c = 2 then 2 * m + 2 else if c = 3 then 2 * m + 7
    else 2 * m + 5)
  else if R = 1 then .ps 2 (if c = 1 then 2 * m + 2 else 2 * m)
  else .q (R - 2) 2 (if c = 1 then 2 * m + 4 else 2 * m + 2)

theorem next_q (R m c : Nat) (hm : 2 ≤ m) (hc : 1 ≤ c) : next (.q R m c) = some (qn R m c) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases R with _ | _ | R <;> rcases c with _ | _ | _ | _ | _ | c <;> simp [next, qn] <;> omega

theorem iter_add : ∀ n m p, iter (n + m) p = (iter n p).bind (iter m)
  | 0, m, p => by simp [iter]
  | n + 1, m, p => by
    rw [Nat.add_right_comm]
    simp only [iter]
    cases next p with
    | none => rfl
    | some q => simp only [Option.bind_some]; exact iter_add n m q

/-! ## The halting family -/

/-- `T t`: how much `c` a doubling chain uses up in its first `t` plain passes. -/
def T : Nat → Nat
  | 0 => 0
  | t + 1 => T t + 2 ^ (t + 3) - 2

theorem T_closed (t : Nat) : T t + 2 * t + 8 = 2 ^ (t + 3) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : 2 ^ (t + 1 + 3) = 2 * 2 ^ (t + 3) := by rw [show t + 1 + 3 = (t + 3) + 1 by omega, Nat.pow_succ]; omega
    simp only [T]; omega

theorem pow_ge (k : Nat) : 4 ≤ 2 ^ (k + 2) := by
  have := Nat.one_le_two_pow (n := k); rw [Nat.pow_add]; omega

/-! ## Parity classes -/

/-- Phases with even `c`. -/
def Ev : Ph → Prop
  | .ps _ c => c % 2 = 0 ∧ 2 ≤ c
  | .q _ m c => c % 2 = 0 ∧ 2 ≤ c ∧ 2 ≤ m

/-- An odd stretch, started at `PS 0 c0`, after `k` plain passes: `PS (2^(k+2) - 2) C`, or one of the phases
inside the next pass. -/
def Inv (c0 : Nat) (p : Ph) : Prop :=
  ∃ k C, c0 = C + T k + 2 ∧ C % 2 = 1 ∧
    (p = .ps (2 ^ (k + 2) - 2) C ∨
     ∃ i, i + 3 ≤ 2 ^ (k + 2) ∧ 2 * i < C ∧ p = .q (2 ^ (k + 2) - 3 - i) (2 + 2 * i) (C - 2 * i))

/-- Every way from even `c` into odd `c` lands on a pass start `PS 0 c0`. -/
theorem ev_next (p p' : Ph) (hp : Ev p) (h : next p = some p') :
    Ev p' ∨ ∃ c0, p' = .ps 0 c0 ∧ c0 % 2 = 1 ∧ 3 ≤ c0 := by
  cases p with
  | ps a c =>
    obtain ⟨h1, h2⟩ := hp
    rcases a with _ | a
    · rcases (show c = 2 ∨ ∃ c', c = c' + 3 by rcases c with _ | _ | _ | c <;> first | omega | exact Or.inr ⟨c, rfl⟩)
        with rfl | ⟨c, rfl⟩
      · simp only [next, Option.some.injEq] at h; subst h; exact Or.inr ⟨5, rfl, rfl, by omega⟩
      · simp only [next, Option.some.injEq] at h; subst h; left; simp only [Ev]; omega
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
      simp only [next, Option.some.injEq] at h; subst h; left; simp only [Ev]; omega
  | q R m c =>
    obtain ⟨h1, h2, h3⟩ := hp
    rw [next_q R m c h3 (by omega), Option.some.injEq] at h; subst h
    unfold qn
    have j1 := Nat.min_le_left R ((c - 1) / 2)
    have j2 := Nat.min_le_right R ((c - 1) / 2)
    generalize min R ((c - 1) / 2) = j at *
    repeat' split
    all_goals first
      | (left; simp only [Ev]; omega)
      | (right; exact ⟨_, rfl, by omega, by omega⟩)
      | omega

/-- The start of an odd stretch. -/
theorem start_next (c0 : Nat) (h1 : c0 % 2 = 1) (h2 : 3 ≤ c0) (p' : Ph) (h : next (.ps 0 c0) = some p') :
    Inv c0 p' := by
  obtain ⟨c, rfl⟩ : ∃ c', c0 = c' + 3 := ⟨c0 - 3, by omega⟩
  simp only [next, Option.some.injEq] at h; subst h
  exact ⟨0, c + 1, by simp only [T]; try omega, by omega, Or.inl rfl⟩

/-- An odd stretch goes on as a doubling chain until it leaves odd `c` or reaches a new `PS 0 _`. -/
theorem inv_next (c0 : Nat) (p p' : Ph) (hp : Inv c0 p) (h : next p = some p') :
    Ev p' ∨ (∃ c1, p' = .ps 0 c1 ∧ c1 % 2 = 1 ∧ 3 ≤ c1) ∨ Inv c0 p' := by
  obtain ⟨k, C, hc0, hC, hp⟩ := hp
  have hP := pow_ge k
  have hP3 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.pow_succ]; omega
  have hP3' : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
    rw [show k + 3 = (k + 2) + 1 by omega, Nat.pow_succ]; omega
  have hT : T (k + 1) + 2 = T k + 2 * 2 ^ (k + 2) := by simp only [T]; omega
  obtain ⟨P, hPd⟩ : ∃ P, 2 ^ (k + 2) = P := ⟨_, rfl⟩
  rw [hPd] at hP hP3 hT hp
  rcases hp with rfl | ⟨i, hi1, hi2, rfl⟩
  · -- a pass start of the chain: the pass begins
    obtain ⟨a, ha⟩ : ∃ a, P - 2 = a + 1 := ⟨P - 3, by omega⟩
    rw [ha] at h
    rcases (show C = 1 ∨ ∃ c, C = c + 2 by rcases C with _ | _ | c <;> first | omega | exact Or.inr ⟨c, rfl⟩)
      with rfl | ⟨c, rfl⟩
    · simp [next] at h
    · simp only [next, Option.some.injEq] at h; subst h
      right; right
      exact ⟨k, c + 2, hc0, hC, Or.inr ⟨0, by omega, by omega, by rw [hPd]; congr 1 <;> omega⟩⟩
  · rw [next_q _ _ _ (by omega) (by omega), Option.some.injEq] at h; subst h
    unfold qn
    have j1 := Nat.min_le_left (P - 3 - i) ((C - 2 * i - 1) / 2)
    have j2 := Nat.min_le_right (P - 3 - i) ((C - 2 * i - 1) / 2)
    generalize min (P - 3 - i) ((C - 2 * i - 1) / 2) = j at *
    repeat' split
    all_goals first
      | (left; simp only [Ev]; omega)
      | (right; left; exact ⟨_, rfl, by omega, by omega⟩)
      | omega
      | skip
    · -- rounds
      right; right
      exact ⟨k, C, hc0, hC, Or.inr ⟨i + j, by omega, by omega, by rw [hPd]; congr 1 <;> omega⟩⟩
    · -- end of a plain pass: the next pass start of the chain
      right; right
      refine ⟨k + 1, C + 2 - 2 * P, by omega, by omega, Or.inl ?_⟩
      rw [hP3]; congr 1 <;> omega

/-- A halting pass start inside an odd stretch: the stretch started at `PS 0 (T t + 3)`. -/
theorem inv_halt (c0 a c : Nat) (hp : Inv c0 (.ps a c)) (hc : c ≤ 1) : ∃ t, c0 = T t + 3 := by
  obtain ⟨k, C, hc0, hC, hp⟩ := hp
  rcases hp with h | ⟨i, -, -, h⟩
  · simp only [Ph.ps.injEq] at h; exact ⟨k, by omega⟩
  · exact absurd h (by simp)

/-! ## The forward direction: a doubling chain from `PS 0 (T t + 3)` halts -/

/-- One plain pass: three phases. -/
theorem plain (a c : Nat) : iter 3 (.ps (a + 2) (c + 2 * a + 7)) = some (.ps (2 * a + 6) (c + 1)) := by
  have e1 : next (.ps (a + 2) (c + 2 * a + 7)) = some (.q (a + 1) 2 (c + 2 * a + 7)) := by
    rw [show c + 2 * a + 7 = (c + 2 * a + 5) + 2 by omega]; rfl
  have e2 : next (.q (a + 1) 2 (c + 2 * a + 7)) = some (.q 0 (2 * a + 4) (c + 5)) := by
    rw [next_q _ _ _ (by omega) (by omega)]; unfold qn
    have : min (a + 1) ((c + 2 * a + 7 - 1) / 2) = a + 1 := by omega
    rw [this, if_pos (by omega)]; congr 2 <;> omega
  have e3 : next (.q 0 (2 * a + 4) (c + 5)) = some (.ps (2 * a + 6) (c + 1)) := by
    rw [next_q _ _ _ (by omega) (by omega)]; unfold qn
    rw [if_neg (by omega), if_pos (by omega)]; congr 2 <;> omega
  simp [iter, e1, e2, e3]

theorem chain (k : Nat) : ∀ c, ∃ n, iter n (.ps 2 (c + 1 + T k)) = some (.ps (2 ^ (k + 2) - 2) (c + 1)) := by
  induction k with
  | zero => intro c; exact ⟨0, by simp [iter, T]⟩
  | succ k ih =>
    intro c
    have hP := pow_ge k
    have hP3 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.pow_succ]; omega
    have hP3' : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 by omega, Nat.pow_succ]; omega
    obtain ⟨n, hn⟩ := ih (c + 2 ^ (k + 3) - 2)
    have hT : c + 1 + T (k + 1) = c + 2 ^ (k + 3) - 2 + 1 + T k := by simp only [T]; omega
    refine ⟨n + 3, ?_⟩
    rw [hT, iter_add, hn, Option.bind_some, hP3]
    generalize 2 ^ (k + 2) = P at *
    have := plain (P - 4) c
    rw [show P - 4 + 2 = P - 2 by omega, show c + 2 * (P - 4) + 7 = c + 2 * P - 2 + 1 by omega,
      show 2 * (P - 4) + 6 = 2 * P - 2 by omega] at this
    exact this

/-- **The machine halts from blank tape iff a pass start `PS 0 (T t + 3)` (`T t + 3 = 2^(t+3) - 2t - 5`) is
reached.** -/
theorem halts_iff_start :
    HaltsFromBlank ↔ ∃ k t, iter k (.ps 0 2) = some (.ps 0 (T t + 3)) := by
  rw [halts_iff]
  constructor
  · rintro ⟨k, a, c, hc, hk⟩
    apply Classical.byContradiction
    intro hno
    -- every phase reached is even, an odd start not of the family, or inside such an odd stretch
    have inv : ∀ k p, iter k (.ps 0 2) = some p →
        Ev p ∨ ∃ c0, (∀ t, c0 ≠ T t + 3) ∧ ((p = .ps 0 c0 ∧ c0 % 2 = 1 ∧ 3 ≤ c0) ∨ Inv c0 p) := by
      intro k
      induction k with
      | zero => intro p h; simp only [iter, Option.some.injEq] at h; subst h; left; simp [Ev]
      | succ k ih =>
        intro p' h'
        cases hk : iter k (.ps 0 2) with
        | none =>
          have : iter (k + 1) (.ps 0 2) = none := by rw [iter_add, hk]; rfl
          rw [this] at h'; exact absurd h' (by simp)
        | some p =>
          rw [iter_succ k _ p hk] at h'
          have notfam : ∀ c1, p' = .ps 0 c1 → ∀ t, c1 ≠ T t + 3 := by
            rintro c1 rfl t rfl; exact hno ⟨k + 1, t, by rw [iter_succ k _ p hk, h']⟩
          rcases ih p hk with he | ⟨c0, hc0, (⟨rfl, h1, h2⟩ | hi)⟩
          · rcases ev_next p p' he h' with he' | ⟨c1, rfl, h1, h2⟩
            · exact Or.inl he'
            · exact Or.inr ⟨c1, notfam c1 rfl, Or.inl ⟨rfl, h1, h2⟩⟩
          · exact Or.inr ⟨c0, hc0, Or.inr (start_next c0 h1 h2 p' h')⟩
          · rcases inv_next c0 p p' hi h' with he' | ⟨c1, rfl, h1, h2⟩ | hi'
            · exact Or.inl he'
            · exact Or.inr ⟨c1, notfam c1 rfl, Or.inl ⟨rfl, h1, h2⟩⟩
            · exact Or.inr ⟨c0, hc0, Or.inr hi'⟩
    rcases inv k _ hk with he | ⟨c0, hc0, (⟨h, -, h2⟩ | hi)⟩
    · simp only [Ev] at he; omega
    · simp only [Ph.ps.injEq] at h; omega
    · obtain ⟨t, ht⟩ := inv_halt c0 a c hi hc
      exact hc0 t ht
  · rintro ⟨k, t, hk⟩
    have e0 : next (.ps 0 (T t + 3)) = some (.ps 2 (0 + 1 + T t)) := by
      show next (.ps 0 (T t + 0 + 3)) = _; simp only [next]; congr 2; omega
    obtain ⟨n, hn⟩ := chain t 0
    refine ⟨k + 1 + n, 2 ^ (t + 2) - 2, 1, Nat.le_refl _, ?_⟩
    rw [iter_add, iter_add, hk, Option.bind_some]
    simp only [iter, e0, Option.bind_some, Option.bind_some]
    exact hn

/-- The first members of the family: 3, 9, 23, 53, ..., 1005. -/
example : T 2 + 3 = 23 ∧ T 3 + 3 = 53 ∧ T 7 + 3 = 1005 := by decide

end H149707
