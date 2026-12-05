import Loop

/-!
# The rounds as one recursion

A round of the block model, from `P n` to the next `P`, is the value of one recursive function `G`:

    G x = (3x + 7) / 2              x odd
    G 2 = 10,   G 4 = halt,   G 6 = endless loop
    G x = x + G (1 + G (x/2 − 2))   x even, x ≥ 8

`G x` is what the level of the recursion that starts at `E S p x 1` adds to `p` before it merges (the block `p`
gains `G x` ones, counting the two separators and the `q` and `r` blocks it swallows); the inner call is the pushed
sub-problem, the outer one the work that follows the pop.  From `P n` (n ≥ 5) the machine reaches `P (G n)`.  So the
machine halts from blank tape iff the evaluation of the orbit `5, G 5, G (G 5), …` meets `G 4`, and never halts if it
meets `G 6` first.

`G` is evaluated with fuel: `.out` means the fuel ran out (it says nothing about the machine).
-/

namespace H145825

open TM

inductive GR where
  | val (v : Nat)
  | halt
  | loop
  | out
  deriving DecidableEq, Repr

def GR.bind : GR → (Nat → GR) → GR
  | .val a, k => k a
  | .halt, _ => .halt
  | .loop, _ => .loop
  | .out, _ => .out

theorem GR.bind_val {r : GR} {k : Nat → GR} {g : Nat} (h : r.bind k = .val g) : ∃ a, r = .val a ∧ k a = .val g := by
  cases r with
  | val a => exact ⟨a, rfl, h⟩
  | halt => cases h
  | loop => cases h
  | out => cases h

theorem GR.bind_halt {r : GR} {k : Nat → GR} (h : r.bind k = .halt) : r = .halt ∨ ∃ a, r = .val a ∧ k a = .halt := by
  cases r with
  | val a => exact .inr ⟨a, rfl, h⟩
  | halt => exact .inl rfl
  | loop => cases h
  | out => cases h

theorem GR.bind_loop {r : GR} {k : Nat → GR} (h : r.bind k = .loop) : r = .loop ∨ ∃ a, r = .val a ∧ k a = .loop := by
  cases r with
  | val a => exact .inr ⟨a, rfl, h⟩
  | halt => cases h
  | loop => exact .inl rfl
  | out => cases h

/-- The recursion, with fuel (the depth of nested calls). -/
def G : Nat → Nat → GR
  | 0, _ => .out
  | f + 1, x =>
    if x % 2 = 1 then .val ((3 * x + 7) / 2)
    else if x = 2 then .val 10
    else if x = 4 then .halt
    else if x = 6 then .loop
    else if x < 8 then .out
    else (G f (x / 2 - 2)).bind fun a => (G f (a + 1)).bind fun b => .val (x + b)

/-- `c` reaches `c'`. -/
def Rch (c c' : Config) : Prop := ∃ t, steps t c = some c'

theorem Rch.refl (c : Config) : Rch c c := ⟨0, rfl⟩

theorem Rch.tr {c₁ c₂ c₃ : Config} (h₁ : Rch c₁ c₂) (h₂ : Rch c₂ c₃) : Rch c₁ c₃ :=
  let ⟨_, a⟩ := h₁; let ⟨_, b⟩ := h₂; ⟨_, steps_seq trans a b⟩

theorem Rch.of {t : Nat} {c c' : Config} (h : steps t c = some c') : Rch c c' := ⟨t, h⟩

theorem Rch.halts_iff {c c' : Config} (h : Rch c c') : Halts trans c ↔ Halts trans c' :=
  let ⟨_, a⟩ := h; halts_iff_of_steps' trans a

theorem rch_eq {c c₁ c₂ : Config} (h : Rch c c₁) (e : c₁ = c₂) : Rch c c₂ := e ▸ h

/-- The bulk rounds, as reachability. -/
theorem rch_rounds (S : List Nat) (q j p r : Nat) :
    Rch (E S (p + 1) (q + 2 * j + 2) (r + 1)) (E S (p + 1 + 2 * j) (q + 2) (r + 1 + j)) := .of (rounds S q j p r)

/-- Even `x = 2m + 4` (`m ≥ 1`): the rounds and the push. -/
theorem rch_descend (S : List Nat) (p m : Nat) :
    Rch (E S (p + 1) (2 * m + 6) 1) (E ((p + 2 * m + 7) :: S) 1 (m + 1) 1) := by
  have h1 := rch_rounds S 0 (m + 2) p 0
  rw [show 0 + 2 * (m + 2) + 2 = 2 * m + 6 by omega, show p + 1 + 2 * (m + 2) = (p + 2 * m + 4) + 1 by omega,
    show 0 + 1 + (m + 2) = m + 3 by omega] at h1
  have h2 := sweep_push S (p + 2 * m + 4) m
  rw [show p + 2 * m + 4 + 3 = p + 2 * m + 7 by omega] at h2
  exact h1.tr (.of h2)

/-- One level of the recursion: from `E S (p+1) x 1` to the merge point, with `p + G x` ones to merge. -/
theorem level : ∀ f x g, G f x = .val g → ∀ S p, ∃ a b, Rch (E S (p + 1) x 1) (E S (a + 1) 1 (b + 1)) ∧
    a + b + 5 = p + g := by
  intro f
  induction f with
  | zero => intro x g h; cases h
  | succ f ih =>
    intro x g h S p
    simp only [G] at h
    by_cases hx : x % 2 = 1
    · rw [if_pos hx] at h
      cases h
      by_cases h1 : x = 1
      · subst h1; exact ⟨p, 0, .refl _, by omega⟩
      · obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 3 := ⟨(x - 3) / 2, by omega⟩
        have r1 := rch_rounds S 1 k p 0
        have r2 := sweep_q3 S (p + 2 * k) k
        rw [show 1 + 2 * k + 2 = 2 * k + 3 by omega, show 1 + 2 = 3 by rfl, show 0 + 1 + k = k + 1 by omega,
          show p + 1 + 2 * k = p + 2 * k + 1 by omega] at r1
        refine ⟨p + 2 * k + 2, k + 1, r1.tr (rch_eq (.of r2) (by simp only [show p + 2 * k + 3 = p + 2 * k + 2 + 1 by omega,
          show k + 2 = k + 1 + 1 by omega])), by omega⟩
    rw [if_neg hx] at h
    by_cases h2 : x = 2
    · rw [if_pos h2] at h; cases h; subst h2
      have r1 := sweep_q2r1 S p
      have r2 := sweep_q3 S (p + 2) 0
      exact ⟨p + 4, 1, (Rch.of r1).tr (.of r2), by omega⟩
    rw [if_neg h2] at h
    by_cases h4 : x = 4
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    by_cases h6 : x = 6
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h8 : x < 8
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 8 := ⟨(x - 8) / 2, by omega⟩
    obtain ⟨a1, ha1, h⟩ := GR.bind_val h
    obtain ⟨b1, hb1, h⟩ := GR.bind_val h
    cases h
    rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha1
    -- descend and push
    have d := rch_descend S p (m + 1)
    rw [show 2 * (m + 1) + 6 = 2 * m + 8 by omega, show p + 2 * (m + 1) + 7 = p + 2 * m + 9 by omega,
      show m + 1 + 1 = m + 2 by omega] at d
    -- the pushed sub-problem
    obtain ⟨a, b, hs, eab⟩ := ih (m + 2) a1 ha1 ((p + 2 * m + 9) :: S) 0
    -- pop
    have hp := sweep_pop (p + 2 * m + 9) S a b
    rw [show a + b + 6 = a1 + 1 by omega, show p + 2 * m + 9 = (p + 2 * m + 8) + 1 by omega] at hp
    -- the work after the pop
    obtain ⟨a', b', ho, eab'⟩ := ih (a1 + 1) b1 hb1 S (p + 2 * m + 8)
    exact ⟨a', b', d.tr (hs.tr ((Rch.of hp).tr ho)), by omega⟩

/-- A level whose evaluation meets `G 4` halts. -/
theorem level_halt : ∀ f x, G f x = .halt → ∀ S p, Halts trans (E S (p + 1) x 1) := by
  intro f
  induction f with
  | zero => intro x h; cases h
  | succ f ih =>
    intro x h S p
    simp only [G] at h
    by_cases hx : x % 2 = 1
    · rw [if_pos hx] at h; cases h
    rw [if_neg hx] at h
    by_cases h2 : x = 2
    · rw [if_pos h2] at h; cases h
    rw [if_neg h2] at h
    by_cases h4 : x = 4
    · subst h4
      have r1 := rch_rounds S 0 1 p 0
      obtain ⟨c, hc, hh⟩ := sweep_halt S (p + 2)
      refine (r1.halts_iff).2 ⟨20, c, ?_, hh⟩
      simpa only [show p + 1 + 2 * 1 = p + 2 + 1 by omega, show 0 + 2 = 2 by rfl, show 0 + 1 + 1 = 2 by rfl] using hc
    rw [if_neg h4] at h
    by_cases h6 : x = 6
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h8 : x < 8
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 8 := ⟨(x - 8) / 2, by omega⟩
    have d := rch_descend S p (m + 1)
    rw [show 2 * (m + 1) + 6 = 2 * m + 8 by omega, show p + 2 * (m + 1) + 7 = p + 2 * m + 9 by omega,
      show m + 1 + 1 = m + 2 by omega] at d
    rcases GR.bind_halt h with ha | ⟨a1, ha1, h⟩
    · rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha
      exact d.halts_iff.2 (ih (m + 2) ha _ 0)
    rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha1
    rcases GR.bind_halt h with hb | ⟨b1, _, h⟩
    · obtain ⟨a, b, hs, eab⟩ := level f (m + 2) a1 ha1 ((p + 2 * m + 9) :: S) 0
      have hp := sweep_pop (p + 2 * m + 9) S a b
      rw [show a + b + 6 = a1 + 1 by omega, show p + 2 * m + 9 = (p + 2 * m + 8) + 1 by omega] at hp
      exact (d.tr (hs.tr (.of hp))).halts_iff.2 (ih (a1 + 1) hb S _)
    · cases h

/-- A level whose evaluation meets `G 6` never halts. -/
theorem level_loop : ∀ f x, G f x = .loop → ∀ S p, ¬ Halts trans (E S (p + 1) x 1) := by
  intro f
  induction f with
  | zero => intro x h; cases h
  | succ f ih =>
    intro x h S p
    simp only [G] at h
    by_cases hx : x % 2 = 1
    · rw [if_pos hx] at h; cases h
    rw [if_neg hx] at h
    by_cases h2 : x = 2
    · rw [if_pos h2] at h; cases h
    rw [if_neg h2] at h
    by_cases h4 : x = 4
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    by_cases h6 : x = 6
    · subst h6
      have r1 := rch_rounds S 0 2 p 0
      rw [show 0 + 2 * 2 + 2 = 6 by rfl, show p + 1 + 2 * 2 = (p + 4) + 1 by omega, show 0 + 2 = 2 by rfl,
        show 0 + 1 + 2 = 3 by rfl] at r1
      exact fun hh => loop_never S (p + 4) (r1.halts_iff.1 hh)
    rw [if_neg h6] at h
    by_cases h8 : x < 8
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 8 := ⟨(x - 8) / 2, by omega⟩
    have d := rch_descend S p (m + 1)
    rw [show 2 * (m + 1) + 6 = 2 * m + 8 by omega, show p + 2 * (m + 1) + 7 = p + 2 * m + 9 by omega,
      show m + 1 + 1 = m + 2 by omega] at d
    rcases GR.bind_loop h with ha | ⟨a1, ha1, h⟩
    · rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha
      exact fun hh => ih (m + 2) ha _ 0 (d.halts_iff.1 hh)
    rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha1
    rcases GR.bind_loop h with hb | ⟨b1, _, h⟩
    · obtain ⟨a, b, hs, eab⟩ := level f (m + 2) a1 ha1 ((p + 2 * m + 9) :: S) 0
      have hp := sweep_pop (p + 2 * m + 9) S a b
      rw [show a + b + 6 = a1 + 1 by omega, show p + 2 * m + 9 = (p + 2 * m + 8) + 1 by omega] at hp
      exact fun hh => ih (a1 + 1) hb S _ ((d.tr (hs.tr (.of hp))).halts_iff.1 hh)
    · cases h

/-! ## From `P n` to `P (G n)` -/

/-- Even `n = 2m + 8`: from `P n` to the push of `n` and the sub-problem `m + 2 = n/2 − 2`. -/
theorem top_descend (m : Nat) : Rch (P (2 * m + 8)) (E [2 * m + 8] 1 (m + 2) 1) := by
  have h0 := from_P (2 * m + 4)
  rw [show 2 * m + 4 + 4 = 2 * m + 8 by omega, show 2 * m + 4 + 2 = 0 + 2 * (m + 2) + 2 by omega,
    show (2 : Nat) = 1 + 1 by rfl] at h0
  have r1 := rch_rounds [] 0 (m + 2) 1 1
  rw [show 1 + 1 + 2 * (m + 2) = (2 * m + 5) + 1 by omega, show 0 + 2 = 2 by rfl,
    show 1 + 1 + (m + 2) = (m + 1) + 3 by omega] at r1
  have h2 := sweep_push [] (2 * m + 5) (m + 1)
  rw [show 2 * m + 5 + 3 = 2 * m + 8 by omega] at h2
  exact (Rch.of h0).tr (r1.tr (.of h2))

/-- A round: from `P n` (n ≥ 5) the machine reaches `P (G n)`. -/
theorem round_val (f n g : Nat) (hn : 5 ≤ n) (h : G f n = .val g) : Rch (P n) (P g) := by
  cases f with
  | zero => cases h
  | succ f =>
    simp only [G] at h
    by_cases hx : n % 2 = 1
    · rw [if_pos hx] at h; cases h
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 5 := ⟨(n - 5) / 2, by omega⟩
      have h0 := from_P (2 * k + 1)
      rw [show 2 * k + 1 + 4 = 2 * k + 5 by omega, show 2 * k + 1 + 2 = 1 + 2 * k + 2 by omega,
        show (2 : Nat) = 1 + 1 by rfl] at h0
      have r1 := rch_rounds [] 1 k 1 1
      rw [show 1 + 1 + 2 * k = (2 * k + 1) + 1 by omega, show 1 + 2 = 3 by rfl,
        show 1 + 1 + k = (k + 1) + 1 by omega] at r1
      have r2 := sweep_q3 [] (2 * k + 1) (k + 1)
      rw [show 2 * k + 1 + 3 = (2 * k + 3) + 1 by omega, show k + 1 + 2 = (k + 2) + 1 by omega] at r2
      have r3 := sweep_pop_nil (2 * k + 3) (k + 2)
      have r4 := to_P (3 * k + 10)
      rw [show 2 * k + 3 + (k + 2) + 6 = 3 * k + 10 + 1 by omega] at r3
      rw [show (3 * (2 * k + 5) + 7) / 2 = 3 * k + 10 + 1 by omega]
      exact (Rch.of h0).tr (r1.tr ((Rch.of r2).tr ((Rch.of r3).tr (.of r4))))
    rw [if_neg hx] at h
    by_cases h2 : n = 2
    · omega
    rw [if_neg h2] at h
    by_cases h4 : n = 4
    · omega
    rw [if_neg h4] at h
    by_cases h6 : n = 6
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h8 : n < 8
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 8 := ⟨(n - 8) / 2, by omega⟩
    obtain ⟨a1, ha1, h⟩ := GR.bind_val h
    obtain ⟨b1, hb1, h⟩ := GR.bind_val h
    cases h
    rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha1
    obtain ⟨a, b, hs, eab⟩ := level f (m + 2) a1 ha1 [2 * m + 8] 0
    have hp := sweep_pop (2 * m + 8) [] a b
    rw [show a + b + 6 = a1 + 1 by omega, show 2 * m + 8 = (2 * m + 7) + 1 by omega] at hp
    obtain ⟨a', b', ho, eab'⟩ := level f (a1 + 1) b1 hb1 [] (2 * m + 7)
    have hz := sweep_pop_nil a' b'
    have ht := to_P (2 * m + 7 + b1)
    rw [show a' + b' + 6 = 2 * m + 7 + b1 + 1 by omega] at hz
    rw [show 2 * m + 8 + b1 = 2 * m + 7 + b1 + 1 by omega]
    exact (top_descend m).tr (hs.tr ((Rch.of hp).tr (ho.tr ((Rch.of hz).tr (.of ht)))))

theorem round_halt (f n : Nat) (hn : 5 ≤ n) (h : G f n = .halt) : Halts trans (P n) := by
  cases f with
  | zero => cases h
  | succ f =>
    simp only [G] at h
    by_cases hx : n % 2 = 1
    · rw [if_pos hx] at h; cases h
    rw [if_neg hx, if_neg (by omega : ¬ n = 2), if_neg (by omega : ¬ n = 4)] at h
    by_cases h6 : n = 6
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h8 : n < 8
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 8 := ⟨(n - 8) / 2, by omega⟩
    rcases GR.bind_halt h with ha | ⟨a1, ha1, h⟩
    · rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha
      exact (top_descend m).halts_iff.2 (level_halt f (m + 2) ha _ 0)
    rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha1
    rcases GR.bind_halt h with hb | ⟨b1, _, h⟩
    · obtain ⟨a, b, hs, eab⟩ := level f (m + 2) a1 ha1 [2 * m + 8] 0
      have hp := sweep_pop (2 * m + 8) [] a b
      rw [show a + b + 6 = a1 + 1 by omega, show 2 * m + 8 = (2 * m + 7) + 1 by omega] at hp
      exact ((top_descend m).tr (hs.tr (.of hp))).halts_iff.2 (level_halt f (a1 + 1) hb [] _)
    · cases h

theorem round_loop (f n : Nat) (hn : 5 ≤ n) (h : G f n = .loop) : ¬ Halts trans (P n) := by
  cases f with
  | zero => cases h
  | succ f =>
    simp only [G] at h
    by_cases hx : n % 2 = 1
    · rw [if_pos hx] at h; cases h
    rw [if_neg hx, if_neg (by omega : ¬ n = 2), if_neg (by omega : ¬ n = 4)] at h
    by_cases h6 : n = 6
    · subst h6
      have h0 := from_P 2
      have r1 := rch_rounds [] 0 1 1 1
      rw [show 1 + 1 + 2 * 1 = 3 + 1 by rfl, show 0 + 2 = 2 by rfl, show 1 + 1 + 1 = 3 by rfl] at r1
      exact fun hh => loop_never [] 3 (((Rch.of h0).tr r1).halts_iff.1 hh)
    rw [if_neg h6] at h
    by_cases h8 : n < 8
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 8 := ⟨(n - 8) / 2, by omega⟩
    rcases GR.bind_loop h with ha | ⟨a1, ha1, h⟩
    · rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha
      exact fun hh => level_loop f (m + 2) ha _ 0 ((top_descend m).halts_iff.1 hh)
    rw [show (2 * m + 8) / 2 - 2 = m + 2 by omega] at ha1
    rcases GR.bind_loop h with hb | ⟨b1, _, h⟩
    · obtain ⟨a, b, hs, eab⟩ := level f (m + 2) a1 ha1 [2 * m + 8] 0
      have hp := sweep_pop (2 * m + 8) [] a b
      rw [show a + b + 6 = a1 + 1 by omega, show 2 * m + 8 = (2 * m + 7) + 1 by omega] at hp
      exact fun hh => level_loop f (a1 + 1) hb [] _ (((top_descend m).tr (hs.tr (.of hp))).halts_iff.1 hh)
    · cases h

/-! ## The orbit from blank tape -/

/-- `k` rounds from `n`: the value reached, or the halt / loop met on the way. -/
def orbitG (f : Nat) : Nat → Nat → GR
  | 0, n => .val n
  | k + 1, n => if 5 ≤ n then (G f n).bind (orbitG f k) else .out

theorem G_ge (f x g : Nat) (h : G f x = .val g) (hx : 5 ≤ x) : 5 ≤ g := by
  cases f with
  | zero => cases h
  | succ f =>
    simp only [G] at h
    by_cases hx1 : x % 2 = 1
    · rw [if_pos hx1] at h; cases h; omega
    rw [if_neg hx1, if_neg (by omega : ¬ x = 2), if_neg (by omega : ¬ x = 4)] at h
    by_cases h6 : x = 6
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h8 : x < 8
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    obtain ⟨_, _, h⟩ := GR.bind_val h
    obtain ⟨_, _, h⟩ := GR.bind_val h
    cases h; omega

theorem orbitG_val (f : Nat) : ∀ k n g, orbitG f k n = .val g → Rch (P n) (P g) := by
  intro k
  induction k with
  | zero => intro n g h; cases h; exact .refl _
  | succ k ih =>
    intro n g h
    simp only [orbitG] at h
    by_cases hn : 5 ≤ n
    · rw [if_pos hn] at h
      obtain ⟨a, ha, h⟩ := GR.bind_val h
      exact (round_val f n a hn ha).tr (ih a g h)
    · rw [if_neg hn] at h; cases h

theorem orbitG_halt (f : Nat) : ∀ k n, orbitG f k n = .halt → Halts trans (P n) := by
  intro k
  induction k with
  | zero => intro n h; cases h
  | succ k ih =>
    intro n h
    simp only [orbitG] at h
    by_cases hn : 5 ≤ n
    · rw [if_pos hn] at h
      rcases GR.bind_halt h with ha | ⟨a, ha, h⟩
      · exact round_halt f n hn ha
      · exact (round_val f n a hn ha).halts_iff.2 (ih a h)
    · rw [if_neg hn] at h; cases h

theorem orbitG_loop (f : Nat) : ∀ k n, orbitG f k n = .loop → ¬ Halts trans (P n) := by
  intro k
  induction k with
  | zero => intro n h; cases h
  | succ k ih =>
    intro n h
    simp only [orbitG] at h
    by_cases hn : 5 ≤ n
    · rw [if_pos hn] at h
      rcases GR.bind_loop h with ha | ⟨a, ha, h⟩
      · exact round_loop f n hn ha
      · exact fun hh => ih a h ((round_val f n a hn ha).halts_iff.1 hh)
    · rw [if_neg hn] at h; cases h

/-- The two-way decision from blank tape: an evaluation that meets `G 4` proves a halt, one that meets `G 6` proves
that the machine never halts. -/
theorem halts_of_orbitG {f k : Nat} (h : orbitG f k 5 = .halt) : HaltsFromBlank :=
  (Rch.of init_P5).halts_iff.2 (orbitG_halt f k 5 h)

theorem not_halts_of_orbitG {f k : Nat} (h : orbitG f k 5 = .loop) : ¬ HaltsFromBlank :=
  fun hh => orbitG_loop f k 5 h ((Rch.of init_P5).halts_iff.1 hh)

/-- After `k` rounds without a halt or a loop, the machine is still running (at some `P g`). -/
theorem running_of_orbitG {f k g : Nat} (h : orbitG f k 5 = .val g) : Rch init (P g) :=
  (Rch.of init_P5).tr (orbitG_val f k 5 g h)

def isVal : GR → Bool
  | .val _ => true
  | _ => false

theorem running_of_isVal {f k : Nat} (h : isVal (orbitG f k 5) = true) : ∃ g, Rch init (P g) := by
  cases e : orbitG f k 5 with
  | val g => exact ⟨g, running_of_orbitG e⟩
  | halt => rw [e] at h; cases h
  | loop => rw [e] at h; cases h
  | out => rw [e] at h; cases h

/-- Sanity check against the earlier model: rounds 1 to 13 from `P 5`, by the kernel. -/
theorem orbitG_first : (List.range 14).map (fun k => orbitG 100 k 5) =
    [5, 11, 20, 67, 104, 277, 419, 632, 2070, 5378, 11434, 24303, 36458, 77479].map GR.val := by decide +kernel

/-- `k` rounds from `P 5` end at a value of at least `2^b` bits' worth (and so without a halt or a loop). -/
def reachesBig (f k b : Nat) : Bool :=
  match orbitG f k 5 with
  | .val g => decide (2 ^ b ≤ g)
  | _ => false

theorem running_of_reachesBig {f k b : Nat} (h : reachesBig f k b = true) : ∃ g, Rch init (P g) ∧ 2 ^ b ≤ g := by
  unfold reachesBig at h
  cases e : orbitG f k 5 with
  | val g => rw [e] at h; exact ⟨g, running_of_orbitG e, of_decide_eq_true h⟩
  | halt => rw [e] at h; cases h
  | loop => rw [e] at h; cases h
  | out => rw [e] at h; cases h

/-- 1,500 rounds from `P 5` with no halt and no loop, by compiled evaluation (about 5 minutes, almost all of it
round 697, whose recursion makes 5.7 million calls); the run is then at `P g` with `g` of 397,876 bits.  Each round
from `P g` takes more than `g` steps, so this is far beyond the 650 rounds of `Orbit.lean`. -/
theorem orbitG_native : reachesBig 1000000000 1500 397875 = true := by native_decide

theorem running_native : ∃ g, Rch init (P g) ∧ 2 ^ 397875 ≤ g := running_of_reachesBig orbitG_native

end H145825
