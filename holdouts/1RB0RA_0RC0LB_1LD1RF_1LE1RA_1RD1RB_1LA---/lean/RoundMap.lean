/-!
# The round map on numbers

The round rule of the table shared by 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---, 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---
and 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---, as a relation and as a function on numbers, with no reference to the
machine.  What it means for the machine: `Rounds.lean` (`Good.run`), `AllRounds.lean` (`halts_of_rounds`,
`rounds_of_halts`), `Reach.lean` (`halt0`, `halt0_iter`, ..).  This file imports nothing, so that arithmetic about the
map can be done on its own.
-/

set_option linter.unusedSimpArgs false

namespace H97509

/-- the levels: 0, 1, 3, 6, 11, 19, 32, ... -/
def v : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => v (n + 1) + v n + 2

theorem v_le (n : Nat) : v n ≤ v (n+1) := by
  cases n with
  | zero => decide
  | succ n => show v (n+1) ≤ v (n+1) + v n + 2; omega

/-- the numbers of a round start: level, counter, blocks, last block -/
structure Nums where
  m : Nat
  j : Nat
  r : List Nat
  N : Nat
  deriving DecidableEq, Repr

/-- The round rule as a relation between numbers. -/
inductive Next : Nums → Nums → Prop
  | up (m e : Nat) (r : List Nat) (N : Nat) :
      Next ⟨m, v m + (e + 2), r, N⟩ ⟨m+1, e+1, r ++ [N+1], N + 1 + e + r.sum⟩
  | down (m j q : Nat) (r : List Nat) (N : Nat) (h : v (m+2) = j + (q + 2)) :
      Next ⟨m+2, j, r, N⟩ ⟨m, v (m+2) + j + 2, r, 2*N + r.sum + q + 1⟩
  | below (m j e : Nat) (r : List Nat) (N : Nat) (h : v (m+2) = j + 1) (h' : 2 * v (m+2) + 1 = v m + (e + 2)) :
      Next ⟨m+2, j, r, N⟩ ⟨m+1, e+1, r ++ [2*N+1+r.sum], 2*N + 1 + r.sum + e + r.sum⟩
  | eat (m a : Nat) (r : List Nat) (N : Nat) :
      Next ⟨m+1, v (m+1), a :: r, N⟩ ⟨m, v (m+2) + 1 + a, r, N + v (m+2) + 2⟩
  | bump (m a q : Nat) (r : List Nat) (N : Nat) (h : v (m+2) = a + 2 + q) :
      Next ⟨m+1, v (m+1) + 1, a :: r, N⟩ ⟨m, v (m+2) + 1, (a+1) :: r ++ [N+1], 3*N + 3*r.sum + a + v (m+2)⟩

/-- what every round start from the second on satisfies -/
structure Good (s : Nums) : Prop where
  j : 1 ≤ s.j
  r : ∀ a ∈ s.r, 1 ≤ a
  N : 3 ≤ s.N
  fresh : v s.m + 2 ≤ s.j ∨ s.r ≠ []

/-- a used-up counter in front of a first block larger than `v (m+1) - 2` -/
def Hard (s : Nums) : Prop := ∃ m a r N, s = ⟨m, v m + 1, a :: r, N⟩ ∧ v (m+1) < a + 2

theorem Good.next {s t : Nums} (g : Good s) (h : Next s t) : Good t := by
  obtain ⟨hj, hr, hN, hf⟩ := g
  cases h with
  | up m e r N =>
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx; exact hr x hx; omega
  | down m j q r N h =>
    have := v_le m; have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
    exact ⟨by simp only; omega, hr, by simp only at hN ⊢; omega, .inl (by simp only; omega)⟩
  | below m j e r N h h' =>
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx; exact hr x hx; omega
  | eat m a r N =>
    have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
    have := hr a (by simp)
    exact ⟨by simp only; omega, fun x hx => hr x (by simp [hx]), by simp only at hN ⊢; omega, .inl (by simp only; omega)⟩
  | bump m a q r N h =>
    have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inl (by simp only; omega)⟩
    intro x hx; simp at hx; rcases hx with hx | hx | hx; omega; exact hr x (by simp [hx]); omega

/-- **Every ordinary round, for every level, counter and stack.** -/
theorem Good.next_or_hard {s : Nums} (g : Good s) : (∃ t, Next s t) ∨ Hard s := by
  obtain ⟨m, j, r, N⟩ := s
  obtain ⟨hj, hr, hN, hf⟩ := g
  simp only at hj hr hN hf
  by_cases h1 : v m + 2 ≤ j
  · obtain ⟨e, rfl⟩ : ∃ e, j = v m + (e + 2) := ⟨j - v m - 2, by omega⟩
    exact .inl ⟨_, .up m e r N⟩
  obtain ⟨a, r, rfl⟩ : ∃ a r', r = a :: r' := by
    cases r with
    | nil => simp [h1] at hf
    | cons a r => exact ⟨a, r, rfl⟩
  by_cases h2 : j = v m + 1
  · subst h2
    by_cases h3 : v (m+1) < a + 2
    · exact .inr ⟨m, a, r, N, rfl, h3⟩
    · have ha := hr a (by simp)
      cases m with
      | zero => simp [v] at h3
      | succ m => exact .inl ⟨_, .bump m a (v (m+2) - a - 2) r N (by change ¬ v (m+2) < a + 2 at h3; omega)⟩
  by_cases h3 : j = v m
  · subst h3
    cases m with
    | zero => simp [v] at hj
    | succ m => exact .inl ⟨_, .eat m a r N⟩
  match m with
  | 0 => simp [v] at h1 h2 h3; omega
  | 1 => simp [v] at h1 h2 h3; omega
  | m + 2 =>
    by_cases h4 : v (m+2) = j + 1
    · have := v_le m; have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
      exact .inl ⟨_, .below m j (2 * v (m+2) + 1 - v m - 2) (a :: r) N h4 (by omega)⟩
    · exact .inl ⟨_, .down m j (v (m+2) - j - 2) (a :: r) N (by omega)⟩

/-- any number of ordinary rounds -/
inductive Nexts : Nums → Nums → Prop
  | refl (s : Nums) : Nexts s s
  | step {s t u : Nums} : Next s t → Nexts t u → Nexts s u

/-- the total after a hard round with first block `a`, before anything is added: `N + a + r.sum` -/
abbrev N2 (a : Nat) (r : List Nat) (N : Nat) : Nat := N + a + r.sum
abbrev r3 (a : Nat) (r : List Nat) (N : Nat) : List Nat := r ++ [N+1] ++ [N2 a r N + 1]
abbrev N3 (m a : Nat) (r : List Nat) (N : Nat) : Nat := N2 a r N + (a - v (m+1) - 1) + (r ++ [N+1]).sum
abbrev N4 (m z : Nat) (r : List Nat) (N : Nat) : Nat :=
  N3 m (v (m+3) + 1 + z) r N + (z+1) + (r3 (v (m+3) + 1 + z) r N).sum

/-- The hard rounds: a used-up counter in front of a first block larger than `v (m+1) - 2`. -/
inductive HardNext : Nums → Nums → Prop
  | low (m a : Nat) (r : List Nat) (N : Nat) (h : a + 1 = v (m+1)) :
      HardNext ⟨m, v m + 1, a :: r, N⟩ ⟨m, v m + 2, (a+1) :: (r ++ [N+1]) ++ [2 * N2 a r N + 1 + (r ++ [N+1]).sum],
        2 * N2 a r N + 1 + (r ++ [N+1]).sum + (v m + 1) + ((a+1) :: (r ++ [N+1])).sum⟩
  | mid (m a : Nat) (r : List Nat) (N : Nat) (h1 : v (m+1) + 2 ≤ a) (h2 : a + 3 ≤ v (m+3)) :
      HardNext ⟨m, v m + 1, a :: r, N⟩ ⟨m, v m + 2, (a+1) :: r3 a r N, 6*N + 6*r.sum + 4*a + v m + 4⟩
  | top (m a : Nat) (r : List Nat) (N : Nat) (h : a + 2 = v (m+3)) :
      HardNext ⟨m, v m + 1, a :: r, N⟩ ⟨m+1, 1, (a+1) :: r3 a r N ++ [2 * N3 m a r N + 1 + (r3 a r N).sum],
        2 * N3 m a r N + 1 + (r3 a r N).sum + ((a+1) :: r3 a r N).sum⟩
  | upper (m z : Nat) (r : List Nat) (N : Nat) (h : z + 3 ≤ v (m+3)) :
      HardNext ⟨m, v m + 1, (v (m+3) + 1 + z) :: r, N⟩
        ⟨m+1, 1, (v (m+3) + 1 + z + 1) :: (r3 (v (m+3) + 1 + z) r N ++ [N3 m (v (m+3) + 1 + z) r N + 1]),
          2 * N4 m z r N + 1 + (r3 (v (m+3) + 1 + z) r N ++ [N3 m (v (m+3) + 1 + z) r N + 1]).sum + (v (m+3) - z - 3)⟩
  | merge (m n : Nat) (r r' : List Nat) (N : Nat) (h : r ++ [N+1] = (n+1) :: r') :
      HardNext ⟨m, v m + 1, v (m+1) :: r, N⟩
        ⟨m, v m + 2, (v (m+1) + 1 + (n+1)) :: r', N + v (m+1) + r.sum + v (m+1) + v m + 4⟩
  | mergeTop (m a n : Nat) (r r' : List Nat) (N : Nat) (h : a + 1 = v (m+3)) (h' : r3 a r N = (n+1) :: r') :
      HardNext ⟨m, v m + 1, a :: r, N⟩ ⟨m+1, 1, (a + 1 + (n+1)) :: r', N3 m a r N + a + 3⟩
  | wlow (m n : Nat) (r : List Nat) (N : Nat) (h : n + 2 ≤ v (m+2)) :
      HardNext ⟨m, v m + 1, (v (m+1) + 1) :: n :: r, N⟩
        ⟨m, v m + 2, (v (m+1) + 1) :: (n+1) :: (r ++ [N+1] ++ [N + (v (m+1) + 1) + n + r.sum + 1]),
          6*N + 6*r.sum + 4*n + 4*(v (m+1) + 1) + v m + 4⟩
  | wnest (m n : Nat) (r : List Nat) (N : Nat) (h1 : v (m+2) + 2 ≤ n) (h2 : n + 3 ≤ v (m+4)) :
      HardNext ⟨m, v m + 1, (v (m+1) + 1) :: n :: r, N⟩
        ⟨m+1, 1, (v (m+1) + 1) :: (n+1) :: (r ++ [N+1] ++ [N + (v (m+1) + 1) + n + r.sum + 1] ++
          [2*N + 2*n + 2*r.sum + (v (m+1) + 1) + 2]), 12*N + 10*n + 12*r.sum + 7*(v (m+1) + 1) + 9⟩

/-- a first block that makes the machine halt -/
def Fatal (s : Nums) : Prop := ∃ m a r N, s = ⟨m+1, v (m+1) + 1, a :: r, N⟩ ∧ 2 * v (m+4) ≤ a

/-- two exact sizes of the first block that make the machine halt, depending on the second block -/
def ExactHalt (s : Nums) : Prop := ∃ m a n r N, s = ⟨m+1, v (m+1) + 1, a :: n :: r, N⟩ ∧
  (a = v (m+4) ∧ v (m+4) ≤ n ∨ a = v (m+2) + 1 ∧ v (m+5) ≤ n + 1)

/-- what is not covered: three exact sizes, and a large block at level 0 -/
def Exact (s : Nums) : Prop := ∃ m a r N, s = ⟨m, v m + 1, a :: r, N⟩ ∧
  (a = v (m+1) + 1 ∨ a = v (m+3) ∨ a + 1 = 2 * v (m+3) ∨ m = 0 ∧ 2 * v 3 ≤ a)

theorem Good.hardNext {s t : Nums} (g : Good s) (h : HardNext s t) : Good t := by
  obtain ⟨hj, hr, hN, hf⟩ := g
  cases h with
  | low m a r N h =>
    refine ⟨by simp, ?_, by simp only [N2, N3, N4] at hN ⊢; omega, .inl (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx | hx | hx; omega; exact hr x (by simp [hx]); omega; omega
  | mid m a r N h1 h2 =>
    refine ⟨by simp, ?_, by simp only [N2, N3, N4] at hN ⊢; omega, .inl (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx | hx | hx; omega; exact hr x (by simp [hx]); omega; omega
  | top m a r N h =>
    refine ⟨by simp, ?_, by simp only [N2, N3, N4] at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx | hx | hx | hx; omega; exact hr x (by simp [hx]); omega; omega; omega
  | upper m z r N h =>
    refine ⟨by simp, ?_, by simp only [N2, N3, N4] at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx | hx | hx | hx; omega; exact hr x (by simp [hx]); omega; omega; omega
  | merge m n r r' N h =>
    have hr2 : ∀ x ∈ r ++ [N+1], 1 ≤ x := by
      intro x hx; simp at hx; rcases hx with hx | hx; exact hr x (by simp [hx]); omega
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with hx | hx; omega; exact hr2 x (by rw [h]; simp [hx])
  | mergeTop m a n r r' N h h' =>
    have hr2 : ∀ x ∈ r3 a r N, 1 ≤ x := by
      intro x hx; simp [r3] at hx; rcases hx with hx | hx | hx; exact hr x (by simp [hx]); omega; omega
    refine ⟨by simp, ?_, by simp only [N3, N2] at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with hx | hx; omega; exact hr2 x (by rw [h']; simp [hx])
  | wlow m n r N h =>
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx | hx | hx | hx; omega; have := hr n (by simp); omega
    exact hr x (by simp [hx]); omega; omega
  | wnest m n r N h1 h2 =>
    refine ⟨by simp, ?_, by simp only at hN ⊢; omega, .inr (by simp)⟩
    intro x hx; simp at hx; rcases hx with hx | hx | hx | hx | hx | hx; omega; have := hr n (by simp); omega
    exact hr x (by simp [hx]); omega; omega; omega

/-- one round, ordinary or hard -/
def Round (s t : Nums) : Prop := Next s t ∨ HardNext s t

theorem Good.of_round {s t : Nums} (g : Good s) (h : Round s t) : Good t :=
  h.elim g.next g.hardNext

/-- **Every round start goes on, halts, or has one of the exact sizes.** -/
theorem Good.cases {s : Nums} (g : Good s) : (∃ t, Round s t) ∨ Fatal s ∨ Exact s := by
  rcases g.next_or_hard with ⟨t, h⟩ | ⟨m, a, r, N, rfl, h⟩
  · exact .inl ⟨t, .inl h⟩
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  by_cases c : (a = v (m+1) + 1 ∨ a = v (m+3) ∨ a + 1 = 2 * v (m+3) ∨ m = 0 ∧ 2 * v 3 ≤ a)
  · exact .inr (.inr ⟨m, a, r, N, rfl, c⟩)
  have split : ∀ K : List Nat, (∀ x ∈ K, 1 ≤ x) → ∀ y, 1 ≤ y → ∃ n r', K ++ [y] = (n+1) :: r' := by
    intro K hK y hy
    cases K with
    | nil => exact ⟨y - 1, [], by simp; omega⟩
    | cons x K => exact ⟨x - 1, K ++ [y], by have := hK x (by simp); simp; omega⟩
  have hr : ∀ x ∈ r, 1 ≤ x := fun x hx => g.r x (by simp [hx])
  by_cases c0 : a = v (m+1)
  · subst c0
    obtain ⟨n, r', h2⟩ := split r hr (N+1) (by omega)
    exact .inl ⟨_, .inr (.merge m n r r' N h2)⟩
  by_cases c0' : a + 1 = v (m+3)
  · have hr2 : ∀ x ∈ r ++ [N+1], 1 ≤ x := by
      intro x hx; simp at hx; rcases hx with hx | hx; exact hr x hx; omega
    obtain ⟨n, r', h3⟩ := split (r ++ [N+1]) hr2 (N2 a r N + 1) (by omega)
    exact .inl ⟨_, .inr (.mergeTop m a n r r' N c0' h3)⟩
  by_cases c1 : a + 1 = v (m+1)
  · exact .inl ⟨_, .inr (.low m a r N c1)⟩
  by_cases c2 : a + 3 ≤ v (m+3)
  · exact .inl ⟨_, .inr (.mid m a r N (by omega) c2)⟩
  by_cases c3 : a + 2 = v (m+3)
  · exact .inl ⟨_, .inr (.top m a r N c3)⟩
  by_cases c4 : a + 2 ≤ 2 * v (m+3)
  · obtain ⟨z, rfl⟩ : ∃ z, a = v (m+3) + 1 + z := ⟨a - v (m+3) - 1, by omega⟩
    exact .inl ⟨_, .inr (.upper m z r N (by omega))⟩
  · have c5 : a + 1 ≠ 2 * v (m+3) := fun h => c (.inr (.inr (.inl h)))
    have c6 : 2 * v (m+3) ≤ a := by omega
    cases m with
    | zero => exact absurd (.inr (.inr (.inr ⟨rfl, c6⟩))) c
    | succ m => exact .inr (.inl ⟨m, a, r, N, rfl, c6⟩)

/-- any number of rounds -/
inductive Rounds : Nums → Nums → Prop
  | refl (s : Nums) : Rounds s s
  | step {s t u : Nums} : Round s t → Rounds t u → Rounds s u

/-- `(v m, v (m+1))`, in linear time -/
def vp : Nat → Nat × Nat
  | 0 => (0, 1)
  | m + 1 => let p := vp m; (p.2, p.2 + p.1 + 2)

theorem vp_eq : ∀ m, vp m = (v m, v (m+1))
  | 0 => rfl
  | m + 1 => by simp only [vp, vp_eq m]; rfl

/-- `v`, in linear time -/
def vf (m : Nat) : Nat := (vp m).1

@[simp] theorem vf_eq (m : Nat) : vf m = v m := by simp [vf, vp_eq]

/-- the next round start -/
def nstep (s : Nums) : Option Nums :=
  let m := s.m; let j := s.j; let r := s.r; let N := s.N
  if vf m + 2 ≤ j then some ⟨m+1, j - vf m - 1, r ++ [N+1], N + 1 + (j - vf m - 2) + r.sum⟩
  else match r with
  | [] => none
  | a :: r' =>
    if j = vf m + 1 then
      let w := vf (m+1); let b := vf (m+3)
      if a + 2 ≤ w then
        if 1 ≤ m then some ⟨m-1, w + 1, (a+1) :: r' ++ [N+1], 3*N + 3*r'.sum + a + w⟩ else none
      else if a + 1 = w then
        let r2 := r' ++ [N+1]; let L := 2*(N + a + r'.sum) + 1 + r2.sum
        some ⟨m, vf m + 2, (a+1) :: r2 ++ [L], L + (vf m + 1) + ((a+1) :: r2).sum⟩
      else if w + 2 ≤ a ∧ a + 3 ≤ b then
        some ⟨m, vf m + 2, (a+1) :: r3 a r' N, 6*N + 6*r'.sum + 4*a + vf m + 4⟩
      else if a + 2 = b then
        let L := 2 * (N2 a r' N + (a - w - 1) + (r' ++ [N+1]).sum) + 1 + (r3 a r' N).sum
        some ⟨m+1, 1, (a+1) :: r3 a r' N ++ [L], L + ((a+1) :: r3 a r' N).sum⟩
      else if b + 1 ≤ a ∧ a + 2 ≤ 2 * b then
        let z := a - b - 1
        let n3 := N2 a r' N + (a - w - 1) + (r' ++ [N+1]).sum
        let r4 := r3 a r' N ++ [n3 + 1]
        some ⟨m+1, 1, (a+1) :: r4, 2 * (n3 + (z+1) + (r3 a r' N).sum) + 1 + r4.sum + (b - z - 3)⟩
      else if a = w then
        match r' ++ [N+1] with
        | x :: rr => some ⟨m, vf m + 2, (w + 1 + x) :: rr, N + w + r'.sum + w + vf m + 4⟩
        | [] => none
      else if a + 1 = b then
        match r3 a r' N with
        | x :: rr => some ⟨m+1, 1, (a + 1 + x) :: rr, N2 a r' N + (a - w - 1) + (r' ++ [N+1]).sum + a + 3⟩
        | [] => none
      else none
    else if j = vf m then
      match m with
      | 0 => none
      | m + 1 => some ⟨m, vf (m+2) + 1 + a, r', N + vf (m+2) + 2⟩
    else
      match m with
      | m + 2 =>
        if vf (m+2) = j + 1 then
          let e := 2 * vf (m+2) + 1 - vf m - 2
          some ⟨m+1, e+1, r ++ [2*N+1+r.sum], 2*N + 1 + r.sum + e + r.sum⟩
        else some ⟨m, vf (m+2) + j + 2, r, 2*N + r.sum + (vf (m+2) - j - 2) + 1⟩
      | _ => none

theorem hr2' (r : List Nat) (hr : ∀ x ∈ r, 1 ≤ x) (N : Nat) {x : Nat} {rr : List Nat} (h : r ++ [N+1] = x :: rr) :
    x - 1 + 1 = x := by
  cases r with
  | nil => simp at h; omega
  | cons y r => simp at h; have := hr y (by simp); omega

theorem hr3' (a : Nat) (r : List Nat) (N : Nat) (hr : ∀ x ∈ r, 1 ≤ x) {x : Nat} {rr : List Nat} (h : r3 a r N = x :: rr) :
    x - 1 + 1 = x := by
  cases r with
  | nil => simp [r3] at h; omega
  | cons y r => simp [r3] at h; have := hr y (by simp); omega

theorem step_round {s t : Nums} (g : Good s) (h : nstep s = some t) : Round s t := by
  obtain ⟨m, j, r, N⟩ := s
  obtain ⟨hj, hr, hN, hf⟩ := g
  simp only at hj hr hN hf
  unfold nstep at h
  simp only [vf_eq] at h
  split at h
  · rename_i h1
    obtain ⟨e, rfl⟩ : ∃ e, j = v m + (e + 2) := ⟨j - v m - 2, by omega⟩
    cases h
    have := Next.up m e r N
    rw [show v m + (e+2) - v m - 1 = e + 1 by omega, show v m + (e+2) - v m - 2 = e by omega]
    exact .inl this
  rename_i h1
  split at h
  · cases h
  rename_i _ a r'
  split at h
  · rename_i h2
    subst h2
    have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
    have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
    split at h
    · rename_i h3
      split at h
      · rename_i h4
        cases h
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine .inl ?_
        have q : v (m+1+1) = v (m+2) := rfl
        have := Next.bump m a (v (m+2) - a - 2) r' N (by omega)
        simpa [List.cons_append] using this
      · cases h
    split at h
    · rename_i h4
      cases h
      exact .inr (.low m a r' N h4)
    split at h
    · rename_i h5
      cases h
      exact .inr (.mid m a r' N h5.1 h5.2)
    split at h
    · rename_i h6
      cases h
      exact .inr (.top m a r' N h6)
    split at h
    · rename_i h7
      cases h
      obtain ⟨z, rfl⟩ : ∃ z, a = v (m+3) + 1 + z := ⟨a - v (m+3) - 1, by omega⟩
      have := HardNext.upper m z r' N (by omega)
      rw [show v (m+3) + 1 + z - v (m+3) - 1 = z by omega]
      exact .inr this
    have hr' : ∀ x ∈ r', 1 ≤ x := fun x hx => hr x (by simp [hx])
    split at h
    · rename_i h8
      subst h8
      split at h
      · rename_i x rr hx
        cases h
        have h1 := hr2' r' hr' N hx
        obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, h1.symm⟩
        exact .inr (.merge m n r' rr N hx)
      · cases h
    split at h
    · rename_i h9
      split at h
      · rename_i x rr hx
        cases h
        obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, (hr3' a r' N hr' hx).symm⟩
        exact .inr (.mergeTop m a n r' rr N h9 hx)
      · cases h
    · cases h
  rename_i h2
  split at h
  · rename_i h3
    subst h3
    split at h
    · cases h
    · rename_i m
      cases h
      exact .inl (.eat m a r' N)
  rename_i h3
  split at h
  · rename_i m
    split at h
    · rename_i h4
      cases h
      have := v_le m; have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
      exact .inl (.below m j (2 * v (m+2) + 1 - v m - 2) (a :: r') N h4 (by omega))
    · rename_i h4
      cases h
      have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
      have q : v m.succ.succ = v (m+2) := rfl
      exact .inl (.down m j (v (m+2) - j - 2) (a :: r') N (by omega))
  · cases h

/-- the first block is so large that the machine halts -/
def fatal (s : Nums) : Bool :=
  match s.m, s.r with
  | m + 1, a :: _ => s.j == vf (m+1) + 1 && decide (2 * vf (m+4) ≤ a)
  | _, _ => false

theorem fatal_spec {s : Nums} (h : fatal s = true) : Fatal s := by
  obtain ⟨m, j, r, N⟩ := s
  unfold fatal at h
  split at h
  · rename_i m' a r' hm hr
    simp only at hm hr
    subst hm hr
    simp only [vf_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨m', a, r', N, rfl, h⟩
  · cases h

/-- `k` steps -/
def iter : Nat → Nums → Option Nums
  | 0, s => some s
  | k + 1, s => (nstep s).bind (iter k)

theorem iter_rounds : ∀ (k : Nat) {s t : Nums}, Good s → iter k s = some t → Rounds s t ∧ Good t
  | 0, s, t, g, h => by cases h; exact ⟨.refl s, g⟩
  | k + 1, s, t, g, h => by
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    have hr := step_round g hu
    obtain ⟨h1, h2⟩ := iter_rounds k (g.of_round hr) h
    exact ⟨.step hr h1, h2⟩

/-! First round starts of the three runs, read off a direct simulation (steps 40,585,669; 9,636,175; 735,198,450).
That the runs reach them: `Reach.lean`. -/

def start0 : Nums := ⟨1, 11, [4, 12, 26, 49, 287, 387], 779⟩
def start1 : Nums := ⟨1, 9, [4, 12, 26, 49, 96], 565⟩
def start2 : Nums := ⟨1, 7, [4, 6, 12, 28, 53, 309, 417, 832], 4977⟩

theorem good0 : Good start0 := ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem good1 : Good start1 := ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem good2 : Good start2 := ⟨by decide, by decide, by decide, .inl (by decide)⟩

end H97509
