import Hard
import SameTable

/-!
# All rounds together, and what decides a halt

`HardNext`: the hard rounds of `Hard.lean`.  A round start goes on to the next one (`Round`: ordinary or hard), or its
first block is so large that the machine halts (`Fatal`), or that block has one of five exact sizes that are not covered
(`Exact`).  So a run of rounds to a `Fatal` start proves a halt, for each of the three machines, and a halt needs a
`Fatal` or an `Exact` start.
-/

set_option linter.unusedSimpArgs false

namespace H97509
open TM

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

/-- a first block that makes the machine halt -/
def Fatal (s : Nums) : Prop := ∃ m a r N, s = ⟨m+1, v (m+1) + 1, a :: r, N⟩ ∧ 2 * v (m+4) ≤ a

/-- what is not covered: five exact sizes, and a large block at level 0 -/
def Exact (s : Nums) : Prop := ∃ m a r N, s = ⟨m, v m + 1, a :: r, N⟩ ∧
  (a = v (m+1) ∨ a = v (m+1) + 1 ∨ a + 1 = v (m+3) ∨ a = v (m+3) ∨ a + 1 = 2 * v (m+3) ∨ m = 0 ∧ 2 * v 3 ≤ a)

theorem Good.hardRun {s t : Nums} (g : Good s) (h : HardNext s t) : RP s.cfg t.cfg := by
  obtain ⟨hj, hr, hN, hf⟩ := g
  cases h with
  | low m a r N h => exact hard_low m a r N (fun x hx => hr x (by simp [hx])) hN (hr a (by simp)) h
  | mid m a r N h1 h2 => exact hard_mid m a r N (fun x hx => hr x (by simp [hx])) hN h1 h2
  | top m a r N h => exact hard_b2 m a r N (fun x hx => hr x (by simp [hx])) hN h
  | upper m z r N h => exact hard_upper m z r N (fun x hx => hr x (by simp [hx])) hN h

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

/-- one round, ordinary or hard -/
def Round (s t : Nums) : Prop := Next s t ∨ HardNext s t

theorem Good.round {s t : Nums} (g : Good s) (h : Round s t) : Good t ∧ RP s.cfg t.cfg :=
  h.elim (fun h => ⟨g.next h, g.run h⟩) (fun h => ⟨g.hardNext h, g.hardRun h⟩)

/-- **Every round start goes on, halts, or has one of the exact sizes.** -/
theorem Good.cases {s : Nums} (g : Good s) : (∃ t, Round s t) ∨ Fatal s ∨ Exact s := by
  rcases g.next_or_hard with ⟨t, h⟩ | ⟨m, a, r, N, rfl, h⟩
  · exact .inl ⟨t, .inl h⟩
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  by_cases c : (a = v (m+1) ∨ a = v (m+1) + 1 ∨ a + 1 = v (m+3) ∨ a = v (m+3) ∨ a + 1 = 2 * v (m+3) ∨ m = 0 ∧ 2 * v 3 ≤ a)
  · exact .inr (.inr ⟨m, a, r, N, rfl, c⟩)
  by_cases c1 : a + 1 = v (m+1)
  · exact .inl ⟨_, .inr (.low m a r N c1)⟩
  by_cases c2 : a + 3 ≤ v (m+3)
  · exact .inl ⟨_, .inr (.mid m a r N (by omega) c2)⟩
  by_cases c3 : a + 2 = v (m+3)
  · exact .inl ⟨_, .inr (.top m a r N c3)⟩
  by_cases c4 : a + 2 ≤ 2 * v (m+3)
  · obtain ⟨z, rfl⟩ : ∃ z, a = v (m+3) + 1 + z := ⟨a - v (m+3) - 1, by omega⟩
    exact .inl ⟨_, .inr (.upper m z r N (by omega))⟩
  · have c5 : a + 1 ≠ 2 * v (m+3) := fun h => c (.inr (.inr (.inr (.inr (.inl h)))))
    have c6 : 2 * v (m+3) ≤ a := by omega
    cases m with
    | zero => exact absurd (.inr (.inr (.inr (.inr (.inr ⟨rfl, c6⟩))))) c
    | succ m => exact .inr (.inl ⟨m, a, r, N, rfl, c6⟩)

theorem Good.fatal {s : Nums} (g : Good s) (h : Fatal s) : Halts H97509.trans s.cfg := by
  obtain ⟨m, a, r, N, rfl, h⟩ := h
  obtain ⟨z, rfl⟩ : ∃ z, a = 2 * v (m+4) + z := ⟨a - 2 * v (m+4), by omega⟩
  exact hard_halts m z r N (fun x hx => g.r x (by simp [hx])) g.N

/-- any number of rounds -/
inductive Rounds : Nums → Nums → Prop
  | refl (s : Nums) : Rounds s s
  | step {s t u : Nums} : Round s t → Rounds t u → Rounds s u

/-- **A run of rounds that comes to a fatal block proves a halt.** -/
theorem halts_of_rounds {s t : Nums} (g : Good s) (h : Rounds s t) (hf : Fatal t) : Halts H97509.trans s.cfg := by
  induction h with
  | refl => exact g.fatal hf
  | step h _ ih => exact (g.round h).2.halts (ih (g.round h).1 hf)

/-- **A halting run of rounds comes to a fatal block or to one of the exact sizes.** -/
theorem rounds_of_halts {s : Nums} (g : Good s) (h : Halts H97509.trans s.cfg) :
    ∃ t, Rounds s t ∧ Good t ∧ (Fatal t ∨ Exact t) := by
  obtain ⟨n, c, h1, h2⟩ := h
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rcases g.cases with ⟨t, ht⟩ | hh
    · obtain ⟨g', k, hk⟩ := g.round ht
      by_cases hn : k + 1 ≤ n
      · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k+1), by omega⟩
        obtain ⟨u, hu, hu2⟩ := ih d (by omega) g' (steps_split hk h1)
        exact ⟨u, .step ht hu, hu2⟩
      · obtain ⟨d, hd⟩ : ∃ d, k + 1 = n + (d + 1) := ⟨k - n, by omega⟩
        rw [hd, H97509.steps, steps_halt H97509.trans h1 h2 d] at hk
        cases hk
    · exact ⟨s, .refl s, g, hh⟩

/-! ## The three machines -/

theorem mir_halts_back {δ : St → Bool → Option (Bool × Dir × St)} {φ : St → St}
    (h : ∀ q b, H97509.trans (φ q) b = (δ q b).map fun x => (x.1, flip x.2.1, φ x.2.2)) (c : Config)
    (hh : Halts H97509.trans (mir φ c)) : Halts δ c := by
  obtain ⟨n, d, h1, h2⟩ := hh
  rw [mir_steps h, Option.map_eq_some_iff] at h1
  obtain ⟨e, he, rfl⟩ := h1
  rw [mir_step h, Option.map_eq_none_iff] at h2
  exact ⟨n, e, he, h2⟩

theorem halts_before {c d : Config} {n : Nat} (h : steps n c = some d) (hh : Halts H97509.trans d) :
    Halts H97509.trans c := by
  obtain ⟨k, e, h1, h2⟩ := hh
  exact ⟨n + k, e, steps_seq H97509.trans h h1, h2⟩

variable {s : Nums} {n : Nat}

/-- a halt from the state `q` of this table, known to reach the round start `s` -/
theorem fatal_halts {q : St} {t : Nums} (g : Good s) (h : steps n (blankCfg q) = some s.cfg) (hr : Rounds s t)
    (hf : Fatal t) : Halts H97509.trans (blankCfg q) := halts_before h (halts_of_rounds g hr hf)

theorem fatal_halts1 {t : Nums} (g : Good s) (h : steps n (blankCfg .C) = some s.cfg) (hr : Rounds s t)
    (hf : Fatal t) : Halts trans1 (blankCfg .A) :=
  mir_halts_back ren1_ok _ (mir_blank ren1 .A ▸ fatal_halts g h hr hf)

theorem fatal_halts2 {t : Nums} (g : Good s) (h : steps n (blankCfg .D) = some s.cfg) (hr : Rounds s t)
    (hf : Fatal t) : Halts trans2 (blankCfg .A) :=
  mir_halts_back ren2_ok _ (mir_blank ren2 .A ▸ fatal_halts g h hr hf)

theorem halts_fatal {q : St} (g : Good s) (h : steps n (blankCfg q) = some s.cfg)
    (hh : Halts H97509.trans (blankCfg q)) : ∃ t, Rounds s t ∧ Good t ∧ (Fatal t ∨ Exact t) :=
  rounds_of_halts g (halts_after h hh)

#print axioms fatal_halts
#print axioms fatal_halts1
#print axioms fatal_halts2
#print axioms halts_fatal

end H97509
