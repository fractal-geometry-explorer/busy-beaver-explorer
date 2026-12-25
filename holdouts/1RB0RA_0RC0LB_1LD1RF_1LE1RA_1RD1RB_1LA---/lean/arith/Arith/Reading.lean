import RoundMap

/-! # Reading the queue

What the counter does with the blocks at the front, whatever is behind them and whatever it pushes.  `Go m x l m' x' l'`:
from level `m`, counter `x`, front blocks `l`, any more blocks and any last block, some rounds lead to level `m'`,
counter `x'` and front blocks `l'`, with more blocks pushed behind.  Four moves are enough:

* `up`: `x ≥ v m + 2` goes to level `m+1` with `x - v m - 1`;
* `climb`: `x ≤ v m` rises to `v m` or `v m + 1`, whichever has its parity;
* `eat`: `x = v m` uses up the front block `a` and goes to level `m+1` with `a + 1`;
* `zero`: `x = v m + 1` adds 1 to the front block and goes to level `m+1` with 1, for every size of the block that is
  neither fatal nor one of the five exact sizes. -/

namespace H97509

theorem Rounds.trans {s t u : Nums} (h : Rounds s t) (k : Rounds t u) : Rounds s u := by
  induction h with
  | refl => exact k
  | step a _ ih => exact .step a (ih k)

theorem Rounds.one {s t : Nums} (h : Round s t) : Rounds s t := .step h (.refl _)
theorem Rounds.next {s t : Nums} (h : Next s t) : Rounds s t := .one (.inl h)

def Go (m x : Nat) (l : List Nat) (m' x' : Nat) (l' : List Nat) : Prop :=
  ∀ z N, ∃ w N', Rounds ⟨m, x, l ++ z, N⟩ ⟨m', x', l' ++ (z ++ w), N'⟩

theorem Go.refl (m x : Nat) (l : List Nat) : Go m x l m x l := fun z N => ⟨[], N, by simpa using .refl _⟩

theorem Go.trans {m x m' x' m'' x'' : Nat} {l l' l'' : List Nat} (h : Go m x l m' x' l') (k : Go m' x' l' m'' x'' l'') :
    Go m x l m'' x'' l'' := fun z N => by
  obtain ⟨w, N', h⟩ := h z N
  obtain ⟨w', N'', k⟩ := k (z ++ w) N'
  exact ⟨w ++ w', N'', h.trans (by simpa using k)⟩

/-- blocks further behind do not matter -/
theorem Go.app {m x m' x' : Nat} {l l' : List Nat} (h : Go m x l m' x' l') (y : List Nat) : Go m x (l ++ y) m' x' (l' ++ y) :=
  fun z N => by
    obtain ⟨w, N', h⟩ := h (y ++ z) N
    exact ⟨w, N', by simpa using h⟩

theorem v_two (m : Nat) : v (m+2) = v (m+1) + v m + 2 := rfl

theorem Go.up {m x : Nat} (l : List Nat) (h : v m + 2 ≤ x) : Go m x l (m+1) (x - v m - 1) l := fun z N => by
  obtain ⟨e, rfl⟩ : ∃ e, x = v m + (e + 2) := ⟨x - v m - 2, by omega⟩
  refine ⟨[N+1], N + 1 + e + (l ++ z).sum, ?_⟩
  have := Rounds.next (.up m e (l ++ z) N)
  rw [show v m + (e+2) - v m - 1 = e + 1 by omega]
  simpa using this

/-- one turn of a climb: down (or below), up, up -/
theorem Go.turn {m x : Nat} (l : List Nat) (h1 : 1 ≤ x) (h2 : x + 1 ≤ v (m+2)) : Go (m+2) x l (m+2) (x+2) l := fun z N => by
  have e2 := v_two m
  by_cases h : v (m+2) = x + 1
  · have k := Rounds.next (.below m x (2 * v (m+2) + 1 - v m - 2) (l ++ z) N h (by omega))
    obtain ⟨w, N', k'⟩ := Go.up (m := m+1) (x := 2 * v (m+2) + 1 - v m - 2 + 1) l (by omega)
      (z ++ [2*N+1+(l ++ z).sum]) (2*N + 1 + (l ++ z).sum + (2 * v (m+2) + 1 - v m - 2) + (l ++ z).sum)
    rw [show 2 * v (m+2) + 1 - v m - 2 + 1 - v (m+1) - 1 = x + 2 by omega] at k'
    exact ⟨[2*N+1+(l ++ z).sum] ++ w, N', k.trans (by simpa using k')⟩
  · have k := Rounds.next (.down m x (v (m+2) - x - 2) (l ++ z) N (by omega))
    obtain ⟨w, N', k'⟩ := ((Go.up (m := m) (x := v (m+2) + x + 2) l (by omega)).trans (Go.up l (by omega))) z
      (2*N + (l ++ z).sum + (v (m+2) - x - 2) + 1)
    rw [show v (m+2) + x + 2 - v m - 1 - v (m+1) - 1 = x + 2 by omega] at k'
    exact ⟨w, N', k.trans k'⟩

theorem Go.turns {m x : Nat} (l : List Nat) (k : Nat) (h1 : 1 ≤ x) (h2 : x + 2*k ≤ v (m+2) + 1) :
    Go (m+2) x l (m+2) (x+2*k) l := by
  induction k with
  | zero => exact .refl _ _ _
  | succ k ih => exact (ih (by omega)).trans (Go.turn l (by omega) (by omega))

theorem Go.climb {m x : Nat} (l : List Nat) (h1 : 1 ≤ x) (h2 : x ≤ v (m+2)) :
    Go (m+2) x l (m+2) (if x % 2 = v (m+2) % 2 then v (m+2) else v (m+2) + 1) l := by
  split
  · have := Go.turns (m := m) l ((v (m+2) - x)/2) h1 (by omega)
    rwa [show x + 2*((v (m+2) - x)/2) = v (m+2) by omega] at this
  · have := Go.turns (m := m) l ((v (m+2) + 1 - x)/2) h1 (by omega)
    rwa [show x + 2*((v (m+2) + 1 - x)/2) = v (m+2) + 1 by omega] at this

theorem Go.eat (m a : Nat) (l : List Nat) : Go (m+1) (v (m+1)) (a :: l) (m+2) (a+1) l := fun z N => by
  have e2 := v_two m
  have k := Rounds.next (.eat m a (l ++ z) N)
  obtain ⟨w, N', k'⟩ := ((Go.up (m := m) (x := v (m+2) + 1 + a) l (by omega)).trans (Go.up l (by omega))) z (N + v (m+2) + 2)
  rw [show v (m+2) + 1 + a - v m - 1 - v (m+1) - 1 = a + 1 by omega] at k'
  exact ⟨w, N', k.trans k'⟩

/-- the sizes that `zero` does not cover at level `m`: five exact ones, and the fatal ones -/
def Bad (m a : Nat) : Prop :=
  a = v (m+1) ∨ a = v (m+1) + 1 ∨ a + 1 = v (m+3) ∨ a = v (m+3) ∨ 2 * v (m+3) ≤ a + 1

theorem Go.zero (m a : Nat) (l : List Nat) (h : ¬ Bad (m+1) a) : Go (m+1) (v (m+1) + 1) (a :: l) (m+2) 1 ((a+1) :: l) :=
  fun z N => by
  have e2 := v_two m
  have e3 : v (m+1+2) = v (m+1+1) + v (m+1) + 2 := rfl
  have e4 : v (m+1+3) = v (m+1+2) + v (m+1+1) + 2 := rfl
  have e5 : v (m+1+1) = v (m+2) := rfl
  simp only [Bad, not_or] at h
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  by_cases d1 : a + 2 ≤ v (m+2)
  · have k := Rounds.next (.bump m a (v (m+2) - a - 2) (l ++ z) N (by omega))
    obtain ⟨w, N', k'⟩ := ((Go.up (m := m) (x := v (m+2) + 1) ((a+1) :: l) (by omega)).trans (Go.up _ (by omega)))
      (z ++ [N+1]) (3*N + 3*(l ++ z).sum + a + v (m+2))
    rw [show v (m+2) + 1 - v m - 1 - v (m+1) - 1 = 1 by omega] at k'
    exact ⟨[N+1] ++ w, N', k.trans (by simpa using k')⟩
  by_cases d2 : a + 1 = v (m+2)
  · have k := Rounds.one (.inr (.low (m+1) a (l ++ z) N d2))
    obtain ⟨w, N', k'⟩ := (Go.up (m := m+1) (x := v (m+1) + 2) ((a+1) :: l) (by omega))
      (z ++ [N+1] ++ [2 * N2 a (l ++ z) N + 1 + ((l ++ z) ++ [N+1]).sum])
      (2 * N2 a (l ++ z) N + 1 + ((l ++ z) ++ [N+1]).sum + (v (m+1) + 1) + ((a+1) :: ((l ++ z) ++ [N+1])).sum)
    rw [show v (m+1) + 2 - v (m+1) - 1 = 1 by omega] at k'
    exact ⟨_, N', k.trans (by simpa only [List.append_assoc, List.cons_append] using k')⟩
  by_cases d3 : a + 3 ≤ v (m+1+3)
  · have k := Rounds.one (.inr (.mid (m+1) a (l ++ z) N (by omega) d3))
    obtain ⟨w, N', k'⟩ := (Go.up (m := m+1) (x := v (m+1) + 2) ((a+1) :: l) (by omega))
      (z ++ [N+1] ++ [N2 a (l ++ z) N + 1]) (6*N + 6*(l ++ z).sum + 4*a + v (m+1) + 4)
    rw [show v (m+1) + 2 - v (m+1) - 1 = 1 by omega] at k'
    exact ⟨_, N', k.trans (by simpa only [List.append_assoc, List.cons_append, r3] using k')⟩
  by_cases d4 : a + 2 = v (m+1+3)
  · have k := Rounds.one (.inr (.top (m+1) a (l ++ z) N d4))
    simp only [r3, List.append_assoc, List.cons_append] at k
    exact ⟨_, _, k⟩
  · obtain ⟨y, rfl⟩ : ∃ y, a = v (m+1+3) + 1 + y := ⟨a - v (m+1+3) - 1, by omega⟩
    have k := Rounds.one (.inr (.upper (m+1) y (l ++ z) N (by omega)))
    simp only [r3, List.append_assoc, List.cons_append] at k
    exact ⟨_, _, k⟩

/-- the fatal block -/
theorem Go.fatal {m x m' a : Nat} {l l' : List Nat} (h : Go m x l (m'+1) (v (m'+1) + 1) (a :: l')) (ha : 2 * v (m'+4) ≤ a)
    (z : List Nat) (N : Nat) : ∃ t, Rounds ⟨m, x, l ++ z, N⟩ t ∧ Fatal t := by
  obtain ⟨w, N', h⟩ := h z N
  exact ⟨_, h, m', a, _, N', rfl, ha⟩

#print axioms Go.climb
#print axioms Go.eat
#print axioms Go.zero

end H97509
