import Balance

/-!
# The changes of a distance cancel on average, not for every list

A row of h goes through usual blocks, with `gs` the numbers of s after each h.  One block changes every distance by +1,
0 or −1 (`Node.pass`, proved for the machine in `Drift.lean`).

* `pairs_shrink`: the changes need not cancel.  Blocks 2, 3 only, `m` of them, bring the first two h closer by `m`.
* `next_inj`: for a fixed row, different states of a block before an h stay different after it.  So the three states of
  a block are, at each h of the row, the three states in some order.
* `walk`: over all `3 ^ m` lists of `m` blocks, a distance ends exactly as often at each value as a walk of `m` steps
  +1, 0, −1 does.  This holds for every distance of the row, as long as no two h can meet (all distances `m + 1` or more).
* `cancel`: so the changes cancel exactly on average over all lists.
-/

namespace H45336

/-- The distances after the blocks `N`. -/
def through : List Node → List Nat → List Nat
  | [], gs => gs
  | q :: N, gs => through N (q.pass gs).1

theorem ticks_five (n : Nat) : Node.ticks n .five = .five := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- **The changes need not cancel**: `m` pairs 2, 3 bring two h closer by `m`. -/
theorem pairs_shrink (m g : Nat) (gs : List Nat) :
    ∃ hs, through (List.replicate m .pair) (g :: gs) = (g - m) :: hs := by
  induction m generalizing g gs with
  | zero => exact ⟨gs, rfl⟩
  | succ m ih =>
    obtain ⟨hs, h⟩ := ih (g - 1) ((Node.pair.next g).pass gs).1
    refine ⟨hs, ?_⟩
    rw [show g - (m + 1) = g - 1 - m by omega, ← h]; rfl

theorem ticks_six (n : Nat) : Node.ticks n .six = if n % 2 = 0 then .six else .pair := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      have := ih n (by omega)
      rw [show Node.ticks (n + 2) .six = Node.ticks n .six from rfl, this, Nat.add_mod_right]

/-- **Different states stay different.** -/
theorem next_inj {g : Nat} (hg : 1 ≤ g) {q p : Node} (h : q.next g = p.next g) : q = p := by
  have a := ticks_six g; have b := ticks_six (g - 1)
  rcases Nat.mod_two_eq_zero_or_one g with e | e
  · have e' : (g - 1) % 2 = 1 := by omega
    rw [e] at a; rw [e'] at b
    cases q <;> cases p <;> simp_all [Node.next]
  · have e' : (g - 1) % 2 = 0 := by omega
    rw [e] at a; rw [e'] at b
    cases q <;> cases p <;> simp_all [Node.next]

/-- The sum over the three states. -/
def sum3 (F : Node → Nat) : Nat := F .five + F .six + F .pair

/-- A sum over the three states does not notice the order an h brings them into. -/
theorem sum3_next {g : Nat} (hg : 1 ≤ g) (F : Node → Nat) : sum3 (fun q => F (q.next g)) = sum3 F := by
  have a := ticks_six g; have b := ticks_six (g - 1)
  rcases Nat.mod_two_eq_zero_or_one g with e | e
  · have e' : (g - 1) % 2 = 1 := by omega
    rw [e] at a; rw [e'] at b
    simp only [sum3, Node.next, a, b]; simp; omega
  · have e' : (g - 1) % 2 = 0 := by omega
    rw [e] at a; rw [e'] at b
    simp only [sum3, Node.next, a, b]; simp; omega

/-- One step of the walk: `f` summed over the values `x + 1`, `x` and `x - 1`. -/
def spread (f : Nat → Nat) (x : Nat) : Nat := f (x + 1) + f x + f (x - 1)

/-- `m` steps of the walk. -/
def spreads : Nat → (Nat → Nat) → Nat → Nat
  | 0, f => f
  | m + 1, f => spread (spreads m f)

/-- One block, all three states: every distance `j` of the row makes one step of the walk. -/
theorem one_block (f : Nat → Nat) (gs : List Nat) (hg : ∀ g ∈ gs, 1 ≤ g) (j : Nat) (hj : j < gs.length) :
    sum3 (fun q => f ((q.pass gs).1.getD j 0)) = spread f (gs.getD j 0) := by
  induction gs generalizing j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have h := sum3_next (hg g (by simp)) fun q => f ((q.pass gs).1.getD j 0)
      have k := ih (fun x hx => hg x (by simp [hx])) j (by simpa using hj)
      exact h.trans k

/-- The sum over all lists of `m` blocks. -/
def sumAll : Nat → (List Node → Nat) → Nat
  | 0, F => F []
  | m + 1, F => sum3 fun q => sumAll m fun N => F (q :: N)

theorem pass_length (q : Node) (gs : List Nat) : (q.pass gs).1.length = gs.length := by
  induction gs generalizing q with
  | nil => rfl
  | cons g gs ih => simp only [Node.pass, List.length_cons, ih]

theorem pass_ge (q : Node) (gs : List Nat) (k : Nat) (h : ∀ g ∈ gs, k + 1 ≤ g) : ∀ g ∈ (q.pass gs).1, k ≤ g := by
  induction gs generalizing q with
  | nil => simp [Node.pass]
  | cons g gs ih =>
    intro x hx
    simp only [Node.pass, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := h g (by simp)
      cases q <;> simp only [Node.gap] <;> omega
    · exact ih _ (fun y hy => h y (by simp [hy])) x hx

/-- **Over all lists of `m` blocks every distance is exactly a walk of `m` steps +1, 0, −1.**  Take for `f` the
function that is 1 at one value and 0 elsewhere to count the lists that bring the distance to that value. -/
theorem walk (m : Nat) (f : Nat → Nat) (gs : List Nat) (hg : ∀ g ∈ gs, m + 1 ≤ g) (j : Nat) (hj : j < gs.length) :
    sumAll m (fun N => f ((through N gs).getD j 0)) = spreads m f (gs.getD j 0) := by
  induction m generalizing gs with
  | zero => rfl
  | succ m ih =>
    have h : ∀ q : Node, sumAll m (fun N => f ((through (q :: N) gs).getD j 0))
        = spreads m f ((q.pass gs).1.getD j 0) := fun q =>
      ih _ (pass_ge q gs (m + 1) hg) (by rw [pass_length]; exact hj)
    simp only [sumAll, h]
    exact one_block (spreads m f) gs (fun g h => by have := hg g h; omega) j hj

theorem spreads_id (m x : Nat) (h : m ≤ x) : spreads m (fun y => y) x = 3 ^ m * x := by
  induction m generalizing x with
  | zero => simp [spreads]
  | succ m ih =>
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp only [spreads, spread, Nat.add_sub_cancel]
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega), Nat.pow_succ, ← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc]
    congr 1; omega

/-- **The changes cancel on average**: the mean of every distance over all `3 ^ m` lists is what it was before. -/
theorem cancel (m : Nat) (gs : List Nat) (hg : ∀ g ∈ gs, m + 1 ≤ g) (j : Nat) (hj : j < gs.length) :
    sumAll m (fun N => (through N gs).getD j 0) = 3 ^ m * gs.getD j 0 := by
  rw [walk m (fun y => y) gs hg j hj]
  refine spreads_id m _ ?_
  have := hg (gs.getD j 0) (by simp [List.getD, List.getElem?_eq_getElem hj])
  omega

end H45336
