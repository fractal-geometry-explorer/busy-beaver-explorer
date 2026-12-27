import Reduction

/-!
# The size law: the end of a block of rounds certifies the whole block

`mv` applies one of the two moves of `next` to a pair of integers WITHOUT looking at which count is larger, and `run`
applies a word of such moves.  A wrong move (one that `next` would not make, or one made where `next` halts) makes a
count negative, and the sizes then keep the damage visible: `follow` says that if a word starts at a pair with
`u ≥ 3` and `u + v ≥ 3^(K+2)`, contains no more than `K` subtractions in a row, and ends with `u ≥ 3^(K+1)` and
`v ≥ 0`, then every move of the word was the right one, so the orbit runs through the whole word and does not halt.

The one way back from a wrong move is the near miss `Tiny` below: exactly on the halting line the wrong moves give a
pair (0, V) or (2, V) with `V` large, which looks like a true pair but needs more than `K` subtractions to grow.
Checked by Lean's kernel.
-/

namespace H151747

open TM

/-- One formal move: `true` is a subtraction (the family stays), `false` a turn (the family changes). -/
def mv : Bool → K × Int × Int → K × Int × Int
  | true, (.p, u, v) => (.p, 3 * u + 2, v - u - 1)
  | true, (.q, u, v) => (.q, 3 * u + 3, v - u - 1)
  | false, (.p, u, v) => (.q, 3 * v + 3, u - v - 2)
  | false, (.q, u, v) => (.p, 3 * v + 5, u - v - 2)

def run : List Bool → K × Int × Int → K × Int × Int
  | [], s => s
  | b :: w, s => run w (mv b s)

theorem run_append (w w' : List Bool) (s) : run (w ++ w') s = run w' (run w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih _

/-- The number of subtractions at the end of a word, when `k` came just before it. -/
def fin : Nat → List Bool → Nat
  | k, [] => k
  | k, true :: w => fin (k + 1) w
  | _, false :: w => fin 0 w

/-- The longest row of subtractions in a word, when `k` came just before it. -/
def mxr : Nat → List Bool → Nat
  | k, [] => k
  | k, true :: w => mxr (k + 1) w
  | k, false :: w => max k (mxr 0 w)

theorem le_mxr (w : List Bool) : ∀ k, k ≤ mxr k w ∧ fin k w ≤ mxr k w := by
  induction w with
  | nil => intro k; simp [mxr, fin]
  | cons b w ih =>
    intro k
    cases b
    · have := ih 0; simp only [mxr, fin]; omega
    · have := ih (k + 1); simp only [mxr, fin]; omega

theorem fin_append (w w' : List Bool) : ∀ k, fin k (w ++ w') = fin (fin k w) w' := by
  induction w with
  | nil => intro k; rfl
  | cons b w ih => intro k; cases b <;> exact ih _

theorem mxr_append (w w' : List Bool) : ∀ k, mxr k (w ++ w') = max (mxr k w) (mxr (fin k w) w') := by
  induction w with
  | nil => intro k; have := (le_mxr w' k).1; simp only [List.nil_append, mxr, fin]; omega
  | cons b w ih =>
    intro k
    cases b
    · simp only [List.cons_append, mxr, fin, ih]; omega
    · simp only [List.cons_append, mxr, fin, ih]

/-- A pair after a wrong move, `k` subtractions after the last turn: `v` negative, `u` negative, or the near miss. -/
def Bad (C : Int) (k : Nat) : K × Int × Int → Prop
  | (.p, u, v) => (1 ≤ u ∧ v ≤ -1 ∧ (v ≤ -2 ∨ C + 4 ≤ u)) ∨ (u ≤ -1 ∧ 1 ≤ v) ∨
      (0 ≤ u ∧ u + 1 ≤ 3 ^ (k + 1) ∧ C ≤ v + 3 ^ (k + 1))
  | (.q, u, v) => (1 ≤ u ∧ v ≤ -1 ∧ (v ≤ -2 ∨ C + 4 ≤ u)) ∨ (u ≤ -2 ∧ 1 ≤ v) ∨
      (0 ≤ u ∧ 2 * u + 3 ≤ 3 ^ (k + 1) ∧ C ≤ v + 3 ^ (k + 1))

theorem pow_mono {k K : Nat} (h : k ≤ K) : (3 : Int) ^ (k + 1) ≤ 3 ^ (K + 1) := by
  have h' : 3 ^ (k + 1) ≤ 3 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast h'

theorem pow_big (K : Nat) : (3 : Int) ≤ 3 ^ (K + 1) := by
  have h := pow_mono (Nat.zero_le K); simpa using h

/-- A wrong pair stays wrong. -/
theorem bad_mv {N k : Nat} (hk : k ≤ N) (s) (h : Bad (3 ^ (N + 2)) k s) :
    Bad (3 ^ (N + 2)) (k + 1) (mv true s) ∧ Bad (3 ^ (N + 2)) 0 (mv false s) := by
  have h1 := pow_mono hk
  have h2 := pow_big k
  have e1 : (3 : Int) ^ (N + 2) = 3 * 3 ^ (N + 1) := by rw [Int.pow_succ]; omega
  have e2 : (3 : Int) ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by rw [Int.pow_succ]; omega
  obtain ⟨j, u, v⟩ := s
  cases j <;> simp only [mv, Bad, e1, e2] at h ⊢ <;> generalize (3 : Int) ^ (k + 1) = x at * <;>
    generalize (3 : Int) ^ (N + 1) = y at * <;> constructor <;> omega

theorem bad_run {N : Nat} (w : List Bool) : ∀ k s, mxr k w ≤ N → Bad (3 ^ (N + 2)) k s →
    ∃ k', k' ≤ N ∧ Bad (3 ^ (N + 2)) k' (run w s) := by
  induction w with
  | nil => intro k s hm h; exact ⟨k, hm, h⟩
  | cons b w ih =>
    intro k s hm h
    have hl := (le_mxr (b :: w) k).1
    have hb := bad_mv (by omega) s h
    cases b
    · simp only [mxr] at hm; exact ih 0 _ (by omega) hb.2
    · simp only [mxr] at hm; exact ih (k + 1) _ hm hb.1

/-- A wrong pair is not a good end. -/
theorem bad_end {N k : Nat} (hk : k ≤ N) (s) (h : Bad (3 ^ (N + 2)) k s) : ¬(3 ^ (N + 1) ≤ s.2.1 ∧ 0 ≤ s.2.2) := by
  have h1 := pow_mono hk
  have h2 := pow_big N
  obtain ⟨j, u, v⟩ := s
  cases j <;> simp only [Bad] at h <;> generalize (3 : Int) ^ (k + 1) = x at * <;>
    generalize (3 : Int) ^ (N + 1) = y at * <;> dsimp only <;> omega

/-- A counts triple as integers. -/
def toZ : K × Nat × Nat → K × Int × Int
  | (j, u, v) => (j, u, v)

/-- From a large true pair, a move is either the move of `next` (and the pair does not get smaller) or a wrong one. -/
theorem good_mv {C : Int} (hC : 9 ≤ C) (b : Bool) (j : K) (u v : Nat) (hu : 3 ≤ u) (hs : C ≤ u + v) :
    (∃ j' u' v', next (j, u, v) = some (j', u', v') ∧ toZ (j', u', v') = mv b (j, u, v) ∧ 3 ≤ u' ∧
      C ≤ (u' : Int) + v') ∨ (∀ k, Bad C k (mv b (j, u, v))) := by
  cases b
  · by_cases h : v + 2 ≤ u
    · left
      cases j <;> refine ⟨_, _, _, by simp only [next]; rw [ite_eq_right (by omega), ite_eq_right (by omega)], ?_⟩ <;>
        simp only [toZ, mv, ite_true, reduceCtorEq, ite_false, Prod.mk.injEq, true_and] <;> omega
    · right; intro k; cases j <;> simp only [mv, Bad] <;> left <;> omega
  · by_cases h : u < v
    · left
      cases j <;> refine ⟨_, _, _, by simp only [next]; rw [ite_eq_right (by omega), ite_eq_left h], ?_⟩ <;>
        simp only [toZ, mv, ite_true, reduceCtorEq, ite_false, Prod.mk.injEq, true_and] <;> omega
    · right; intro k; cases j <;> simp only [mv, Bad] <;> left <;> omega

/-- **The size law.** -/
theorem follow {N : Nat} (w : List Bool) : ∀ (k n : Nat) (j : K) (u v : Nat), orbit n = some (j, u, v) → 3 ≤ u →
    (3 : Int) ^ (N + 2) ≤ u + v → mxr k w ≤ N →
    3 ^ (N + 1) ≤ (run w (j, u, v)).2.1 → 0 ≤ (run w (j, u, v)).2.2 →
    ∃ j' u' v', orbit (n + w.length) = some (j', u', v') ∧ toZ (j', u', v') = run w (j, u, v) ∧ 3 ≤ u' := by
  have h9 : (9 : Int) ≤ 3 ^ (N + 2) := by
    have := pow_big N
    have e : (3 : Int) ^ (N + 2) = 3 * 3 ^ (N + 1) := by rw [Int.pow_succ]; omega
    omega
  induction w with
  | nil => intro k n j u v ho hu _ _ _ _; exact ⟨j, u, v, ho, rfl, hu⟩
  | cons b w ih =>
    intro k n j u v ho hu hs hm h1 h2
    rcases good_mv h9 b j u v hu hs with ⟨j', u', v', hn, hz, hu', hs'⟩ | hb
    · have ho' : orbit (n + 1) = some (j', u', v') := by simp only [orbit, ho, Option.bind, hn]
      simp only [run] at h1 h2 ⊢
      rw [← hz] at h1 h2 ⊢
      have hm' : mxr (if b then k + 1 else 0) w ≤ N := by
        cases b
        · simp only [mxr] at hm; simp only [Bool.false_eq_true, ite_false]; omega
        · simpa only [mxr, ite_true] using hm
      have := ih _ (n + 1) j' u' v' ho' hu' hs' hm' h1 h2
      rwa [show n + 1 + w.length = n + (b :: w).length by simp only [List.length_cons]; omega] at this
    · exfalso
      cases b
      · obtain ⟨k', hk', hb'⟩ := bad_run (N := N) w 0 _ (by simp only [mxr] at hm; omega) (hb 0)
        exact bad_end hk' _ hb' ⟨h1, h2⟩
      · obtain ⟨k', hk', hb'⟩ := bad_run (N := N) w (k + 1) _ (by simpa only [mxr] using hm) (hb (k + 1))
        exact bad_end hk' _ hb' ⟨h1, h2⟩

/-! ## Steps: a tape of `n` ones needs `n` steps -/

/-- After `n` steps from a tape blank beyond `k`, the tape is blank beyond `k + n`. -/
theorem support {c : Config} : ∀ (n k : Nat) (d : Config), (∀ i, k ≤ i → c.l i = false ∧ c.r (i + 1) = false) →
    steps n c = some d → ∀ i, k + n ≤ i → d.r (i + 1) = false := by
  intro n
  induction n generalizing c with
  | zero => intro k d h hd i hi; cases hd; exact (h i (by omega)).2
  | succ n ih =>
    intro k d h hd i hi
    simp only [TM.steps] at hd
    cases hs : TM.step trans c with
    | none => rw [hs] at hd; cases hd
    | some c' =>
      rw [hs] at hd
      refine ih (k + 1) d ?_ hd i (by omega)
      intro i hi
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [TM.step] at hs
      split at hs
      · cases hs
      · cases hs; exact ⟨(h i (by omega)).1, (h (i + 1 + 1) (by omega)).2⟩
      · cases hs; exact ⟨(h (i + 1 + 1) (by omega)).1, (h i (by omega)).2⟩

theorem rep_ones (s : Tape) : ∀ n i, i < 2 * n → rep n tt s i = true := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => exact ih i (by omega)

/-- Reaching the round start with counts `u, v` takes more than `2 u` steps. -/
theorem steps_big {m : Nat} {j : K} {u v : Nat} (hu : 3 ≤ u) (h : steps m init = some (enc j u v)) : 2 * u ≤ m := by
  refine Classical.byContradiction fun hc => ?_
  have hz := support m 0 _ (fun i _ => ⟨rfl, rfl⟩) h
  have hr := rep_ones (cons false (rep v tt blank)) u (2 * u - 1) (by omega)
  cases j
  · have := hz (2 * u - 1 + 3) (by omega)
    exact absurd (hr.symm.trans this) (by decide)
  · have := hz (2 * u - 1 + 6) (by omega)
    exact absurd (hr.symm.trans this) (by decide)

/-- The orbit at round `n` with first count `u`: the machine runs at least `2 u` steps. -/
theorem orbit_steps {n : Nat} {j : K} {u v : Nat} (h : orbit n = some (j, u, v)) :
    ∃ m c, 2 * u ≤ m ∧ steps m init = some c := by
  obtain ⟨hu, m, _, hr⟩ := orbit_reached n _ h
  exact ⟨m, _, steps_big hu hr, hr⟩

theorem orbit_before {n : Nat} : ∀ i, orbit (n + i) ≠ none → orbit n ≠ none := by
  intro i
  induction i with
  | zero => exact id
  | succ i ih => intro h; exact ih fun h' => h (by rw [← Nat.add_assoc]; simp only [orbit, h', Option.bind])

end H151747
