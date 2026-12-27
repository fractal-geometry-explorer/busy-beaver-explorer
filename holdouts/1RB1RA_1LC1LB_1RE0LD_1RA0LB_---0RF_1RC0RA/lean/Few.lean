import Map
import TM.History

/-!
# Few starts with one block lead to a halt

The map `G` of `Map.lean`, one application at a time, from the tape with one block of `x` ones, `s [] x []`.

Take two starts `x < x'` whose runs make the same kinds of turns (`kind`, seven kinds).  The lists of blocks then always have the same
shape, and every block of the first run is shorter than the same block of the second (`Ord`), with one exception: with the head in E, the
block next to it on the left is new and is the same in both runs, a lone `1` or a `2`.  The halt needs an empty block under the head,
which cannot be empty in both runs (`ord_step`).

`few`: of all `x`, fewer than `8^(R + 1)` halt within `R + 1` turns.  `runs`: from all others the machine makes at least `R` steps.
-/

set_option autoImplicit false

namespace H139325.Few

open TM TM.History

/-! ## Two lists in order -/

/-- The same length, and every entry of the first list is smaller. -/
inductive Lt : List Nat → List Nat → Prop
  | nil : Lt [] []
  | cons {a b s t} : a < b → Lt s t → Lt (a :: s) (b :: t)

theorem lt_tail {s t : List Nat} (h : Lt s t) : Lt s.tail t.tail := by
  cases h with
  | nil => exact .nil
  | cons _ h => exact h

theorem lt_head {s t : List Nat} (h : Lt s t) : s.headD 0 ≤ t.headD 0 := by
  cases h with
  | nil => exact Nat.le_refl _
  | cons h _ => exact Nat.le_of_lt h

theorem lt_inc {i j : Nat} (h : i < j) {s t : List Nat} (l : Lt s t) : Lt (inc i s) (inc j t) := by
  cases l with
  | nil => exact .cons h .nil
  | cons h' l => exact .cons (by omega) l

/-- Left of the head in E: a lone `1`, or a `2` before blocks in order. -/
inductive New : List Nat → List Nat → Prop
  | one : New [1] [1]
  | two {s t} : Lt s t → New (2 :: s) (2 :: t)

/-- What a turn in E adds is longer in the second run. -/
theorem new_inc {i j : Nat} (h : i < j) {s t : List Nat} (l : New s t) : Lt (inc i s) (inc j t) := by
  cases l with
  | one => exact .cons (by omega) .nil
  | two l => exact .cons (by omega) l

/-! ## Two states in order -/

/-- The same shape, with the first state below the second. -/
inductive Ord : Node → Node → Prop
  | e {fs fs' b b' r r'} : New fs fs' → b < b' → Lt r r' → Ord (.e fs b r) (.e fs' b' r')
  | s {fs fs' b b' r r'} : Lt fs fs' → b < b' → Lt r r' → Ord (.s fs b r) (.s fs' b' r')

/-- The kind of a turn: which row of the map it uses. -/
def kind : Node → Nat
  | .e _ b _ => if b = 0 then 0 else 1 + b % 2
  | .s [] _ _ => 3
  | .s (f :: _) _ _ => if f < 2 then 4 + f else 6

theorem kind_lt (x : Node) : kind x < 7 := by
  match x with
  | .e _ b _ => simp only [kind]; split <;> omega
  | .s [] _ _ => simp [kind]
  | .s (f :: _) _ _ => simp only [kind]; split <;> omega

theorem G_odd (fs r : List Nat) (j : Nat) : G (.e fs (2 * j + 1) r) = some (.e (2 :: inc j fs) (r.headD 0 + j) r.tail) := by
  simp only [G]; rw [ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by omega)]
theorem G_even (fs r : List Nat) (j : Nat) : G (.e fs (2 * j + 2) r) = some (.s (inc j fs) (r.headD 0 + j + 3) r.tail) := by
  simp only [G]; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

/-- One turn keeps the order, and not both runs halt. -/
theorem ord_step {x y : Node} (o : Ord x y) (k : kind x = kind y) :
    (G x = none → G y = none → False) ∧ ∀ x' y', G x = some x' → G y = some y' → Ord x' y' := by
  have keep : ∀ {x' y'}, G x = some x' → G y = some y' → Ord x' y' →
      (G x = none → G y = none → False) ∧ ∀ x' y', G x = some x' → G y = some y' → Ord x' y' := by
    intro x' y' hx hy o
    refine ⟨fun h => ?_, fun a b h h' => ?_⟩
    · rw [hx] at h; cases h
    · rw [hx] at h; rw [hy] at h'; cases h; cases h'; exact o
  cases o with
  | @e fs fs' b b' r r' n h l =>
    have hr := lt_head l
    simp only [kind] at k
    rw [ite_eq_right (show ¬ b' = 0 by omega)] at k
    have p : b ≠ 0 := by intro e; rw [ite_eq_left e] at k; omega
    rw [ite_eq_right p] at k
    rcases Nat.mod_two_eq_zero_or_one b with e | e
    · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 2 := ⟨b / 2 - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j, b' = 2 * j + 2 := ⟨b' / 2 - 1, by omega⟩
      exact keep (G_even _ _ _) (G_even _ _ _) (.s (new_inc (by omega) n) (by omega) (lt_tail l))
    · obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 1 := ⟨b / 2, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j, b' = 2 * j + 1 := ⟨b' / 2, by omega⟩
      exact keep (G_odd _ _ _) (G_odd _ _ _) (.e (.two (new_inc (by omega) n)) (by omega) (lt_tail l))
  | @s fs fs' b b' r r' n h l =>
    cases n with
    | nil => exact keep rfl rfl (.e .one (by omega) l)
    | @cons f f' t t' hf n =>
      simp only [kind] at k
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by repeat' split at k
                                                     all_goals omega⟩
      obtain ⟨g', rfl⟩ : ∃ g, f' = g + 2 := ⟨f' - 2, by omega⟩
      exact keep rfl rfl (.s n (by omega) (.cons (by omega) l))

theorem ord_irr {x : Node} : ¬ Ord x x := by
  intro h
  cases h with
  | e _ h _ => omega
  | s _ h _ => omega

/-! ## Few starts -/

/-- **Few starts halt.**  Of all `x`, fewer than `8^(R + 1)` halt from one block of `x` ones, `s [] x []`, within `R + 1` turns. -/
theorem few (R : Nat) : ∃ L : List Nat, L.length < 8 ^ (R + 1) ∧ ∀ x, Ends G R (.s [] x []) → x ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := G) Ord ord_irr kind_lt ord_step R (fun x => ∃ a, x = .s [] a []) (by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inr (.inl (.s .nil h .nil))
    · exact .inl (by rw [h])
    · exact .inr (.inr (.s .nil h .nil)))
  refine ⟨L.map fun | .s _ a _ => a | _ => 0, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun a h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨a, rfl⟩, h⟩, rfl⟩

/-- **All others run on.** -/
theorem runs (R x : Nat) (h : ¬ Ends G R (.s [] x [])) : ∃ n c, R ≤ n ∧ steps n (Node.s [] x []).cfg = some c :=
  runs_all (δ := trans) (enc := Node.cfg) (fun {x y} h => by
    have s := G_sem x; rw [h] at s; obtain ⟨n, e⟩ := s; exact ⟨n + 1, by omega, e⟩) R _ h

#print axioms few
#print axioms runs

end H139325.Few
