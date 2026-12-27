import Criterion
import TM.History

/-!
# Few starts lead to a halt

DeepMind's map `DM.next` on `C m k b`, with a whole sweep `C (m + 3) k (b + 1) ↦ C m (k + 2) b` and the row after it done at once (`turn`), from
any `m` and fixed `k` and `b`.  The run from blank tape starts at `C 0 0 2`.

Take two starts `m < m'` whose runs make the same kinds of turns (`kind`, seven kinds).  Then `k` is always equal in both, `m` is smaller in the first
run and `b` is at least as large (`Ord`).  A halt needs `m = 2`, which cannot hold in both runs (`ord_step`).

`few`: of all `m`, fewer than `8^(R + 1)` halt within `R + 1` turns.  `halts` and `runs` say what this means for the machine.
-/

set_option autoImplicit false

namespace H9516.Few

open TM TM.History DM

/-- What happens after a sweep of `i` rows left `r` of `m` and `b + 1` of `b`. -/
def rest (r k b : Nat) : Option (Nat × Nat × Nat) :=
  if r = 0 then (if b = 0 then some (2 * k + 3, 0, 2) else some (2 * k + 2, 1, b - 1))
  else if r = 1 then
    (if k = 0 then some (0, 0, b + 3) else if b = 0 then some (2 * k + 5, 0, 2) else some (2 * k + 4, 1, b - 1))
  else
    (if k = 0 then (if b = 0 then some (0, 1, 0) else none) else if k = 1 then some (0, 1, b + 1)
     else if b = 0 then some (2 * k + 3, 0, 2) else some (2 * k + 2, 1, b - 1))

/-- `(m, k, b)` stands for `C m k b`. -/
def turn (x : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  if x.2.2 ≤ x.1 / 3 then some (x.1 - 3 * x.2.2 + 1, 0, 2 * (x.2.1 + 2 * x.2.2) + 2)
  else rest (x.1 % 3) (x.2.1 + 2 * (x.1 / 3)) (x.2.2 - x.1 / 3 - 1)

/-! ## The machine follows the turns -/

def enc' (x : Nat × Nat × Nat) : Config := enc (.C x.1 x.2.1 x.2.2)

theorem walk : ∀ (j : Nat) (s t : State), iter j (some s) = some t → ∃ n, j ≤ n ∧ steps n (enc s) = some (enc t)
  | 0, s, t, h => by cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | j + 1, s, t, h => by
    have l := step_enc s
    cases e : next s with
    | none =>
      have h : iter j (next s) = some t := h
      rw [e, iter_none] at h; cases h
    | some s' =>
      have h : iter j (next s) = some t := h
      rw [e] at h l
      obtain ⟨c, ⟨n, hn⟩, rfl⟩ := l
      obtain ⟨n', hj, hn'⟩ := walk j s' t h
      exact ⟨n + 1 + n', by omega, steps_seq trans hn hn'⟩

theorem iter_append (i j : Nat) (s : Option State) : iter (i + j) s = iter j (iter i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

theorem next_rest {r k b : Nat} (h : r < 3) : next (.C r k (b + 1)) = (rest r k b).map fun x => .C x.1 x.2.1 x.2.2 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> rcases k with _ | _ | k <;> rcases b with _ | b <;> rfl

/-- **A turn is one or more rows of the map.** -/
theorem turn_iter (x : Nat × Nat × Nat) : ∃ j, iter (j + 1) (some (.C x.1 x.2.1 x.2.2)) = (turn x).map fun x => .C x.1 x.2.1 x.2.2 := by
  obtain ⟨m, k, b⟩ := x
  by_cases h : b ≤ m / 3
  · refine ⟨b, ?_⟩
    rw [turn, ite_eq_left h, iter_append]
    have := sweep b (m - 3 * b) k 0
    rw [show m - 3 * b + 3 * b = m by omega, Nat.zero_add] at this
    dsimp only
    rw [this]; rfl
  · refine ⟨m / 3, ?_⟩
    rw [turn, ite_eq_right h, iter_append]
    have := sweep (m / 3) (m % 3) k (b - m / 3 - 1 + 1)
    rw [show m % 3 + 3 * (m / 3) = m by omega, show b - m / 3 - 1 + 1 + m / 3 = b by omega] at this
    dsimp only
    rw [this]
    exact next_rest (Nat.mod_lt _ (by decide))

theorem link {x y : Nat × Nat × Nat} (e : turn x = some y) : ∃ n, 0 < n ∧ steps n (enc' x) = some (enc' y) := by
  obtain ⟨j, h⟩ := turn_iter x
  rw [e] at h
  obtain ⟨n, l, h⟩ := walk _ _ _ h
  exact ⟨n, by omega, h⟩

theorem stop : ∀ (j : Nat) (s : State), iter j (some s) = none → Halts trans (enc s)
  | 0, _, h => by cases h
  | j + 1, s, h => by
    have l := step_enc s
    have h : iter j (next s) = none := h
    cases e : next s with
    | none => rwa [e] at l
    | some s' =>
      rw [e] at h l
      obtain ⟨c, p, rfl⟩ := l
      exact Halts.pre p.star (stop j s' h)

/-- A start that ends halts on the machine. -/
theorem halts : ∀ (R : Nat) (x : Nat × Nat × Nat), Ends turn R x → Halts trans (enc' x)
  | 0, x, h => by
    obtain ⟨j, e⟩ := turn_iter x
    rw [show turn x = none from h] at e
    exact stop _ _ e
  | R + 1, x, h => by
    rcases h with h | ⟨y, e, h⟩
    · exact halts 0 x h
    · obtain ⟨n, -, s⟩ := link e
      exact Halts.pre ⟨n, s⟩ (halts R y h)

/-! ## The order -/

/-- The first state below the second. -/
def Ord (x y : Nat × Nat × Nat) : Prop := x.1 < y.1 ∧ x.2.1 = y.2.1 ∧ y.2.2 ≤ x.2.2

/-- The kind of a turn.  A halt has the label 5, like other turns that cannot be confused with it. -/
def kind (x : Nat × Nat × Nat) : Nat :=
  if x.2.2 ≤ x.1 / 3 then 0
  else if (x.1 = 1 ∧ x.2.1 = 0) ∨ (x.1 = 2 ∧ x.2.1 = 1) then 6
  else if x.1 = 2 ∧ x.2.1 = 0 then 5
  else if x.1 / 3 + 2 ≤ x.2.2 then 1 + x.1 % 3
  else if x.1 % 3 = 2 then 5 else 4

theorem kind_lt (x : Nat × Nat × Nat) : kind x < 7 := by
  unfold kind; repeat' split
  all_goals omega

theorem ord_irr {x : Nat × Nat × Nat} : ¬ Ord x x := fun h => Nat.lt_irrefl _ h.1

/-- The rows by kind. -/
theorem rows (m k b : Nat) : (kind (m, k, b) = 0 ∧ b ≤ m / 3 ∧ turn (m, k, b) = some (m - 3 * b + 1, 0, 2 * (k + 2 * b) + 2)) ∨
    (kind (m, k, b) = 1 + m % 3 ∧ m / 3 + 2 ≤ b ∧ (m = 1 → k ≠ 0) ∧ (m = 2 → 2 ≤ k) ∧
      turn (m, k, b) = some (2 * (k + 2 * (m / 3)) + 2 + 2 * (m % 3 % 2), 1, b - m / 3 - 2)) ∨
    (kind (m, k, b) = 4 ∧ b = m / 3 + 1 ∧ m % 3 < 2 ∧ turn (m, k, b) = some (2 * (k + 2 * (m / 3)) + 3 + 2 * (m % 3), 0, 2)) ∨
    (kind (m, k, b) = 5 ∧ b = m / 3 + 1 ∧ m % 3 = 2 ∧ 3 ≤ m + k ∧ turn (m, k, b) = some (2 * (k + 2 * (m / 3)) + 3, 0, 2)) ∨
    (kind (m, k, b) = 5 ∧ m = 2 ∧ k = 0 ∧ b = 1 ∧ turn (m, k, b) = some (0, 1, 0)) ∨
    (kind (m, k, b) = 5 ∧ m = 2 ∧ k = 0 ∧ 2 ≤ b ∧ turn (m, k, b) = none) ∨
    (kind (m, k, b) = 6 ∧ m = 1 ∧ k = 0 ∧ turn (m, k, b) = some (0, 0, b + 2)) ∨
    (kind (m, k, b) = 6 ∧ m = 2 ∧ k = 1 ∧ turn (m, k, b) = some (0, 1, b)) := by
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 3 ∧ m = 3 * i + r := ⟨m / 3, m % 3, Nat.mod_lt _ (by decide), by omega⟩
  have h₁ : (3 * i + r) / 3 = i := by omega
  have h₂ : (3 * i + r) % 3 = r := by omega
  simp only [kind, turn, rest, h₁, h₂]
  by_cases h : b ≤ i
  · exact .inl ⟨ite_eq_left h, h, ite_eq_left h⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = i + 1 + c := ⟨b - i - 1, by omega⟩
  simp only [h, ite_false, show i + 1 + c - i - 1 = c by omega]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> rcases c with _ | c <;> rcases i with _ | i <;> rcases k with _ | _ | k
  all_goals simp [Prod.ext_iff]
  all_goals repeat' split
  all_goals first | omega | exact ⟨by omega, by congr 3; omega⟩

/-- **One turn keeps the order, and not both runs halt.** -/
theorem ord_step {x y : Nat × Nat × Nat} (o : Ord x y) (hk : kind x = kind y) :
    (turn x = none → turn y = none → False) ∧ ∀ x' y', turn x = some x' → turn y = some y' → Ord x' y' := by
  obtain ⟨m, k, b⟩ := x
  obtain ⟨m', k', b'⟩ := y
  obtain ⟨o₁, o₂, o₃⟩ := o
  dsimp only at o₁ o₂ o₃
  subst o₂
  constructor
  · intro h h'
    rcases rows m k b with r | r | r | r | r | r | r | r <;> rcases rows m' k b' with r' | r' | r' | r' | r' | r' | r' | r' <;>
      first | omega | (simp only [h, h', reduceCtorEq, and_false] at r r')
  · intro x' y' h h'
    rcases rows m k b with r | r | r | r | r | r | r | r <;> rcases rows m' k b' with r' | r' | r' | r' | r' | r' | r' | r' <;>
      first
      | omega
      | (simp only [h, h', reduceCtorEq, and_false] at r r'; done)
      | (simp only [h, h', Option.some.injEq, Prod.ext_iff] at r r'
         show _ ∧ _ ∧ _
         omega)

/-! ## Few starts -/

/-- **Few starts halt.**  For all `k` and `b`: of all `m`, fewer than `8^(R + 1)` halt from `C m k b` within `R + 1` turns. -/
theorem few (k b R : Nat) : ∃ L : List Nat, L.length < 8 ^ (R + 1) ∧ ∀ m, Ends turn R (m, k, b) → m ∈ L := by
  obtain ⟨l, hl, L, a, c⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun x => ∃ m, x = (m, k, b)) (by
    rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩
    simp only [Ord]
    rcases Nat.lt_trichotomy m n with h | h | h
    · exact .inr (.inl ⟨h, trivial, Nat.le_refl _⟩)
    · exact .inl (by rw [h])
    · exact .inr (.inr ⟨h, trivial, Nat.le_refl _⟩))
  refine ⟨L.map (·.1), by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun m h => ?_⟩
  exact List.mem_map.2 ⟨_, c _ ⟨⟨m, rfl⟩, h⟩, rfl⟩

/-- **From every other start the machine runs on.** -/
theorem runs (R : Nat) (x : Nat × Nat × Nat) (h : ¬ Ends turn R x) : ∃ n c, R ≤ n ∧ steps n (enc' x) = some c :=
  runs_all (δ := trans) (enc := enc') (fun e => link e) R x h

#print axioms few
#print axioms halts
#print axioms runs

end H9516.Few
