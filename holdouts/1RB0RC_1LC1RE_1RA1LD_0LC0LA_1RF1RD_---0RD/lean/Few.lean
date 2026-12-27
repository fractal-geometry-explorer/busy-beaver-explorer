import Close
import TM.History
import TM.MapOrbit

/-!
# Few starts lead to a halt

One turn is one pass of the closed pass map (`cpass`, `Close.lean`), from one zigzag start `y(a, j, r)` or `Y(a, j, r)` to the next.  The starts here
(`Good`) have `a ≥ 3`, `r ≥ 2`, and `j` even, with `j = 0` unless the start is `y(5, j, r)`.  Every pass from such a start leads to one (`ord_step`), and
the run from blank tape comes to `y(3, 0, 5)`.

Two starts of the same letter are comparable (`Ord`) if one of them has at most the `a`, at most the `j` and at least the `r` of the other, and they
differ.  Take two comparable starts whose runs make the same kinds of turns (`kind`, eight kinds for the 13 cases of `fast` and the 72 near ones).
They stay comparable.  A halt needs `a = 1 mod 3` and `r = a / 3 + 2` (or `+ 3`), which cannot hold in both runs, because `r` would have to
grow with `a` (`ord_step`).

`few`: for every `r ≥ 2`, of all `a ≥ 3`, fewer than `9^(R + 1)` halt from `y(a, 0, r)` within `R + 1` turns.  `halts` and `runs` say what this means
for the machine.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace H97525.Few

open TM TM.History

/-! ## Turns -/

/-- The next zigzag start. -/
def turn (p : Ph) : Option Ph :=
  match cpass p with
  | .go q n => if n = 0 then none else some q
  | _ => none

def Good : Ph → Prop
  | .y a j r => 3 ≤ a ∧ 2 ≤ r ∧ j % 2 = 0 ∧ (j = 0 ∨ a = 5)
  | .Y a j r => 3 ≤ a ∧ 2 ≤ r ∧ j = 0
  | _ => False

/-- The turns from `y(a, j, r)`, by the kind. -/
def RowY (a j r : Nat) (o : Option Ph) : Prop :=
  (r < a / 3 ∧ j = 0 ∧ o = some (.y (a + 1 - 3 * r) 0 (4 * r + 2))) ∨
  (a % 3 = 0 ∧ a / 3 + 3 ≤ r ∧ o = some (.y (4 * (a / 3) + 2 * j + 2) 0 (r - a / 3 - 1))) ∨
  (a % 3 = 0 ∧ r = a / 3 ∧ o = some (.y 7 0 (4 * r + 2 * j - 2))) ∨
  (a % 3 = 0 ∧ r = a / 3 + 1 ∧ o = some (.y 3 0 (4 * r + 2 * j - 1))) ∨
  (a % 3 = 0 ∧ r = a / 3 + 2 ∧ o = some (.y (4 * (a / 3) + 2 * j + 3) 0 2)) ∨
  (a % 3 = 1 ∧ a / 3 + 6 ≤ r ∧ o = some (.y (4 * (a / 3) + 2 * j + 7) 0 (r - a / 3 - 4))) ∨
  (a % 3 = 1 ∧ r = a / 3 ∧ o = some (.y 5 2 (4 * r + 2 * j))) ∨
  (a % 3 = 1 ∧ r = a / 3 + 1 ∧ o = some (.y 3 0 (4 * r + 2 * j + 1))) ∨
  (a % 3 = 1 ∧ r = a / 3 + 2 ∧ o = none) ∨
  (a % 3 = 1 ∧ r = a / 3 + 3 ∧ o = some (.y (4 * (a / 3) + 2 * j + 3) 0 6)) ∨
  (a % 3 = 1 ∧ r = a / 3 + 4 ∧ o = some (.y (4 * (a / 3) + 2 * j + 5) 0 4)) ∨
  (a % 3 = 1 ∧ r = a / 3 + 5 ∧ o = some (.y (4 * (a / 3) + 2 * j + 5) 0 6)) ∨
  (a % 3 = 2 ∧ a / 3 + 3 ≤ r ∧ o = some (.Y (4 * (a / 3) + 2 * j + 2) 0 (r - a / 3 - 1))) ∨
  (a % 3 = 2 ∧ r = a / 3 ∧ o = some (.y 3 0 (4 * r + 2 * j + 2))) ∨
  (a % 3 = 2 ∧ r = a / 3 + 1 ∧ o = some (.y 5 2 (4 * r + 2 * j - 1))) ∨
  (a % 3 = 2 ∧ r = a / 3 + 2 ∧ o = some (.Y (4 * (a / 3) + 2 * j + 3) 0 2))

/-- The turns from `Y(a, 0, r)`. -/
def RowYY (a r : Nat) (o : Option Ph) : Prop :=
  (r < a / 3 ∧ o = some (.Y (a + 1 - 3 * r) 0 (4 * r + 2))) ∨
  (a % 3 = 0 ∧ a / 3 + 3 ≤ r ∧ o = some (.y (4 * (a / 3) + 5) 0 (r - a / 3 - 1))) ∨
  (a % 3 = 0 ∧ r = a / 3 ∧ o = some (.y 11 0 (4 * r - 3))) ∨
  (a % 3 = 0 ∧ r = a / 3 + 1 ∧ o = some (.y 7 0 (4 * r - 2))) ∨
  (a % 3 = 0 ∧ r = a / 3 + 2 ∧ o = some (.y (4 * (a / 3) + 6) 0 2)) ∨
  (a % 3 = 1 ∧ a / 3 + 7 ≤ r ∧ o = some (.y (4 * (a / 3) + 11) 0 (r - a / 3 - 5))) ∨
  (a % 3 = 1 ∧ r = a / 3 ∧ o = some (.y 5 2 (4 * r + 1))) ∨
  (a % 3 = 1 ∧ r = a / 3 + 1 ∧ o = some (.y 7 0 (4 * r))) ∨
  (a % 3 = 1 ∧ r = a / 3 + 2 ∧ o = some (.y 3 0 (4 * r + 1))) ∨
  (a % 3 = 1 ∧ r = a / 3 + 3 ∧ o = none) ∨
  (a % 3 = 1 ∧ r = a / 3 + 4 ∧ o = some (.y (4 * (a / 3) + 7) 0 6)) ∨
  (a % 3 = 1 ∧ r = a / 3 + 5 ∧ o = some (.y (4 * (a / 3) + 9) 0 4)) ∨
  (a % 3 = 1 ∧ r = a / 3 + 6 ∧ o = some (.y (4 * (a / 3) + 9) 0 6)) ∨
  (a % 3 = 2 ∧ a / 3 + 3 ≤ r ∧ o = some (.y 5 (2 * (a / 3) + 2) (r - a / 3 - 1))) ∨
  (a % 3 = 2 ∧ r = a / 3 ∧ o = some (.Y 3 0 (4 * r + 2))) ∨
  (a % 3 = 2 ∧ r = a / 3 + 1 ∧ o = some (.y 5 0 (4 * r + 1))) ∨
  (a % 3 = 2 ∧ r = a / 3 + 2 ∧ o = some (.y 3 0 (4 * r + 2)))

theorem turn_go {p q : Ph} {n : Nat} (h : cpass p = .go q n) (hn : 0 < n) : turn p = some q := by
  unfold turn; rw [h]; exact ite_eq_right (by omega)

/-- Two zigzag starts with the same numbers. -/
local macro "row_eq" : term => `(by simp only [Option.some.injEq, Ph.y.injEq, Ph.Y.injEq, true_and, and_true] <;> omega)

theorem fast_y (a j r : Nat) (q : Ph) (n : Nat) (g : Good (.y a j r)) (h : fast (.y a j r) = some (q, n)) : RowY a j r (some q) := by
  obtain ⟨ha, hr, hj, h0⟩ := g
  simp only [fast] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (exfalso; omega)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       first
       | exact .inl ⟨by omega, by omega, row_eq⟩
       | exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
       | exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))
       | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
)

theorem fast_Y (a r : Nat) (q : Ph) (n : Nat) (ha : 3 ≤ a) (hr : 2 ≤ r) (h : fast (.Y a 0 r) = some (q, n)) : RowYY a r (some q) := by
  simp only [fast, Nat.zero_mod, reduceIte, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (exfalso; omega)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       first
       | exact .inl ⟨by omega, row_eq⟩
       | exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
       | exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))
       | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))))
)

/-- The near cases one by one: `r = a / 3 + d` for `d` from 0 to 6. -/
theorem near_split (P : Prop) (a r : Nat) (h₁ : a / 3 ≤ r) (h₂ : r ≤ a / 3 + 6)
    (h : ∀ m d, a % 3 = m → r = a / 3 + d → m < 3 → d < 7 → P) : P :=
  h (a % 3) (r - a / 3) rfl (by omega) (by omega) (by omega)

theorem near_y (a j r : Nat) (q : Ph) (n : Nat) (g : Good (.y a j r)) (h₁ : a / 3 ≤ r) (h₂ : r ≤ a / 3 + 6)
    (h : nearY a j r = .go q n) : RowY a j r (some q) := by
  obtain ⟨ha, hr, hj, h0⟩ := g
  refine near_split _ a r h₁ h₂ fun m d hm hd lm ld => ?_
  have c : 3 ≤ a ∧ 2 ≤ r := ⟨ha, hr⟩
  unfold nearY at h
  rw [ite_eq_left c, hm] at h
  clear c h₁ h₂
  subst hd
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [hj, reduceIte, Nat.reduceEqDiff, Nat.left_eq_add, Nat.add_eq_left, Nat.reduceMod, reduceCtorEq, Nat.succ_ne_self] at h
  · cases h; simp only [L_y0_even_0]; exact .inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))
  · cases h; simp only [L_y0_even_1]; exact .inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))
  · cases h; simp only [L_y0_even_2]; exact .inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))
  · cases h; simp only [L_y0_even_3]; exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
  · cases h; simp only [L_y0_even_4]; exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
  · cases h; simp only [L_y0_even_5]; exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
  · cases h; simp only [L_y0_even_6]; exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
  · cases h; simp only [L_y1_even_0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))
  · cases h; simp only [L_y1_even_1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))
  · cases h; simp only [L_y1_even_3]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))
  · cases h; simp only [L_y1_even_4]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))
  · cases h; simp only [L_y1_even_5]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))
  · cases h; simp only [L_y1_even_6]; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))
  · cases h; simp only [L_y2_even_0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))))
  · cases h; simp only [L_y2_even_1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))))
  · split at h
    · cases h; simp only [L_y2_even_2]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨by omega, by omega, row_eq⟩)))))))))))))))
    · split at h
      · cases h; simp only [L_y2_even_2_q1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨by omega, by omega, row_eq⟩)))))))))))))))
      · cases h; simp only [L_y2_even_2_q1j0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨by omega, by omega, row_eq⟩)))))))))))))))
  · split at h
    · cases h; simp only [L_y2_even_3]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
    · split at h
      · cases h; simp only [L_y2_even_3_q1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
      · cases h; simp only [L_y2_even_3_q1j0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
  · split at h
    · cases h; simp only [L_y2_even_4]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
    · split at h
      · cases h; simp only [L_y2_even_4_q1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
      · cases h; simp only [L_y2_even_4_q1j0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
  · split at h
    · cases h; simp only [L_y2_even_5]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
    · split at h
      · cases h; simp only [L_y2_even_5_q1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
      · cases h; simp only [L_y2_even_5_q1j0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
  · split at h
    · cases h; simp only [L_y2_even_6]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
    · split at h
      · cases h; simp only [L_y2_even_6_q1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
      · cases h; simp only [L_y2_even_6_q1j0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))

theorem near_Y (a r : Nat) (q : Ph) (n : Nat) (ha : 3 ≤ a) (hr : 2 ≤ r) (h₁ : a / 3 ≤ r) (h₂ : r ≤ a / 3 + 6)
    (h : nearYY a 0 r = .go q n) : RowYY a r (some q) := by
  have hj : 0 % 2 = 0 := rfl
  refine near_split _ a r h₁ h₂ fun m d hm hd lm ld => ?_
  have c : 3 ≤ a ∧ 2 ≤ r := ⟨ha, hr⟩
  unfold nearYY at h
  rw [ite_eq_left c, hm] at h
  clear c h₁ h₂
  subst hd
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [hj, reduceIte, Nat.reduceEqDiff, Nat.left_eq_add, Nat.add_eq_left, Nat.reduceMod, reduceCtorEq, Nat.succ_ne_self] at h
  · cases h; simp only [L_Y0_even_0]; exact .inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))
  · cases h; simp only [L_Y0_even_1]; exact .inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))
  · cases h; simp only [L_Y0_even_2]; exact .inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))
  · cases h; simp only [L_Y0_even_3]; exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
  · cases h; simp only [L_Y0_even_4]; exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
  · cases h; simp only [L_Y0_even_5]; exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
  · cases h; simp only [L_Y0_even_6]; exact .inr (.inl ⟨by omega, by omega, row_eq⟩)
  · cases h; simp only [L_Y1_even_0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))
  · cases h; simp only [L_Y1_even_1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))
  · cases h; simp only [L_Y1_even_2]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))
  · cases h; simp only [L_Y1_even_4]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))
  · cases h; simp only [L_Y1_even_5]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))
  · cases h; simp only [L_Y1_even_6]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))
  · cases h; simp only [L_Y2_even_0]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩))))))))))))))
  · cases h; simp only [L_Y2_even_1]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))))))
  · cases h; simp only [L_Y2_even_2]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨by omega, by omega, row_eq⟩))))))))))))))))
  · cases h; simp only [L_Y2_even_3]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))))
  · cases h; simp only [L_Y2_even_4]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))))
  · cases h; simp only [L_Y2_even_5]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))))
  · cases h; simp only [L_Y2_even_6]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega, row_eq⟩)))))))))))))

theorem Good.ez {p : Ph} (g : Good p) : Ez p := by
  match p, g with
  | .y _ _ _, ⟨a, b, c, _⟩ => exact ⟨a, b, c⟩
  | .Y _ _ _, ⟨a, b, c⟩ => exact ⟨a, b, by rw [c]⟩

theorem Good.zs {p : Ph} (g : Good p) : Zs p := by
  match p, g with
  | .y _ _ _, ⟨a, b, _⟩ => exact ⟨a, b⟩
  | .Y _ _ _, ⟨a, b, _⟩ => exact ⟨a, b⟩

/-- A turn is a pass, or there is none, on a halting row. -/
theorem turn_cases (p : Ph) (g : Good p) : (∃ q n, 0 < n ∧ cpass p = .go q n ∧ turn p = some q) ∨ (cpass p = .halt ∧ Row p ∧ turn p = none) := by
  cases h : cpass p with
  | go q n =>
    have hn := (cpass_even p q n g.ez h).2
    exact .inl ⟨q, n, hn, rfl, turn_go h hn⟩
  | halt => exact .inr ⟨rfl, (cpass_halt_iff p g.ez).1 h, by unfold turn; rw [h]⟩
  | off => exact (cpass_total p g.zs h).elim

theorem row_y (a j r : Nat) (g : Good (.y a j r)) : RowY a j r (turn (.y a j r)) := by
  rcases turn_cases _ g with ⟨q, n, -, h, e⟩ | ⟨-, h, e⟩
  · rw [e]
    unfold cpass at h
    cases hf : fast (.y a j r) with
    | some x => obtain ⟨q', n'⟩ := x; rw [hf] at h; cases h; exact fast_y a j r q n g hf
    | none =>
      rw [hf] at h
      obtain ⟨l, u⟩ := fast_none_y a j r hf g.1 g.2.1
      exact near_y a j r q n g l u h
  · rw [e]
    obtain ⟨h₁, h₂⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h₁, h₂, rfl⟩))))))))

theorem row_Y (a r : Nat) (g : Good (.Y a 0 r)) : RowYY a r (turn (.Y a 0 r)) := by
  rcases turn_cases _ g with ⟨q, n, -, h, e⟩ | ⟨-, h, e⟩
  · rw [e]
    unfold cpass at h
    cases hf : fast (.Y a 0 r) with
    | some x => obtain ⟨q', n'⟩ := x; rw [hf] at h; cases h; exact fast_Y a r q n g.1 g.2.1 hf
    | none =>
      rw [hf] at h
      obtain ⟨l, u⟩ := fast_none_Y a 0 r hf g.1 g.2.1
      exact near_Y a r q n g.1 g.2.1 l u h
  · rw [e]
    obtain ⟨h₁, h₂⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h₁, h₂, rfl⟩)))))))))

/-! ## The order -/

/-- `(a, j, r)` has at most the `a` and `j` and at least the `r` of `(a', j', r')`, and they differ. -/
def Low (a j r a' j' r' : Nat) : Prop := a ≤ a' ∧ j ≤ j' ∧ r' ≤ r ∧ (a < a' ∨ j < j' ∨ r' < r)

/-- Two different starts of the same letter, one of them low against the other. -/
def Ord : Ph → Ph → Prop
  | .y a j r, .y a' j' r' => Good (.y a j r) ∧ Good (.y a' j' r') ∧ (Low a j r a' j' r' ∨ Low a' j' r' a j r)
  | .Y a j r, .Y a' j' r' => Good (.Y a j r) ∧ Good (.Y a' j' r') ∧ (Low a j r a' j' r' ∨ Low a' j' r' a j r)
  | _, _ => False

/-- The kind of a turn.  The label of a halt does not matter. -/
def kind : Ph → Nat
  | .y a _ r =>
    if r < a / 3 then 2
    else if a % 3 = 0 then (if r ≤ a / 3 + 1 then 6 else 3)
    else if a % 3 = 1 then
      (if a / 3 + 6 ≤ r then 0 else if r = a / 3 then 4 else if r = a / 3 + 1 ∨ r = a / 3 + 4 then 6 else 7)
    else (if a / 3 + 3 ≤ r then 1 else if r = a / 3 then 2 else if r = a / 3 + 1 then 4 else 5)
  | .Y a _ r =>
    if r < a / 3 then 2
    else if a % 3 = 0 then (if r ≤ a / 3 + 1 then 6 else 3)
    else if a % 3 = 1 then
      (if a / 3 + 7 ≤ r then 0 else if r = a / 3 ∨ r = a / 3 + 2 then 4 else if r = a / 3 + 1 ∨ r = a / 3 + 4 then 6
       else if r = a / 3 + 5 then 7 else 5)
    else (if a / 3 + 3 ≤ r then 1 else if r = a / 3 then 2 else if r = a / 3 + 1 then 4 else 5)
  | _ => 0

theorem kind_lt (p : Ph) : kind p < 8 := by
  unfold kind
  split
  all_goals (repeat' split)
  all_goals omega

theorem ord_irr {p : Ph} : ¬ Ord p p := by
  match p with
  | .y _ _ _ | .Y _ _ _ => rintro ⟨-, -, ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩⟩ <;> omega
  | .z _ _ _ | .w _ _ _ | .u _ _ _ | .Z _ _ _ | .W _ _ _ | .U _ _ _ => exact id

theorem ord_symm {p q : Ph} (h : Ord p q) : Ord q p := by
  match p, q, h with
  | .y _ _ _, .y _ _ _, ⟨a, b, c⟩ => exact ⟨b, a, c.symm⟩
  | .Y _ _ _, .Y _ _ _, ⟨a, b, c⟩ => exact ⟨b, a, c.symm⟩

/-- What one turn does to two starts. -/
def Step (o o' : Option Ph) : Prop :=
  (o = none → o' = none → False) ∧ ∀ p' q', o = some p' → o' = some q' → Ord p' q'

theorem step_none {q : Ph} : Step none (some q) := ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
theorem none_step {q : Ph} : Step (some q) none := ⟨fun h => (by cases h), fun _ _ _ h => (by cases h)⟩
theorem step_some {p q : Ph} (h : Ord p q) : Step (some p) (some q) :=
  ⟨fun h => (by cases h), fun _ _ e e' => by cases e; cases e'; exact h⟩

/-- The rows of `kind` for `y`. -/
theorem kind_y (a j r : Nat) : (r < a / 3 → kind (.y a j r) = 2) ∧ (a / 3 ≤ r → a % 3 = 0 → r ≤ a / 3 + 1 → kind (.y a j r) = 6) ∧
    (a % 3 = 0 → a / 3 + 2 ≤ r → kind (.y a j r) = 3) ∧ (a % 3 = 1 → a / 3 + 6 ≤ r → kind (.y a j r) = 0) ∧
    (a % 3 = 1 → r = a / 3 → kind (.y a j r) = 4) ∧ (a % 3 = 1 → r = a / 3 + 1 ∨ r = a / 3 + 4 → kind (.y a j r) = 6) ∧
    (a % 3 = 1 → r = a / 3 + 3 ∨ r = a / 3 + 5 → kind (.y a j r) = 7) ∧ (a % 3 = 2 → a / 3 + 3 ≤ r → kind (.y a j r) = 1) ∧
    (a % 3 = 2 → r = a / 3 → kind (.y a j r) = 2) ∧ (a % 3 = 2 → r = a / 3 + 1 → kind (.y a j r) = 4) ∧
    (a % 3 = 2 → r = a / 3 + 2 → kind (.y a j r) = 5) := by
  generalize hk : kind (.y a j r) = k
  simp only [kind] at hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (repeat' split at hk) <;> omega

theorem kind_Y (a j r : Nat) : (r < a / 3 → kind (.Y a j r) = 2) ∧ (a / 3 ≤ r → a % 3 = 0 → r ≤ a / 3 + 1 → kind (.Y a j r) = 6) ∧
    (a % 3 = 0 → a / 3 + 2 ≤ r → kind (.Y a j r) = 3) ∧ (a % 3 = 1 → a / 3 + 7 ≤ r → kind (.Y a j r) = 0) ∧
    (a % 3 = 1 → r = a / 3 ∨ r = a / 3 + 2 → kind (.Y a j r) = 4) ∧
    (a % 3 = 1 → r = a / 3 + 1 ∨ r = a / 3 + 4 → kind (.Y a j r) = 6) ∧ (a % 3 = 1 → r = a / 3 + 5 → kind (.Y a j r) = 7) ∧
    (a % 3 = 1 → r = a / 3 + 6 → kind (.Y a j r) = 5) ∧ (a % 3 = 2 → a / 3 + 3 ≤ r → kind (.Y a j r) = 1) ∧
    (a % 3 = 2 → r = a / 3 → kind (.Y a j r) = 2) ∧ (a % 3 = 2 → r = a / 3 + 1 → kind (.Y a j r) = 4) ∧
    (a % 3 = 2 → r = a / 3 + 2 → kind (.Y a j r) = 5) := by
  generalize hk : kind (.Y a j r) = k
  simp only [kind] at hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (repeat' split at hk) <;> omega

/-- The same rows with their kinds. -/
theorem rows_y (a j r : Nat) (g : Good (.y a j r)) (o : Option Ph) (e : turn (.y a j r) = o) :
    (kind (.y a j r) = 2 ∧ r < a / 3 ∧ j = 0 ∧ o = some (.y (a + 1 - 3 * r) 0 (4 * r + 2))) ∨
    (kind (.y a j r) = 3 ∧ a % 3 = 0 ∧ a / 3 + 3 ≤ r ∧ o = some (.y (4 * (a / 3) + 2 * j + 2) 0 (r - a / 3 - 1))) ∨
    (kind (.y a j r) = 6 ∧ a % 3 = 0 ∧ r = a / 3 ∧ o = some (.y 7 0 (4 * r + 2 * j - 2))) ∨
    (kind (.y a j r) = 6 ∧ a % 3 = 0 ∧ r = a / 3 + 1 ∧ o = some (.y 3 0 (4 * r + 2 * j - 1))) ∨
    (kind (.y a j r) = 3 ∧ a % 3 = 0 ∧ r = a / 3 + 2 ∧ o = some (.y (4 * (a / 3) + 2 * j + 3) 0 2)) ∨
    (kind (.y a j r) = 0 ∧ a % 3 = 1 ∧ a / 3 + 6 ≤ r ∧ o = some (.y (4 * (a / 3) + 2 * j + 7) 0 (r - a / 3 - 4))) ∨
    (kind (.y a j r) = 4 ∧ a % 3 = 1 ∧ r = a / 3 ∧ o = some (.y 5 2 (4 * r + 2 * j))) ∨
    (kind (.y a j r) = 6 ∧ a % 3 = 1 ∧ r = a / 3 + 1 ∧ o = some (.y 3 0 (4 * r + 2 * j + 1))) ∨
    (a % 3 = 1 ∧ r = a / 3 + 2 ∧ o = none) ∨
    (kind (.y a j r) = 7 ∧ a % 3 = 1 ∧ r = a / 3 + 3 ∧ o = some (.y (4 * (a / 3) + 2 * j + 3) 0 6)) ∨
    (kind (.y a j r) = 6 ∧ a % 3 = 1 ∧ r = a / 3 + 4 ∧ o = some (.y (4 * (a / 3) + 2 * j + 5) 0 4)) ∨
    (kind (.y a j r) = 7 ∧ a % 3 = 1 ∧ r = a / 3 + 5 ∧ o = some (.y (4 * (a / 3) + 2 * j + 5) 0 6)) ∨
    (kind (.y a j r) = 1 ∧ a % 3 = 2 ∧ a / 3 + 3 ≤ r ∧ o = some (.Y (4 * (a / 3) + 2 * j + 2) 0 (r - a / 3 - 1))) ∨
    (kind (.y a j r) = 2 ∧ a % 3 = 2 ∧ r = a / 3 ∧ o = some (.y 3 0 (4 * r + 2 * j + 2))) ∨
    (kind (.y a j r) = 4 ∧ a % 3 = 2 ∧ r = a / 3 + 1 ∧ o = some (.y 5 2 (4 * r + 2 * j - 1))) ∨
    (kind (.y a j r) = 5 ∧ a % 3 = 2 ∧ r = a / 3 + 2 ∧ o = some (.Y (4 * (a / 3) + 2 * j + 3) 0 2)) := by
  have h := row_y a j r g
  rw [e] at h
  have k := kind_y a j r
  clear g e
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := k
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl ⟨k0 (by omega), h⟩
  · exact .inr (.inl ⟨k2 (by omega) (by omega), h⟩)
  · exact .inr (.inr (.inl ⟨k1 (by omega) (by omega) (by omega), h⟩))
  · exact .inr (.inr (.inr (.inl ⟨k1 (by omega) (by omega) (by omega), h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨k2 (by omega) (by omega), h⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨k3 (by omega) (by omega), h⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k4 (by omega) (by omega), h⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k5 (by omega) (by omega), h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k6 (by omega) (by omega), h⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k5 (by omega) (by omega), h⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k6 (by omega) (by omega), h⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k7 (by omega) (by omega), h⟩))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k8 (by omega) (by omega), h⟩)))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k9 (by omega) (by omega), h⟩))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨k10 (by omega) (by omega), h⟩)))))))))))))))

/-- The same rows with their kinds. -/
theorem rows_Y (a r : Nat) (g : Good (.Y a 0 r)) (o : Option Ph) (e : turn (.Y a 0 r) = o) :
    (kind (.Y a 0 r) = 2 ∧ r < a / 3 ∧ o = some (.Y (a + 1 - 3 * r) 0 (4 * r + 2))) ∨
    (kind (.Y a 0 r) = 3 ∧ a % 3 = 0 ∧ a / 3 + 3 ≤ r ∧ o = some (.y (4 * (a / 3) + 5) 0 (r - a / 3 - 1))) ∨
    (kind (.Y a 0 r) = 6 ∧ a % 3 = 0 ∧ r = a / 3 ∧ o = some (.y 11 0 (4 * r - 3))) ∨
    (kind (.Y a 0 r) = 6 ∧ a % 3 = 0 ∧ r = a / 3 + 1 ∧ o = some (.y 7 0 (4 * r - 2))) ∨
    (kind (.Y a 0 r) = 3 ∧ a % 3 = 0 ∧ r = a / 3 + 2 ∧ o = some (.y (4 * (a / 3) + 6) 0 2)) ∨
    (kind (.Y a 0 r) = 0 ∧ a % 3 = 1 ∧ a / 3 + 7 ≤ r ∧ o = some (.y (4 * (a / 3) + 11) 0 (r - a / 3 - 5))) ∨
    (kind (.Y a 0 r) = 4 ∧ a % 3 = 1 ∧ r = a / 3 ∧ o = some (.y 5 2 (4 * r + 1))) ∨
    (kind (.Y a 0 r) = 6 ∧ a % 3 = 1 ∧ r = a / 3 + 1 ∧ o = some (.y 7 0 (4 * r))) ∨
    (kind (.Y a 0 r) = 4 ∧ a % 3 = 1 ∧ r = a / 3 + 2 ∧ o = some (.y 3 0 (4 * r + 1))) ∨
    (a % 3 = 1 ∧ r = a / 3 + 3 ∧ o = none) ∨
    (kind (.Y a 0 r) = 6 ∧ a % 3 = 1 ∧ r = a / 3 + 4 ∧ o = some (.y (4 * (a / 3) + 7) 0 6)) ∨
    (kind (.Y a 0 r) = 7 ∧ a % 3 = 1 ∧ r = a / 3 + 5 ∧ o = some (.y (4 * (a / 3) + 9) 0 4)) ∨
    (kind (.Y a 0 r) = 5 ∧ a % 3 = 1 ∧ r = a / 3 + 6 ∧ o = some (.y (4 * (a / 3) + 9) 0 6)) ∨
    (kind (.Y a 0 r) = 1 ∧ a % 3 = 2 ∧ a / 3 + 3 ≤ r ∧ o = some (.y 5 (2 * (a / 3) + 2) (r - a / 3 - 1))) ∨
    (kind (.Y a 0 r) = 2 ∧ a % 3 = 2 ∧ r = a / 3 ∧ o = some (.Y 3 0 (4 * r + 2))) ∨
    (kind (.Y a 0 r) = 4 ∧ a % 3 = 2 ∧ r = a / 3 + 1 ∧ o = some (.y 5 0 (4 * r + 1))) ∨
    (kind (.Y a 0 r) = 5 ∧ a % 3 = 2 ∧ r = a / 3 + 2 ∧ o = some (.y 3 0 (4 * r + 2))) := by
  have h := row_Y a r g
  rw [e] at h
  have k := kind_Y a 0 r
  clear g e
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := k
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl ⟨k0 (by omega), h⟩
  · exact .inr (.inl ⟨k2 (by omega) (by omega), h⟩)
  · exact .inr (.inr (.inl ⟨k1 (by omega) (by omega) (by omega), h⟩))
  · exact .inr (.inr (.inr (.inl ⟨k1 (by omega) (by omega) (by omega), h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨k2 (by omega) (by omega), h⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨k3 (by omega) (by omega), h⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k4 (by omega) (by omega), h⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k5 (by omega) (by omega), h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k4 (by omega) (by omega), h⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k5 (by omega) (by omega), h⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k6 (by omega) (by omega), h⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k7 (by omega) (by omega), h⟩))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k8 (by omega) (by omega), h⟩)))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k9 (by omega) (by omega), h⟩))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k10 (by omega) (by omega), h⟩)))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨k11 (by omega) (by omega), h⟩))))))))))))))))

theorem step_y (a j r a' j' r' : Nat) (g : Good (.y a j r)) (g' : Good (.y a' j' r')) (l : Low a j r a' j' r')
    (hk : kind (.y a j r) = kind (.y a' j' r')) : Step (turn (.y a j r)) (turn (.y a' j' r')) := by
  generalize e : turn (.y a j r) = o
  generalize e' : turn (.y a' j' r') = o'
  have h := rows_y a j r g o e
  have h' := rows_y a' j' r' g' o' e'
  clear e e'
  generalize kind (.y a j r) = k at hk h
  generalize kind (.y a' j' r') = k' at hk h'
  subst hk
  simp only [Good] at g g'
  simp only [Low] at l
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> first
    | (exfalso; clear g g'; omega)
    | (exfalso; omega)
    | (simp only [h, h']; first | exact step_none | exact none_step)
    | (simp only [h, h']
       apply step_some
       simp only [Ord, Good, Low, true_and, and_true, true_or, or_true, Nat.zero_mod, Nat.le_refl, Nat.lt_irrefl, false_or]
       omega)

theorem step_Y (a r a' r' : Nat) (g : Good (.Y a 0 r)) (g' : Good (.Y a' 0 r')) (l : Low a 0 r a' 0 r')
    (hk : kind (.Y a 0 r) = kind (.Y a' 0 r')) : Step (turn (.Y a 0 r)) (turn (.Y a' 0 r')) := by
  generalize e : turn (.Y a 0 r) = o
  generalize e' : turn (.Y a' 0 r') = o'
  have h := rows_Y a r g o e
  have h' := rows_Y a' r' g' o' e'
  clear e e'
  generalize kind (.Y a 0 r) = k at hk h
  generalize kind (.Y a' 0 r') = k' at hk h'
  subst hk
  simp only [Good] at g g'
  simp only [Low] at l
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> first
    | (exfalso; clear g g'; omega)
    | (exfalso; omega)
    | (simp only [h, h']; first | exact step_none | exact none_step)
    | (simp only [h, h']
       apply step_some
       simp only [Ord, Good, Low, true_and, and_true, true_or, or_true, Nat.zero_mod, Nat.le_refl, Nat.lt_irrefl, false_or]
       omega)

/-- **One turn keeps two starts comparable, and not both runs halt.** -/
theorem ord_step {p q : Ph} (o : Ord p q) (hk : kind p = kind q) :
    (turn p = none → turn q = none → False) ∧ ∀ p' q', turn p = some p' → turn q = some q' → Ord p' q' := by
  have swap : Step (turn q) (turn p) → Step (turn p) (turn q) := fun ⟨a, b⟩ => ⟨fun h h' => a h' h, fun p' q' h h' => ord_symm (b q' p' h' h)⟩
  match p, q, o with
  | .y a j r, .y a' j' r', ⟨g, g', l⟩ =>
    rcases l with l | l
    · exact step_y _ _ _ _ _ _ g g' l hk
    · exact swap (step_y _ _ _ _ _ _ g' g l hk.symm)
  | .Y a j r, .Y a' j' r', ⟨g, g', l⟩ =>
    obtain rfl := g.2.2
    obtain rfl := g'.2.2
    rcases l with l | l
    · exact step_Y _ _ _ _ g g' l hk
    · exact swap (step_Y _ _ _ _ g' g l hk.symm)

/-! ## Few starts -/

/-- **Few starts halt.**  For every `r ≥ 2`: of all `x`, fewer than `9^(R + 1)` halt from `y(x + 3, 0, r)` within `R + 1` turns.  The run from
blank tape has `x = 0`, `r = 5` (`first_start`). -/
theorem few (r R : Nat) (hr : 2 ≤ r) : ∃ L : List Nat, L.length < 9 ^ (R + 1) ∧ ∀ x, Ends turn R (.y (x + 3) 0 r) → x ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun p => ∃ x, p = .y (x + 3) 0 r) (by
    rintro p q ⟨x, rfl⟩ ⟨z, rfl⟩
    simp only [Ord, Good, Low, true_and, and_true, true_or, or_true, Nat.zero_mod, Nat.le_refl, Nat.lt_irrefl, false_or]
    rcases Nat.lt_trichotomy x z with h | h | h
    · exact .inr (.inl (by omega))
    · exact .inl (by rw [h])
    · exact .inr (.inr (by omega)))
  refine ⟨L.map fun p => match p with | .y a _ _ => a - 3 | _ => 0, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun x h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨x, rfl⟩, h⟩, rfl⟩

theorem turn_some {p q : Ph} (h : turn p = some q) : ∃ n, 0 < n ∧ cpass p = .go q n := by
  unfold turn at h
  split at h
  · rename_i q' n e
    by_cases hn : n = 0
    · rw [ite_eq_left hn] at h; cases h
    · rw [ite_eq_right hn] at h; cases h; exact ⟨n, by omega, e⟩
  · cases h

theorem link {p q : Ph} (h : turn p = some q) : ∃ n, 0 < n ∧ steps n p.cfg = some q.cfg := by
  obtain ⟨n, hn, e⟩ := turn_some h
  obtain ⟨m, hm, s⟩ := reach_iter n p q (cpass_go p q n e)
  exact ⟨m, by omega, s⟩

/-- A turn from a good start leads to a good start. -/
theorem good_turn {p q : Ph} (g : Good p) (h : turn p = some q) : Good q := by
  match p, g with
  | .y a j r, g =>
    have h' := row_y a j r g
    rw [h] at h'
    simp only [Good] at g
    rcases h' with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> obtain ⟨c, c', e⟩ := h' <;> cases e <;>
      (simp only [Good, true_and, and_true, true_or, or_true, Nat.zero_mod, Nat.le_refl, Nat.lt_irrefl, false_or, Nat.reduceLeDiff, Nat.reduceMod]; try omega)
  | .Y a j r, g =>
    obtain rfl := g.2.2
    have h' := row_Y a r g
    rw [h] at h'
    simp only [Good] at g
    rcases h' with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> first
      | (obtain ⟨c, c', e⟩ := h'; cases e; done)
      | (obtain ⟨c, c', e⟩ := h'; cases e; simp only [Good, true_and, and_true, true_or, or_true, Nat.zero_mod, Nat.le_refl, Nat.lt_irrefl, false_or, Nat.reduceLeDiff, Nat.reduceMod]; try omega
         done)
      | (obtain ⟨c, e⟩ := h'; cases e; simp only [Good, true_and, and_true, true_or, or_true, Nat.zero_mod, Nat.le_refl, Nat.lt_irrefl, false_or]; omega)

/-- A good start that ends halts on the machine. -/
theorem halts : ∀ (R : Nat) (p : Ph), Good p → Ends turn R p → Halts trans p.cfg
  | 0, p, g, h => by
    rcases turn_cases p g with ⟨q, n, -, -, e⟩ | ⟨e, -, -⟩
    · rw [show turn p = none from h] at e; cases e
    · obtain ⟨n, s, hn, hs⟩ := cpass_halt p e
      obtain ⟨m, -, hm⟩ := reach_iter n p s hn
      exact Halts.pre ⟨m, hm⟩ (none_halts s hs)
  | R + 1, p, g, h => by
    rcases h with h | ⟨q, e, h⟩
    · exact halts 0 p g h
    · obtain ⟨n, -, s⟩ := link e
      exact Halts.pre ⟨n, s⟩ (halts R q (good_turn g e) h)

/-- **From every other start the machine runs on.** -/
theorem runs (R : Nat) (p : Ph) (h : ¬ Ends turn R p) : ∃ n c, R ≤ n ∧ steps n p.cfg = some c :=
  runs_all (δ := trans) (enc := Ph.cfg) (fun e => link e) R p h

#print axioms few
#print axioms halts
#print axioms runs

end H97525.Few
