import Core
import Ground

/-!
# What the head does to a row of defects

The tape of the core is alternating ground `0101…` with defects, short runs of equal cells.  Four kinds are enough as long as
no two of them touch: `11`, `00`, `1111`, and `0000`, which only occurs behind a head going right.  A `Gas` says where the
head is between them.  Below, each rule holds for every row around the defect and for gaps of every length:

| the head comes | to `11` | to `00` | to `1111` | to `0000` |
|---|---|---|---|---|
| from the left, in `c` (on 1) or `b` (on 0) | turns back; `00` one cell further right | turns back; `1111` | turns back; `11` two cells further right | |
| from the left, in `b` (on 1) or `a` (on 0) | passes; `00` | passes; `11` | passes; `0000` | |
| from the right | passes; `11` one cell further left | turns back; `11` one cell further left | | turns back; `00` two cells further left |

`gas_moves`: from every row without touching defects the core makes such a move.  `stop_needs_touch`: so the core can
stop, and a machine with the core can halt, only after the head has come to a defect that touches another one, or to an end of
the row.
-/

namespace Core

open TM Ground

/-- The head goes right (`right = true`) and stands on the first cell of `R`, or it goes left and stands on the first cell of
`L`.  `L` lists the cells to the left, `R` those to the right, both starting with `v`.  `p` is the phase of a head going right. -/
structure Gas where
  right : Bool
  p : Bool
  v : Bool
  m : Nat
  ls : List (Nat × Nat)
  n : Nat
  rs : List (Nat × Nat)

/-- The state of a head going right: phase `true` is the one that passes defects. -/
def stR : Bool → Bool → Role
  | true, true => .b
  | true, false => .a
  | false, true => .c
  | false, false => .b

def stL : Bool → Role
  | true => .a
  | false => .f

def Gas.cfg (x : Gas) : Cfg Role :=
  let X := (Row.mk x.v x.m x.ls).cells
  let Y := (Row.mk x.v x.n x.rs).cells
  if x.right then ⟨X, Y, stR x.p x.v⟩ else ⟨tail X, cons (X 0) Y, stL x.v⟩

/-- Runs of 2 cells, or of 4 cells of colour `c`. -/
def okRuns (c : Bool) : Bool → List (Nat × Nat) → Prop
  | _, [] => True
  | v, (k, g) :: ps => (k = 0 ∨ (k = 2 ∧ v = c)) ∧ okRuns c (after (!v) g) ps

/-- Only the four kinds, `1111` to the right of the head and `0000` to its left. -/
def Gas.Ok (x : Gas) : Prop := okRuns false (after x.v x.m) x.ls ∧ okRuns true (after x.v x.n) x.rs

/-- The head stands at a defect with no ground on one side of it. -/
def Gas.Touch (x : Gas) : Prop :=
  if x.right then ∃ k g rs, x.n = 0 ∧ x.rs = (k, g) :: rs ∧ (g = 0 ∨ x.m = 0)
  else ∃ k g ls, x.m = 0 ∧ x.ls = (k, g) :: ls ∧ g = 0

/-- The head has come to the end of the row. -/
def Gas.AtEnd (x : Gas) : Prop := if x.right then x.n = 0 ∧ x.rs = [] else x.m = 0 ∧ x.ls = []

section rules
variable (p v : Bool) (m n g : Nat) (ls rs : List (Nat × Nat))

/-! ## The ground, one cell at a time -/

theorem go_right : run 1 (Gas.mk true p v m ls (n + 1) rs).cfg = some (Gas.mk true (if v then !p else p) (!v) (m + 1) ls n rs).cfg := by
  cases p <;> cases v <;> rfl

theorem go_left : run 1 (Gas.mk false p v (m + 1) ls n rs).cfg = some (Gas.mk false p (!v) m ls (n + 1) rs).cfg := by
  cases v <;> rfl

/-! ## The defects -/

/-- `11`, turning phase: the head turns back, and the defect is a `00` one cell further right. -/
theorem turn_11 : run 3 (Gas.mk true false true m ls 0 ((0, g + 1) :: rs)).cfg
    = some (Gas.mk false false true m ls 1 ((0, g) :: rs)).cfg := rfl

/-- `11`, passing phase: it becomes `00`. -/
theorem pass_11 : run 2 (Gas.mk true true true m ls 0 ((0, g) :: rs)).cfg
    = some (Gas.mk true false false 0 ((0, m) :: ls) g rs).cfg := rfl

/-- `00`, turning phase: it becomes `1111`, one cell longer on both sides. -/
theorem turn_00 : run 4 (Gas.mk true false false (m + 1) ls 0 ((0, g + 1) :: rs)).cfg
    = some (Gas.mk false false true m ls 0 ((2, g) :: rs)).cfg := rfl

/-- `00`, passing phase: it becomes `11`. -/
theorem pass_00 : run 2 (Gas.mk true true false m ls 0 ((0, g) :: rs)).cfg
    = some (Gas.mk true false true 0 ((0, m) :: ls) g rs).cfg := rfl

/-- `1111`, turning phase: what is left is a `11` two cells further right. -/
theorem turn_1111 : run 3 (Gas.mk true false true m ls 0 ((2, g) :: rs)).cfg
    = some (Gas.mk false false true m ls 2 ((0, g) :: rs)).cfg := rfl

/-- `1111`, passing phase: it becomes `0000`. -/
theorem pass_1111 : run 4 (Gas.mk true true true m ls 0 ((2, g) :: rs)).cfg
    = some (Gas.mk true false false 0 ((2, m) :: ls) g rs).cfg := rfl

/-- `11` met from the right: passed, one cell further left. -/
theorem back_11 : run 3 (Gas.mk false false true 0 ((0, g + 1) :: ls) n rs).cfg
    = some (Gas.mk false false true g ls 0 ((0, n + 1) :: rs)).cfg := rfl

/-- `00` met from the right: the head turns to the right, the defect is a `11` one cell further left. -/
theorem back_00 : run 3 (Gas.mk false false false 0 ((0, g + 1) :: ls) n rs).cfg
    = some (Gas.mk true false false 1 ((0, g) :: ls) n rs).cfg := rfl

/-- `0000` met from the right: the head turns to the right, a `00` is left two cells further left. -/
theorem back_0000 : run 3 (Gas.mk false false false 0 ((2, g) :: ls) n rs).cfg
    = some (Gas.mk true false false 2 ((0, g) :: ls) n rs).cfg := rfl

end rules

/-! ## Every row -/

/-- **From every row without a touching defect at the head the core makes one of these moves.** -/
theorem gas_moves (x : Gas) (h : x.Ok) (ht : ¬ x.Touch) (he : ¬ x.AtEnd) :
    ∃ n y, 0 < n ∧ run n x.cfg = some (Gas.cfg y) ∧ y.Ok := by
  obtain ⟨r, p, v, m, ls, n, rs⟩ := x
  obtain ⟨hl, hr⟩ := h
  cases r
  · cases m with
    | succ m => exact ⟨1, _, Nat.one_pos, go_left p v m n ls rs, hl, by simpa [after] using hr⟩
    | zero =>
      cases ls with
      | nil => exact absurd ⟨rfl, rfl⟩ he
      | cons d ls =>
        obtain ⟨k, g⟩ := d
        have hg : g ≠ 0 := fun e => ht ⟨k, g, ls, rfl, rfl, e⟩
        obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
        obtain ⟨hk, hl⟩ := hl
        cases v
        · rcases hk with rfl | ⟨rfl, _⟩
          · exact ⟨3, _, by decide, back_00 n g ls rs, ⟨Or.inl rfl, by simpa [after] using hl⟩, hr⟩
          · exact ⟨3, _, by decide, back_0000 n (g + 1) ls rs, ⟨Or.inl rfl, by simpa [after] using hl⟩, hr⟩
        · rcases hk with rfl | ⟨_, h⟩
          · exact ⟨3, _, by decide, back_11 n g ls rs, by simpa [after] using hl, Or.inl rfl, by simpa [after] using hr⟩
          · cases h
  · cases n with
    | succ n => exact ⟨1, _, Nat.one_pos, go_right p v m n ls rs, by simpa [after] using hl, hr⟩
    | zero =>
      cases rs with
      | nil => exact absurd ⟨rfl, rfl⟩ he
      | cons d rs =>
        obtain ⟨k, g⟩ := d
        have hg : g ≠ 0 := fun e => ht ⟨k, g, rs, rfl, rfl, Or.inl e⟩
        have hm : m ≠ 0 := fun e => ht ⟨k, g, rs, rfl, rfl, Or.inr e⟩
        obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        obtain ⟨hk, hr⟩ := hr
        cases v
        · rcases hk with rfl | ⟨_, h⟩
          · cases p
            · exact ⟨4, _, by decide, turn_00 m g ls rs, by simpa [after] using hl, Or.inr ⟨rfl, rfl⟩, by simpa [after] using hr⟩
            · exact ⟨2, _, by decide, pass_00 (m + 1) (g + 1) ls rs, ⟨Or.inl rfl, by simpa [after] using hl⟩, by simpa [after] using hr⟩
          · cases h
        · rcases hk with rfl | ⟨rfl, _⟩
          · cases p
            · exact ⟨3, _, by decide, turn_11 (m + 1) g ls rs, hl, Or.inl rfl, by simpa [after] using hr⟩
            · exact ⟨2, _, by decide, pass_11 (m + 1) (g + 1) ls rs, ⟨Or.inl rfl, by simpa [after] using hl⟩, by simpa [after] using hr⟩
          · cases p
            · exact ⟨3, _, by decide, turn_1111 (m + 1) (g + 1) ls rs, hl, Or.inl rfl, by simpa [after] using hr⟩
            · exact ⟨4, _, by decide, pass_1111 (m + 1) (g + 1) ls rs, ⟨Or.inr ⟨rfl, rfl⟩, by simpa [after] using hl⟩, by simpa [after] using hr⟩

/-- **If the core stops, the head has first come to touching defects or to an end of the row.** -/
theorem stop_needs_touch : ∀ (k : Nat) (x : Gas), x.Ok → ∀ z, run k x.cfg = some z → next z = none →
    ∃ j y, j ≤ k ∧ run j x.cfg = some (Gas.cfg y) ∧ y.Ok ∧ (y.Touch ∨ y.AtEnd) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro x h z hz hn
    by_cases ht : x.Touch
    · exact ⟨0, x, Nat.zero_le _, rfl, h, Or.inl ht⟩
    by_cases he : x.AtEnd
    · exact ⟨0, x, Nat.zero_le _, rfl, h, Or.inr he⟩
    obtain ⟨n, y, h0, h1, h2⟩ := gas_moves x h ht he
    by_cases hk : n ≤ k
    · have e : n + (k - n) = k := by omega
      have h3 := run_add n (k - n) h1
      rw [e, hz] at h3
      obtain ⟨j, w, hj, h4, h5⟩ := ih (k - n) (by omega) y h2 z h3.symm hn
      exact ⟨n + j, w, by omega, by rw [run_add n j h1, h4], h5⟩
    · exfalso
      have e : k + (n - k) = n := by omega
      have h3 := run_add k (n - k) hz
      rw [e, h1] at h3
      obtain ⟨i, hi⟩ : ∃ i, n - k = i + 1 := ⟨n - k - 1, by omega⟩
      rw [hi] at h3
      simp [run, hn] at h3

/-- A machine with the core halts only after the core has stopped. -/
theorem core_stops {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {e : Role → Q} {f2 : Q}
    (H : IsCore δ e f2) {x : Cfg Role} {d : Cfg Q} (hr : Rel e f2 x d) (hh : Halts δ d) :
    ∃ k z, run k x = some z ∧ next z = none := by
  apply Classical.byContradiction
  intro hn
  have all : ∀ k, ∃ y, run k x = some y := by
    intro k
    induction k with
    | zero => exact ⟨x, rfl⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      cases hx : next y with
      | none => exact absurd ⟨k, y, hy, hx⟩ hn
      | some z => exact ⟨z, by rw [run_add k 1 hy]; simp only [run, hx]⟩
  refine not_halts_of_forall δ (fun n => ?_) hh
  obtain ⟨y, hy⟩ := all n
  obtain ⟨m, d', hm, h1, _⟩ := follow δ H n hr hy
  have : m = n + (m - n) := by omega
  rw [this] at h1
  exact steps_le δ h1

/-- **A machine with the core that halts from a row** has first come to touching defects or to an end of the row. -/
theorem halt_needs_touch {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {e : Role → Q} {f2 : Q}
    (H : IsCore δ e f2) {x : Gas} (h : x.Ok) {d : Cfg Q} (hr : Rel e f2 x.cfg d) (hh : Halts δ d) :
    ∃ j y n d', run j x.cfg = some (Gas.cfg y) ∧ y.Ok ∧ (y.Touch ∨ y.AtEnd) ∧
      steps δ n d = some d' ∧ Rel e f2 y.cfg d' := by
  obtain ⟨k, z, hz, hn⟩ := core_stops H hr hh
  obtain ⟨j, y, _, h1, h2, h3⟩ := stop_needs_touch k x h z hz hn
  obtain ⟨n, d', _, h4, h5⟩ := follow δ H j hr h1
  exact ⟨j, y, n, d', h1, h2, h3, h4, h5⟩

#print axioms halt_needs_touch

end Core
