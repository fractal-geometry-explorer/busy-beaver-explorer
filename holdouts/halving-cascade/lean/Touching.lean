import Defects
import Particle

/-!
# Two touching defects

`Defects.lean` stops where two defects touch.  Here the rules go on.  While only two defects are together, a row holds no more
than these runs (`Two`):

* right of the head: `11`, `111`, `1111`, `11111`, `1111111`, each with ground after it, and `00`;
* left of the head: `11`, `111`, and `00`, `000`, `0000`, `00000`, `0000000`.

`two_moves`: the core goes from such a row to such a row, except in three cases: a third defect is at the same place (`Crowd`), the
head is at an end of the row (`Edge`), or a head in the turning phase stands before two `00` one cell apart, `b> 0 0 1 0 0`
(`Twin`).  So these are the only ways to a halt (`halt_needs_twin`).  After `Twin` the machine halts if and only if the next three
heads also come in the turning phase: `twin1` to `twin4` with `Core.IsCore.halt`; a head in the passing phase parts the two
(`twin2_pass`, `twin3_pass`) or makes a harmless `11111` of them (`twin4_pass`).
-/

namespace Core

open TM Ground

/-- Runs right of the head, `v` is the first run's colour, `(k, g)` a run of `k + 2` cells and the ground after it. -/
def twoR : Bool → List (Nat × Nat) → Prop
  | _, [] => True
  | v, (k, g) :: ps => (if v then (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5) ∧ (g = 0 → ps = []) else k = 0)
      ∧ twoR (after (!v) g) ps

def twoL : Bool → List (Nat × Nat) → Prop
  | _, [] => True
  | v, (k, g) :: ps => (if v then k = 0 ∨ k = 1 else (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5)) ∧ twoL (after (!v) g) ps

def Gas.Two (x : Gas) : Prop := twoL (after x.v x.m) x.ls ∧ twoR (after x.v x.n) x.rs

/-- `b> 0 0 1 0 0`: a head in the turning phase at two `00` one cell apart. -/
def Gas.Twin (x : Gas) : Prop :=
  x.right = true ∧ x.p = false ∧ x.v = false ∧ x.n = 0 ∧ ∃ g rs, x.rs = (0, 1) :: (0, g) :: rs

/-- A third defect at the same place. -/
def Gas.Crowd (x : Gas) : Prop :=
  if x.right then x.p = false ∧ x.v = false ∧ x.n = 0 ∧
    ((x.m = 0 ∧ x.ls ≠ [] ∧ x.rs ≠ []) ∨ ∃ k g rs, x.rs = (0, 0) :: (k, g) :: rs ∧ k ≠ 0 ∧ k ≠ 2)
  else x.m = 0 ∧ ((∃ k k' g ls, x.ls = (k, 0) :: (k', g) :: ls ∧ x.v = true ∧ (k = 1 ∨ (k' ≠ 0 ∧ k' ≠ 2) ∨ (k' = 0 ∧ g = 0 ∧ ls ≠ [])))
    ∨ ∃ g ls, x.ls = (0, 0) :: (1, g) :: ls ∧ x.v = false)

/-- The head is at an end of the row, or at the last defect with no ground behind it. -/
def Gas.Edge (x : Gas) : Prop :=
  if x.right then x.n = 0 ∧ (x.rs = [] ∨ (∃ k, x.rs = [(k, 0)]) ∨ (x.m = 0 ∧ x.ls = []))
  else x.m = 0 ∧ (x.ls = [] ∨ (∃ k, x.ls = [(k, 0)]) ∨ ∃ k, x.ls = [(k, 0), (0, 0)])

section rules
variable (v : Bool) (m n g k : Nat) (ls rs : List (Nat × Nat))

/-- Heads in the passing phase pass a run of 1s of any length; it becomes a run of 0s. -/
theorem pass_ones : ∀ (j : Nat) (X Y : Tape), run j ⟨X, same true j Y, .b⟩ = some ⟨same false j X, Y, .b⟩ := by
  intro j
  induction j with
  | zero => intro X Y; rfl
  | succ j ih =>
    intro X Y
    have h1 : run 1 ⟨X, same true (j + 1) Y, .b⟩ = some ⟨cons false X, same true j Y, .b⟩ := rfl
    have e : ∀ (i : Nat) (Z : Tape), same false i (cons false Z) = cons false (same false i Z) := by
      intro i
      induction i with
      | zero => intro Z; rfl
      | succ i ih => intro Z; simp only [same, ih]
    have h2 := run_seq h1 (ih (cons false X) Y)
    rw [e, Nat.add_comm] at h2; exact h2

theorem pass_run : run (k + 2) (Gas.mk true true true m ls 0 ((k, g) :: rs)).cfg
    = some (Gas.mk true false false 0 ((k, m) :: ls) g rs).cfg := pass_ones (k + 2) _ _

/-- A run of four or more 1s loses two, and what is left stands two cells further right. -/
theorem turn_run : run 3 (Gas.mk true false true m ls 0 ((k + 2, g) :: rs)).cfg
    = some (Gas.mk false false true m ls 2 ((k, g) :: rs)).cfg := rfl

/-- `111` vanishes. -/
theorem turn_111 : run 3 (Gas.mk true false true m ls 0 ((1, g) :: rs)).cfg
    = some (Gas.mk false false true m ls (g + 3) rs).cfg := rfl

/-- `00` touching a run of 1s: the run gets three cells longer to the left. -/
theorem turn_00_ones : run 4 (Gas.mk true false false (m + 1) ls 0 ((0, 0) :: (k, g) :: rs)).cfg
    = some (Gas.mk false false true m ls 0 ((k + 3, g) :: rs)).cfg := rfl

/-- `111` met from the right: passed, one cell further left. -/
theorem back_111 : run 4 (Gas.mk false false true 0 ((1, g + 1) :: ls) n rs).cfg
    = some (Gas.mk false false true g ls 0 ((1, n + 1) :: rs)).cfg := rfl

/-- `0011` met from the right. -/
theorem back_0011 : run 6 (Gas.mk false false true 0 ((0, 0) :: (0, g + 1) :: ls) n rs).cfg
    = some (Gas.mk true false false 0 ((0, 0) :: (0, g) :: ls) (n + 1) rs).cfg := rfl

/-- `000011` met from the right. -/
theorem back_000011 : run 6 (Gas.mk false false true 0 ((0, 0) :: (2, g) :: ls) n rs).cfg
    = some (Gas.mk true false false 0 ((0, 1) :: (0, g) :: ls) (n + 1) rs).cfg := rfl

/-- A run of four or more 0s met from the right loses two. -/
theorem back_run : run 3 (Gas.mk false false false 0 ((k + 2, g) :: ls) n rs).cfg
    = some (Gas.mk true false false 2 ((k, g) :: ls) n rs).cfg := rfl

/-- `000` met from the right vanishes. -/
theorem back_000 : run 3 (Gas.mk false false false 0 ((1, g) :: ls) n rs).cfg
    = some (Gas.mk true false false (g + 3) ls n rs).cfg := rfl

/-- `1100` met from the right becomes `111`. -/
theorem back_1100 : run 3 (Gas.mk false false false 0 ((0, 0) :: (k, g) :: ls) n rs).cfg
    = some (Gas.mk true false false 1 ((k + 1, g) :: ls) n rs).cfg := rfl

/-! ## The way to a halt: four heads in the turning phase, one after the other -/

/-- First head: `00 1 00` becomes `1111 00`. -/
theorem twin1 : run 4 (Gas.mk true false false (m + 1) ls 0 ((0, 1) :: (0, g) :: rs)).cfg
    = some (Gas.mk false false true m ls 0 ((2, 0) :: (0, g) :: rs)).cfg := rfl

/-- Second head: `11 00` is left. -/
theorem twin2 : run 3 (Gas.mk true false true m ls 0 ((2, 0) :: (0, g) :: rs)).cfg
    = some (Gas.mk false false true m ls 2 ((0, 0) :: (0, g) :: rs)).cfg := rfl

/-- Third head: `000` is left. -/
theorem twin3 : run 3 (Gas.mk true false true m ls 0 ((0, 0) :: (0, g) :: rs)).cfg
    = some (Gas.mk false false true m ls 1 ((1, g) :: rs)).cfg := rfl

/-- Fourth head: the core stands at `c> 0 0 1`, where all nine machines halt. -/
theorem twin4 : ∃ z, run 1 (Gas.mk true false false m ls 0 ((1, g + 1) :: rs)).cfg = some z ∧ next z = none ∧ z.r 2 = true :=
  ⟨_, rfl, rfl, rfl⟩

/-- A second head in the passing phase parts them: `00 1 0000`, both left of the head. -/
theorem twin2_pass : run 13 (Gas.mk true true true m ls 0 ((2, 0) :: (0, g + 1) :: rs)).cfg
    = some (Gas.mk true false false 0 ((2, 1) :: (0, m) :: ls) g rs).cfg := rfl

/-- A third head in the passing phase: `11 0000`, left of the head. -/
theorem twin3_pass : run 11 (Gas.mk true true true (m + 1) ls 0 ((0, 0) :: (0, g + 1) :: rs)).cfg
    = some (Gas.mk true false false 0 ((2, 0) :: (0, m) :: ls) g rs).cfg := rfl

/-- A fourth head in the passing phase makes `11111`, one cell longer on both sides. -/
theorem twin4_pass : run 6 (Gas.mk true true false (m + 1) ls 0 ((1, g + 1) :: rs)).cfg
    = some (Gas.mk false false true m ls 0 ((3, g) :: rs)).cfg := rfl

end rules

/-! ## Every row -/

/-- **From a row with at most two defects at one place the core goes to such a row**, but for the three cases. -/
theorem two_moves (x : Gas) (h : x.Two) (hc : ¬ x.Crowd) (he : ¬ x.Edge) (hw : ¬ x.Twin) :
    ∃ n y, 0 < n ∧ run n x.cfg = some (Gas.cfg y) ∧ y.Two := by
  obtain ⟨r, p, v, m, ls, n, rs⟩ := x
  obtain ⟨hl, hr⟩ := h
  cases r
  · -- to the left
    cases m with
    | succ m => exact ⟨1, _, Nat.one_pos, go_left p v m n ls rs, hl, by simpa [after] using hr⟩
    | zero =>
      cases ls with
      | nil => exact absurd ⟨rfl, Or.inl rfl⟩ he
      | cons d ls =>
        obtain ⟨k, g⟩ := d
        cases v
        · obtain ⟨hk, hl⟩ := hl
          simp at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl
          · cases g with
            | succ g => exact ⟨3, _, by decide, back_00 n g ls rs, ⟨by simp, by simpa [after] using hl⟩, hr⟩
            | zero =>
              cases ls with
              | nil => exact absurd ⟨rfl, Or.inr (Or.inl ⟨0, rfl⟩)⟩ he
              | cons d ls =>
                obtain ⟨k, g⟩ := d
                obtain ⟨hk, hl⟩ := hl
                simp [after] at hk
                rcases hk with rfl | rfl
                · exact ⟨3, _, by decide, back_1100 n g 0 ls rs, ⟨by simp [after], by simpa [after] using hl⟩, hr⟩
                · exact absurd ⟨rfl, Or.inr ⟨g, ls, rfl, rfl⟩⟩ hc
          · exact ⟨3, _, by decide, back_000 n g ls rs, by simpa [after] using hl, hr⟩
          · exact ⟨3, _, by decide, back_run n g 0 ls rs, ⟨by simp [after], by simpa [after] using hl⟩, hr⟩
          · exact ⟨3, _, by decide, back_run n g 1 ls rs, ⟨by simp [after], by simpa [after] using hl⟩, hr⟩
          · exact ⟨3, _, by decide, back_run n g 3 ls rs, ⟨by simp [after], by simpa [after] using hl⟩, hr⟩
        · obtain ⟨hk, hl⟩ := hl
          simp at hk
          cases g with
          | succ g =>
            rcases hk with rfl | rfl
            · exact ⟨3, _, by decide, back_11 n g ls rs, by simpa [after] using hl, ⟨by simp [after], by simpa [after] using hr⟩⟩
            · exact ⟨4, _, by decide, back_111 n g ls rs, by simpa [after] using hl, ⟨by simp [after], by simpa [after] using hr⟩⟩
          | zero =>
            cases ls with
            | nil => exact absurd ⟨rfl, Or.inr (Or.inl ⟨k, rfl⟩)⟩ he
            | cons d ls =>
              obtain ⟨k', g⟩ := d
              rcases hk with rfl | rfl
              · by_cases h0 : k' = 0
                · subst h0
                  cases g with
                  | zero =>
                    cases ls with
                    | nil => exact absurd ⟨rfl, Or.inr (Or.inr ⟨0, rfl⟩)⟩ he
                    | cons d ls => exact absurd ⟨rfl, Or.inl ⟨0, 0, 0, d :: ls, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)⟩⟩ hc
                  | succ g =>
                    exact ⟨6, _, by decide, back_0011 n g ls rs,
                      ⟨by simp [after], by simp [after], by simpa [after, twoL] using hl.2⟩, by simpa [after] using hr⟩
                · by_cases h2 : k' = 2
                  · subst h2
                    exact ⟨6, _, by decide, back_000011 n g ls rs,
                      ⟨by simp [after], by simp [after], by simpa [after, twoL] using hl.2⟩, by simpa [after] using hr⟩
                  · exact absurd ⟨rfl, Or.inl ⟨0, k', g, ls, rfl, rfl, Or.inr (Or.inl ⟨h0, h2⟩)⟩⟩ hc
              · exact absurd ⟨rfl, Or.inl ⟨1, k', g, ls, rfl, rfl, Or.inl rfl⟩⟩ hc
  · -- to the right
    cases n with
    | succ n => exact ⟨1, _, Nat.one_pos, go_right p v m n ls rs, by simpa [after] using hl, hr⟩
    | zero =>
      cases rs with
      | nil => exact absurd ⟨rfl, Or.inl rfl⟩ he
      | cons d rs =>
        obtain ⟨k, g⟩ := d
        cases v
        · -- `00`
          obtain ⟨hk, hr⟩ := hr
          simp [after] at hk
          subst hk
          cases p
          · cases m with
            | zero =>
              cases ls with
              | nil => exact absurd ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ he
              | cons d ls => exact absurd ⟨rfl, rfl, rfl, Or.inl ⟨rfl, by simp, by simp⟩⟩ hc
            | succ m =>
              cases g with
              | zero =>
                cases rs with
                | nil => exact absurd ⟨rfl, Or.inr (Or.inl ⟨0, rfl⟩)⟩ he
                | cons d rs =>
                  obtain ⟨k, g⟩ := d
                  by_cases h0 : k = 0
                  · subst h0
                    exact ⟨4, _, by decide, turn_00_ones m g 0 ls rs, by simpa [after] using hl,
                      ⟨by simpa [after, twoR] using hr.1, by simpa [after, twoR] using hr.2⟩⟩
                  · by_cases h2 : k = 2
                    · subst h2
                      exact ⟨4, _, by decide, turn_00_ones m g 2 ls rs, by simpa [after] using hl,
                        ⟨by simpa [after, twoR] using hr.1, by simpa [after, twoR] using hr.2⟩⟩
                    · exact absurd ⟨rfl, rfl, rfl, Or.inr ⟨k, g, rs, rfl, h0, h2⟩⟩ hc
              | succ g =>
                refine ⟨4, _, by decide, turn_00 m g ls rs, by simpa [after] using hl, ⟨by simp [after], ?_⟩, by simpa [after] using hr⟩
                intro hg
                have hg : g = 0 := hg
                subst hg
                cases rs with
                | nil => rfl
                | cons d rs =>
                  obtain ⟨k, g⟩ := d
                  have hk := hr.1
                  simp [after] at hk
                  subst hk
                  exact absurd ⟨rfl, rfl, rfl, rfl, g, rs, rfl⟩ hw
          · exact ⟨2, _, by decide, pass_00 m g ls rs, ⟨by simp [after], by simpa [after] using hl⟩, by simpa [after] using hr⟩
        · -- a run of 1s
          obtain ⟨⟨hk, hg⟩, hr⟩ := hr
          have hk0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 := hk
          cases p
          · rcases hk0 with rfl | rfl | rfl | rfl | rfl
            · cases g with
              | zero => cases hg rfl; exact absurd ⟨rfl, Or.inr (Or.inl ⟨0, rfl⟩)⟩ he
              | succ g => exact ⟨3, _, by decide, turn_11 m g ls rs, hl, ⟨by simp [after], by simpa [after] using hr⟩⟩
            · exact ⟨3, _, by decide, turn_111 m g ls rs, hl, by simpa [after] using hr⟩
            · exact ⟨3, _, by decide, turn_run m g 0 ls rs, hl, ⟨by simpa [after] using hg, by simpa [after] using hr⟩⟩
            · exact ⟨3, _, by decide, turn_run m g 1 ls rs, hl, ⟨by simpa [after] using hg, by simpa [after] using hr⟩⟩
            · exact ⟨3, _, by decide, turn_run m g 3 ls rs, hl, ⟨by simpa [after] using hg, by simpa [after] using hr⟩⟩
          · exact ⟨k + 2, _, by omega, pass_run m g k ls rs, ⟨by simpa [after] using hk0, by simpa [after] using hl⟩, by simpa [after] using hr⟩

/-- **If the core stops, it has first come to `b> 0 0 1 0 0` in the turning phase, to three defects at one place, or to an end.** -/
theorem stop_needs_twin : ∀ (k : Nat) (x : Gas), x.Two → ∀ z, run k x.cfg = some z → next z = none →
    ∃ j y, j ≤ k ∧ run j x.cfg = some (Gas.cfg y) ∧ y.Two ∧ (y.Twin ∨ y.Crowd ∨ y.Edge) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro x h z hz hn
    by_cases hw : x.Twin
    · exact ⟨0, x, Nat.zero_le _, rfl, h, Or.inl hw⟩
    by_cases hc : x.Crowd
    · exact ⟨0, x, Nat.zero_le _, rfl, h, Or.inr (Or.inl hc)⟩
    by_cases he : x.Edge
    · exact ⟨0, x, Nat.zero_le _, rfl, h, Or.inr (Or.inr he)⟩
    obtain ⟨n, y, h0, h1, h2⟩ := two_moves x h hc he hw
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

/-- **The same for every machine with the core**: a halt needs one of the three. -/
theorem halt_needs_twin {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {e : Role → Q} {f2 : Q}
    (H : IsCore δ e f2) {x : Gas} (h : x.Two) {d : Cfg Q} (hr : Rel e f2 x.cfg d) (hh : Halts δ d) :
    ∃ j y n d', run j x.cfg = some (Gas.cfg y) ∧ y.Two ∧ (y.Twin ∨ y.Crowd ∨ y.Edge) ∧
      steps δ n d = some d' ∧ Rel e f2 y.cfg d' := by
  obtain ⟨k, z, hz, hn⟩ := core_stops H hr hh
  obtain ⟨j, y, _, h1, h2, h3⟩ := stop_needs_twin k x h z hz hn
  obtain ⟨n, d', _, h4, h5⟩ := follow δ H j hr h1
  exact ⟨j, y, n, d', h1, h2, h3, h4, h5⟩

#print axioms halt_needs_twin

end Core
