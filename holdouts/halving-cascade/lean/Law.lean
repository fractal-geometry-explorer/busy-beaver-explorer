import Defects

/-!
# The ground to the right of a `0000`

A `0000` stands only to the left of the head, and it is always made by a head that passes a `1111`.  That head goes on in a fixed
phase, and it must pass the next defect as well to come further.  So the number of cells of ground between a `0000` and the next defect to
its right is not free: **3 mod 4 up to a `00` or `0000`, 2 mod 4 up to a `11`** (`Linked`).  The core keeps this rule as long as no
defects touch (`law_moves`, `law_until_touch`).  The rows that the core makes are thus not arbitrary rows of defects.
-/

namespace Core

open TM Ground

/-- `ls` lists the defects to the left of the head, the nearest first, `c` is the colour of the nearest. -/
def FourFirst : List (Nat × Nat) → Prop
  | (2, _) :: _ => True
  | _ => False

/-- Left of each defect: if the next one is a `0000`, the ground between them has 3 cells mod 4 (colour 0) or 2 (colour 1). -/
def Linked : Bool → List (Nat × Nat) → Prop
  | _, [] => True
  | c, (_, g) :: ls => (FourFirst ls → g % 4 = if c then 2 else 3) ∧ Linked (after (!c) g) ls

/-- Value and phase of a head `m` cells to the right of a `0000` that it has just made. -/
def track (m : Nat) : Bool × Bool :=
  match m % 4 with
  | 0 => (false, false)
  | 1 => (true, false)
  | 2 => (false, true)
  | _ => (true, true)

/-- The rule for a row; a head going right that has a `0000` as nearest defect behind it is in the phase the `0000` was left in. -/
def Gas.Law (x : Gas) : Prop :=
  Linked (after x.v x.m) x.ls ∧ (x.right = true → FourFirst x.ls → (x.v, x.p) = track x.m)

theorem track_succ {v p : Bool} {m : Nat} (h : (v, p) = track m) : (!v, if v then !p else p) = track (m + 1) := by
  unfold track at *
  have : m % 4 < 4 := Nat.mod_lt _ (by decide)
  have e : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
  rw [e]
  match hm : m % 4, this with
  | 0, _ => rw [hm] at h; cases h; rfl
  | 1, _ => rw [hm] at h; cases h; rfl
  | 2, _ => rw [hm] at h; cases h; rfl
  | 3, _ => rw [hm] at h; cases h; rfl

theorem track_pass {v : Bool} {m : Nat} (h : (v, true) = track m) : m % 4 = if v then 3 else 2 := by
  unfold track at h
  have : m % 4 < 4 := Nat.mod_lt _ (by decide)
  match hm : m % 4, this with
  | 0, _ => rw [hm] at h; cases h
  | 1, _ => rw [hm] at h; cases h
  | 2, _ => rw [hm] at h; cases h; rfl
  | 3, _ => rw [hm] at h; cases h; rfl

/-- **Every move away from touching defects keeps the rule.** -/
theorem law_moves (x : Gas) (h : x.Ok) (w : x.Law) (ht : ¬ x.Touch) (he : ¬ x.AtEnd) :
    ∃ n y, 0 < n ∧ run n x.cfg = some (Gas.cfg y) ∧ y.Ok ∧ y.Law := by
  obtain ⟨r, p, v, m, ls, n, rs⟩ := x
  obtain ⟨hl, hr⟩ := h
  obtain ⟨wl, wp⟩ := w
  cases r
  · cases m with
    | succ m => exact ⟨1, _, Nat.one_pos, go_left p v m n ls rs, ⟨hl, by simpa [after] using hr⟩, wl, fun e => by cases e⟩
    | zero =>
      cases ls with
      | nil => exact absurd ⟨rfl, rfl⟩ he
      | cons d ls =>
        obtain ⟨k, g⟩ := d
        have hg : g ≠ 0 := fun e => ht ⟨k, g, ls, rfl, rfl, e⟩
        obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
        obtain ⟨hk, hl⟩ := hl
        obtain ⟨w1, w2⟩ := wl
        cases v
        · rcases hk with rfl | ⟨rfl, _⟩
          · refine ⟨3, _, by decide, back_00 n g ls rs, ⟨⟨Or.inl rfl, by simpa [after] using hl⟩, hr⟩, ⟨fun f => ?_, by simpa [after] using w2⟩, fun _ f => by cases f⟩
            have := w1 f
            simp [after] at this ⊢; omega
          · refine ⟨3, _, by decide, back_0000 n (g + 1) ls rs, ⟨⟨Or.inl rfl, by simpa [after] using hl⟩, hr⟩, ⟨fun f => ?_, by simpa [after] using w2⟩, fun _ f => by cases f⟩
            have := w1 f
            simp [after] at this ⊢; omega
        · rcases hk with rfl | ⟨_, h⟩
          · exact ⟨3, _, by decide, back_11 n g ls rs, ⟨by simpa [after] using hl, Or.inl rfl, by simpa [after] using hr⟩,
              by simpa [after] using w2, fun e => by cases e⟩
          · cases h
  · have wp := wp rfl
    cases n with
    | succ n => exact ⟨1, _, Nat.one_pos, go_right p v m n ls rs, ⟨by simpa [after] using hl, hr⟩, by simpa [after] using wl, fun _ f => track_succ (wp f)⟩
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
            · exact ⟨4, _, by decide, turn_00 m g ls rs, ⟨by simpa [after] using hl, Or.inr ⟨rfl, rfl⟩, by simpa [after] using hr⟩,
                by simpa [after] using wl, fun e => by cases e⟩
            · exact ⟨2, _, by decide, pass_00 (m + 1) (g + 1) ls rs, ⟨⟨Or.inl rfl, by simpa [after] using hl⟩, by simpa [after] using hr⟩,
                ⟨fun f => track_pass (wp f), by simpa [after] using wl⟩, fun _ f => by cases f⟩
          · cases h
        · rcases hk with rfl | ⟨rfl, _⟩
          · cases p
            · exact ⟨3, _, by decide, turn_11 (m + 1) g ls rs, ⟨hl, Or.inl rfl, by simpa [after] using hr⟩, wl, fun e => by cases e⟩
            · exact ⟨2, _, by decide, pass_11 (m + 1) (g + 1) ls rs, ⟨⟨Or.inl rfl, by simpa [after] using hl⟩, by simpa [after] using hr⟩,
                ⟨fun f => track_pass (wp f), by simpa [after] using wl⟩, fun _ f => by cases f⟩
          · cases p
            · exact ⟨3, _, by decide, turn_1111 (m + 1) (g + 1) ls rs, ⟨hl, Or.inl rfl, by simpa [after] using hr⟩, wl, fun e => by cases e⟩
            · exact ⟨4, _, by decide, pass_1111 (m + 1) (g + 1) ls rs, ⟨⟨Or.inr ⟨rfl, rfl⟩, by simpa [after] using hl⟩, by simpa [after] using hr⟩,
                ⟨fun f => track_pass (wp f), by simpa [after] using wl⟩, fun _ _ => rfl⟩

/-- **From a row that keeps the rule, if the core stops, the head has first come to touching defects or to an end of the row, and the rule held
all the way there.** -/
theorem law_until_touch : ∀ (k : Nat) (x : Gas), x.Ok → x.Law → ∀ z, run k x.cfg = some z → next z = none →
    ∃ j y, j ≤ k ∧ run j x.cfg = some (Gas.cfg y) ∧ y.Ok ∧ y.Law ∧ (y.Touch ∨ y.AtEnd) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro x h w z hz hn
    by_cases ht : x.Touch
    · exact ⟨0, x, Nat.zero_le _, rfl, h, w, Or.inl ht⟩
    by_cases he : x.AtEnd
    · exact ⟨0, x, Nat.zero_le _, rfl, h, w, Or.inr he⟩
    obtain ⟨n, y, h0, h1, h2, w2⟩ := law_moves x h w ht he
    by_cases hk : n ≤ k
    · have e : n + (k - n) = k := by omega
      have h3 := run_add n (k - n) h1
      rw [e, hz] at h3
      obtain ⟨j, u, hj, h4, h5⟩ := ih (k - n) (by omega) y h2 w2 z h3.symm hn
      exact ⟨n + j, u, by omega, by rw [run_add n j h1, h4], h5⟩
    · exfalso
      have e : k + (n - k) = n := by omega
      have h3 := run_add k (n - k) hz
      rw [e, h1] at h3
      obtain ⟨i, hi⟩ : ∃ i, n - k = i + 1 := ⟨n - k - 1, by omega⟩
      rw [hi] at h3
      simp [run, hn] at h3

#print axioms law_until_touch

end Core
