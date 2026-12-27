import Width

/-!
# Visits to a word, computed

`vis` runs the machine on a finite word that is visited from the left, with nothing known about the tape behind it: whenever the
head leaves the word at its right end (in `C` or `E`), that visit is noted and the head comes back in `B`. `wrun` does this for
a list of visits. `wrun_ok`: if the tape behind answers the noted visits, the word in front of it answers the list.
-/

namespace Trio

open TM

/-- `l`: the cells of the word left of the head, nearest first; `r`: the cells from the head on. -/
def vis : Nat → List Bool → List Bool → St → Option (List Bool × List St)
  | 0, _, _, _ => none
  | n + 1, l, b :: r, s =>
    match trans s b with
    | none => none
    | some (b', .R, s') => vis n (b' :: l) r s'
    | some (b', .L, s') =>
      match l with
      | a :: l => vis n l (a :: b' :: r) s'
      | [] => match s' with
        | .B => some (b' :: r, [])
        | _ => none
  | n + 1, a :: l, [], s =>
    match s with
    | .C => (vis n l [a] .B).map fun p => (p.1, .C :: p.2)
    | .E => (vis n l [a] .B).map fun p => (p.1, .E :: p.2)
    | _ => none
  | _ + 1, [], [], _ => none

theorem step_right {s s' : St} {b b' : Bool} (h : trans s b = some (b', .R, s')) (L R : Tape) :
    step trans ⟨L, cons b R, s⟩ = some ⟨cons b' L, R, s'⟩ := by
  have e : trans s (cons b R 0) = some (b', .R, s') := h
  unfold step; simp only [e]; rfl

theorem step_left {s s' : St} {b b' : Bool} (h : trans s b = some (b', .L, s')) (L R : Tape) :
    step trans ⟨L, cons b R, s⟩ = some (onL L (cons b' R) s') := by
  have e : trans s (cons b R 0) = some (b', .L, s') := h
  unfold step; simp only [e]; rfl

theorem vis_ok : ∀ (n : Nat) {l r w : List Bool} {s : St} {o : List St} {X Y : Tape}, vis n l r s = some (w, o) → ZAns o X Y →
    ∃ j, ∀ L, steps j ⟨app l L, app r X, s⟩ = some (onL L (app w Y) .B) := by
  intro n
  induction n with
  | zero => intro l r w s o X Y h _; simp [vis] at h
  | succ n ih =>
    intro l r w s o X Y h hz
    cases r with
    | cons b r =>
      unfold vis at h
      split at h
      · cases h
      · rename_i b' s' ht
        obtain ⟨j, hj⟩ := ih h hz
        refine ⟨j + 1, fun L => ?_⟩
        rw [← hj L]
        exact steps_succ_of_step trans j (step_right ht _ _)
      · rename_i b' s' ht
        split at h
        · rename_i a l
          obtain ⟨j, hj⟩ := ih h hz
          refine ⟨j + 1, fun L => ?_⟩
          rw [← hj L]
          exact steps_succ_of_step trans j (step_left ht _ _)
        · split at h
          · cases h
            cases zans_nil hz
            exact ⟨1, fun L => steps_succ_of_step trans 0 (step_left ht _ _)⟩
          · cases h
    | nil =>
      cases l with
      | nil => simp [vis] at h
      | cons a l =>
        have key : ∀ t, (vis n l [a] .B).map (fun p => (p.1, t :: p.2)) = some (w, o) →
            ∃ j, ∀ L, steps j ⟨app (a :: l) L, app [] X, t⟩ = some (onL L (app w Y) .B) := by
          intro t h
          cases hv : vis n l [a] .B with
          | none => rw [hv] at h; cases h
          | some p =>
            rw [hv] at h
            cases h
            obtain ⟨Z, j1, h1, h2⟩ := zans_cons hz
            obtain ⟨j2, h3⟩ := ih hv h2
            exact ⟨j1 + j2, fun L => steps_seq trans (h1 _) (h3 L)⟩
        cases s with
        | C => exact key _ h
        | E => exact key _ h
        | A | B | D | F => simp [vis] at h

/-- One visit to a word, then the next. -/
def wrun : List St → List Bool → Option (List Bool × List St)
  | [], w => some (w, [])
  | s :: l, w => match vis 4000 [] w s with
    | none => none
    | some p => match wrun l p.1 with
      | none => none
      | some q => some (q.1, p.2 ++ q.2)

theorem wrun_ok : ∀ {l : List St} {w w' : List Bool} {o : List St} {X Y : Tape}, wrun l w = some (w', o) → ZAns o X Y →
    ZAns l (app w X) (app w' Y)
  | [], _, _, _, _, _, h, hz => by cases h; cases zans_nil hz; exact .nil _
  | s :: l, w, w', o, X, Y, h, hz => by
    unfold wrun at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i q hq
        cases h
        obtain ⟨Z, h1, h2⟩ := zans_append _ hz
        obtain ⟨j, hj⟩ := vis_ok _ hp h1
        exact .cons hj (wrun_ok hq h2)

/-- `m` digits showing `v` as a word. -/
def zw : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, v => zd (v % 3) ++ zw m (v / 3)

theorem zw_app (m : Nat) : ∀ v X, app (zw m v) X = zblk m v X := by
  induction m with
  | zero => intro v X; rfl
  | succ m ih => intro v X; rw [zw, ← app_app, ih]; rfl

/-- `C^r` on every word of a list, for a list that is closed under it: the word stays in the list, and between `lo` and `hi`
visits in `t` go on. -/
def closedC (S : List (List Bool)) (t : St) (r lo hi : Nat) : Bool :=
  S.all fun w => match wrun (rp r .C) w with
    | none => false
    | some p => S.contains p.1 && decide (lo ≤ p.2.length) && decide (p.2.length ≤ hi) && p.2 == rp p.2.length t

theorem closedC_ok {S : List (List Bool)} {t : St} {r lo hi : Nat} (h : closedC S t r lo hi = true) {w : List Bool} (hw : w ∈ S) :
    ∃ w' j, w' ∈ S ∧ lo ≤ j ∧ j ≤ hi ∧ ∀ X Y, ZAns (rp j t) X Y → ZAns (rp r .C) (app w X) (app w' Y) := by
  have h := List.all_eq_true.mp h w hw
  split at h
  · cases h
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨p.1, p.2.length, h1, h2, h3, fun X Y hz => wrun_ok hp (by rw [h4]; exact hz)⟩

theorem closedC_iter {S : List (List Bool)} {t : St} {r lo hi : Nat} (h : closedC S t r lo hi = true) (n : Nat) :
    ∀ {w : List Bool}, w ∈ S → ∃ w' j, w' ∈ S ∧ n * lo ≤ j ∧ j ≤ n * hi ∧
      ∀ X Y, ZAns (rp j t) X Y → ZAns (rp (n * r) .C) (app w X) (app w' Y) := by
  induction n with
  | zero => intro w hw; exact ⟨w, 0, hw, by omega, by omega, fun X Y hz => by
      cases zans_nil hz; rw [Nat.zero_mul]; exact .nil _⟩
  | succ n ih =>
    intro w hw
    obtain ⟨w1, j1, a1, a2, a3, a4⟩ := closedC_ok h hw
    obtain ⟨w2, j2, b1, b2, b3, b4⟩ := ih a1
    refine ⟨w2, j1 + j2, b1, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega, fun X Y hz => ?_⟩
    rw [rp_add] at hz
    obtain ⟨Z, h1, h2⟩ := zans_append _ hz
    rw [Nat.succ_mul, Nat.add_comm, rp_add]
    exact zans_concat (a4 _ _ h1) (b4 _ _ h2)

/-- Any number of looks: `54` at a time, then one at a time. -/
theorem closedC_run {S : List (List Bool)} {t : St} {lo hi c : Nat} (h : closedC S t 54 lo hi = true)
    (h1 : closedC S t 1 0 c = true) (n : Nat) {w : List Bool} (hw : w ∈ S) : ∃ w' j, w' ∈ S ∧ n / 54 * lo ≤ j ∧
      j ≤ n / 54 * hi + 54 * c ∧ ∀ X Y, ZAns (rp j t) X Y → ZAns (rp n .C) (app w X) (app w' Y) := by
  obtain ⟨w1, j1, a1, a2, a3, a4⟩ := closedC_iter h (n / 54) hw
  obtain ⟨w2, j2, b1, b2, b3, b4⟩ := closedC_iter h1 (n % 54) a1
  have : n % 54 * c ≤ 54 * c := Nat.mul_le_mul_right c (by omega)
  refine ⟨w2, j1 + j2, b1, by omega, by omega, fun X Y hz => ?_⟩
  rw [rp_add] at hz
  obtain ⟨Z, h1, h2⟩ := zans_append _ hz
  have e : rp n St.C = rp (n / 54 * 54) .C ++ rp (n % 54 * 1) .C := by rw [← rp_add]; congr 1; omega
  rw [e]
  exact zans_concat (a4 _ _ h1) (b4 _ _ h2)

end Trio
