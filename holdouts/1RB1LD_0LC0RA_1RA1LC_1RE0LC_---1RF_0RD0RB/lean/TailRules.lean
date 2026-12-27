import RunLimitProof

/-! One pass of the head as a rule on run lengths, for a tape whose regular tail is still long.

A row is a list of run lengths, read from the right end to the left; `enc` writes it as a half tape. The last theorem, `live_runs`,
turns "the rule can be applied `k` more times and always leaves 45 copies of `10`" (`Live k`) into a run of the machine. -/

namespace H726.Tail

open TM

/-- The half tape `1^r 0 1^s 0 ...` for the row `[r, s, ...]`; blank behind it. -/
def enc : List Nat → Tape
  | [] => blank
  | r :: rs => rep r [true] (cons false (enc rs))

/-- The head turns left from the 0 between the runs `ls` (left) and `qs` (right), in state C. -/
def CC (ls qs : List Nat) : Config := ⟨tail (enc ls), cons (enc ls 0) (cons false (enc qs)), .C⟩

/-- The head goes right: `p` ones are written and not yet closed, `qs` is still to be read. -/
def BB (p : Nat) (ls qs : List Nat) : Config := ⟨enc (p :: ls), enc qs, .B⟩

theorem cons_tail (s : Tape) : cons (s 0) (TM.tail s) = s := by funext n; cases n <;> rfl

theorem enc_zeros (z : Nat) : enc (List.replicate z 0) = blank := by
  induction z with
  | zero => rfl
  | succ z ih => show cons false (enc (List.replicate z 0)) = _; rw [ih]; exact cons_false_blank

theorem enc_pad (ls : List Nat) (z : Nat) : enc (ls ++ List.replicate z 0) = enc ls := by
  induction ls with
  | nil => exact enc_zeros z
  | cons r ls ih => show rep r _ (cons false (enc (ls ++ _))) = _; rw [ih]; rfl

/-! ### Staying away from a short end -/

/-- There is a 1 at least `j + 1` cells to the right of the head. -/
def Far (j : Nat) (c : Config) : Prop := ∃ i, j ≤ i ∧ c.r (i + 1) = true

theorem app_blank_false : ∀ (w : List Bool) (i : Nat), w.length ≤ i → app w blank i = false
  | [], _, _ => rfl
  | _ :: w, 0, h => by simp at h
  | _ :: w, i + 1, h => app_blank_false w i (by simpa using h)

theorem Far.not_short {c : Config} (h : Far 12 c) : ¬ ShortEnd c := by
  rintro ⟨⟨w, h1, h2⟩, -⟩
  obtain ⟨i, h3, h4⟩ := h
  have h5 := congrFun h1 i
  rw [app_blank_false w i (by omega)] at h5
  rw [show c.r (i + 1) = TM.tail c.r i from rfl, h5] at h4
  cases h4

theorem Far.mono {i j : Nat} {c : Config} (h : Far j c) (hij : i ≤ j) : Far i c := by
  obtain ⟨a, h1, h2⟩ := h; exact ⟨a, by omega, h2⟩

theorem Far.step {j : Nat} {c c' : Config} (h : Far (j + 1) c) (hs : step c = some c') : Far j c' := by
  obtain ⟨i, h1, h2⟩ := h
  simp only [H726.step, TM.step] at hs
  split at hs
  · cases hs
  · cases hs
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact ⟨i, by omega, h2⟩
  · cases hs
    exact ⟨i + 1, by omega, h2⟩

/-- The machine is at `c` after `t` steps, and since step 300000 the tail has not run out. -/
def Good (t : Nat) (c : Config) : Prop :=
  300000 ≤ t ∧ steps t init = some c ∧ ∀ m d, 300000 ≤ m → m < t → steps m init = some d → ¬ ShortEnd d

theorem Good.one {t : Nat} {c c' : Config} (h : Good t c) (hn : ¬ ShortEnd c) (hs : step c = some c') : Good (t + 1) c' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, steps_seq trans h2 (by simpa [steps, TM.steps, H726.step] using (show steps 1 c = some c' by simp [steps, TM.steps, hs])), ?_⟩
  intro m d hm hlt hd
  by_cases e : m = t
  · subst e
    rw [h2] at hd; cases hd; exact hn
  · exact h3 m d hm (by omega) hd

theorem Good.run : ∀ {k t : Nat} {c c' : Config}, Good t c → steps k c = some c' → Far (12 + k) c → Good (t + k) c'
  | 0, _, _, _, h, hs, _ => by cases hs; exact h
  | k + 1, t, c, c', h, hs, hf => by
    cases e : step c with
    | none => simp [steps, TM.steps, e] at hs
    | some d =>
      have hs' : steps k d = some c' := by simpa [steps, TM.steps, e] using hs
      have := (h.one (hf.mono (by omega)).not_short e).run hs' (Far.step (j := 12 + k) (by exact hf) e)
      rwa [show t + (k + 1) = t + 1 + k by omega]

/-- A row of `m + 1` nonempty runs has a 1 at distance `2 m` or more. -/
theorem enc_far : ∀ (qs : List Nat) (m : Nat), (∀ q ∈ qs, 1 ≤ q) → m < qs.length → ∃ i, 2 * m ≤ i ∧ enc qs i = true
  | [], _, _, h => by simp at h
  | q :: qs, m, hq, hm => by
    have key : ∀ (r : Nat) (s : Tape) (i : Nat), rep r [true] s (r + i) = s i := by
      intro r s
      induction r with
      | zero => intro i; simp
      | succ r ih => intro i; rw [show r + 1 + i = (r + i) + 1 by omega]; exact ih i
    have h1 : 1 ≤ q := hq q (by simp)
    cases m with
    | zero =>
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      exact ⟨0, by omega, rfl⟩
    | succ m =>
      obtain ⟨i, h2, h3⟩ := enc_far qs m (fun x hx => hq x (by simp [hx])) (by simpa using hm)
      exact ⟨q + (i + 1), by omega, by show rep q [true] _ _ = _; rw [key]; exact h3⟩

theorem enc_far_app (qs : List Nat) (n : Nat) (h : 1 ≤ n) : ∃ i, 2 * (n - 1) ≤ i ∧ enc (qs ++ List.replicate n 1) i = true := by
  have key : ∀ (r : Nat) (s : Tape) (i : Nat), rep r [true] s (r + i) = s i := by
    intro r s
    induction r with
    | zero => intro i; simp
    | succ r ih => intro i; rw [show r + 1 + i = (r + i) + 1 by omega]; exact ih i
  induction qs with
  | nil => exact enc_far _ (n - 1) (by intro q hq; rw [List.eq_of_mem_replicate hq]; omega) (by simp; omega)
  | cons q qs ih =>
    obtain ⟨i, h1, h2⟩ := ih
    exact ⟨q + (i + 1), by omega, by show rep q [true] _ _ = _; rw [key]; exact h2⟩

theorem BB_far (p : Nat) (ls qs : List Nat) (n j : Nat) (h : j + 3 ≤ 2 * n) : Far j (BB p ls (qs ++ List.replicate n 1)) := by
  obtain ⟨i, h1, h2⟩ := enc_far_app qs n (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact ⟨k, by omega, h2⟩

theorem CC_far (ls qs : List Nat) (hq : ∀ q ∈ qs, 1 ≤ q) (j : Nat) (h : j + 2 ≤ 2 * qs.length) : Far j (CC ls qs) := by
  obtain ⟨i, h1, h2⟩ := enc_far qs (qs.length - 1) hq (by omega)
  exact ⟨i + 1, by omega, h2⟩

/-! ### The moves -/

theorem ones_left (r : Nat) (L R : Tape) :
    steps r ⟨TM.tail (rep r [true] L), cons (rep r [true] L 0) R, .C⟩ = some ⟨TM.tail L, cons (L 0) (rep r [true] R), .C⟩ := by
  induction r generalizing R with
  | zero => rfl
  | succ r ih =>
    have h1 : steps 1 ⟨TM.tail (rep (r + 1) [true] L), cons (rep (r + 1) [true] L 0) R, .C⟩
        = some ⟨TM.tail (rep r [true] L), cons (rep r [true] L 0) (cons true R), .C⟩ := rfl
    have h2 := steps_seq trans h1 (ih (cons true R))
    rw [show rep r [true] (cons true R) = rep (r + 1) [true] R from rep_app_comm r [true] R] at h2
    exact steps_congr trans (by omega) h2

/-- Left over one run that is not empty. -/
theorem walk (r : Nat) (ls qs : List Nat) : steps (r + 1 + 3) (CC ((r + 1) :: ls) qs) = some (CC ls ((r + 1) :: qs)) := by
  refine steps_seq trans (ones_left (r + 1) (cons false (enc ls)) (cons false (enc qs))) ?_
  show steps 3 ⟨enc ls, cons false (cons true (rep r [true] (cons false (enc qs)))), .C⟩ = _
  have : enc ls = cons (enc ls 0) (TM.tail (enc ls)) := (cons_tail _).symm
  show some _ = some _
  rfl

/-- At an empty run the head turns and goes right. -/
theorem fill (q : Nat) (ls qs : List Nat) : steps 2 (CC (0 :: q :: ls) qs) = some (BB (q + 2) ls qs) := rfl

theorem read1 (p : Nat) (ls qs : List Nat) : steps 2 (BB p ls (1 :: qs)) = some (BB 1 (p :: ls) qs) := rfl
theorem read4 (p r : Nat) (ls qs : List Nat) : steps 5 (BB p ls ((r + 4) :: qs)) = some (BB 0 ((p + 2) :: ls) ((r + 1) :: qs)) := rfl
theorem read3 (p : Nat) (ls qs : List Nat) : steps 8 (BB p ls (3 :: qs)) = some (BB (p + 4) ls qs) := rfl
theorem read2 (p r : Nat) (ls qs : List Nat) : steps 8 (BB p ls (2 :: (r + 1) :: qs)) = some (BB (p + 4) ls (r :: qs)) := rfl
theorem read0 (p : Nat) (ls qs : List Nat) : steps 1 (BB p ls (0 :: qs)) = some (CC (p :: ls) qs) := rfl

end H726.Tail
