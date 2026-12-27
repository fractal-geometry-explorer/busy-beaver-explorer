import Excursion

/-!
# A long run in blocks

The two lists of a state are kept as runs of equal numbers.  `rstep` crosses a block at once, lets a wall eat as many
digits as it can at once (`eat`, `walk`), and otherwise makes one move of the map on the numbers next to the head
(`next_frame`).  Every state carries a lower bound for the number of moves made so far, and every move of the map is at
least one step of the machine.  `go_run` proves the simulator for every start.  `short_run` (kernel) and `medium_run` (`native_decide`) run it;
`SizeMap.lean` and `LongBound.lean` go further.
-/

set_option autoImplicit false

namespace H41716

open TM

/-- Runs of equal numbers: `(v, c)` stands for `c + 1` copies of `v`. -/
abbrev Runs := List (Nat × Nat)

def ex : Runs → List Nat
  | [] => []
  | (v, c) :: X => List.replicate (c + 1) v ++ ex X

/-- `n` copies of `v` in front. -/
def push (v n : Nat) (X : Runs) : Runs :=
  match n with
  | 0 => X
  | n + 1 => match X with
    | (w, c) :: Y => if v = w then (v, c + n + 1) :: Y else (v, n) :: X
    | [] => [(v, n)]

theorem ex_push (v n : Nat) (X : Runs) : ex (push v n X) = List.replicate n v ++ ex X := by
  unfold push
  split
  · rfl
  · split
    · split
      · subst_vars
        simp only [ex, ← List.append_assoc, List.replicate_append_replicate]
        congr 2; omega
      · rfl
    · rfl

/-- The first number and the rest. -/
def pop : Runs → Option (Nat × Runs)
  | [] => none
  | (v, 0) :: X => some (v, X)
  | (v, c + 1) :: X => some (v, (v, c) :: X)

theorem ex_pop {X Y : Runs} {v : Nat} (h : pop X = some (v, Y)) : ex X = v :: ex Y := by
  unfold pop at h
  split at h <;> cases h <;> simp [ex, List.replicate_succ]

theorem ex_pop_none {X : Runs} (h : pop X = none) : X = [] := by
  unfold pop at h
  split at h <;> first | rfl | cases h

def rbump (X : Runs) : Runs :=
  match pop X with
  | none => [(0, 0)]
  | some (v, Y) => push (v + 1) 1 Y

theorem ex_rbump (X : Runs) : ex (rbump X) = bump (ex X) := by
  unfold rbump
  split
  · next h => rw [ex_pop_none h]; rfl
  · next h => rw [ex_pop h, ex_push]; rfl

/-- `seat (c + 1)`. -/
def rseat (c : Nat) (X : Runs) : Runs := push 0 1 (push 1 c (rbump X))

theorem ex_rseat (c : Nat) (X : Runs) : ex (rseat c X) = seat (c + 1) (ex X) := by
  simp only [rseat, ex_push, ex_rbump]; rfl

/-- The first `n` numbers and the rest. -/
def take : Nat → Runs → List Nat × Runs
  | 0, X => ([], X)
  | n + 1, X => match pop X with
    | none => ([], [])
    | some (v, Y) => let (l, Z) := take n Y; (v :: l, Z)

theorem ex_take (n : Nat) (X : Runs) : ex X = (take n X).1 ++ ex (take n X).2 := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    unfold take
    split
    · next h => rw [ex_pop_none h]; rfl
    · next h => rw [ex_pop h, ih]; rfl

theorem take_full (n : Nat) (X : Runs) : (take n X).1.length = n ∨ (take n X).2 = [] := by
  induction n generalizing X with
  | zero => exact .inl rfl
  | succ n ih =>
    unfold take
    split
    · exact .inr rfl
    · next Y _ => simpa using ih Y

def pushes (l : List Nat) (X : Runs) : Runs := l.foldr (fun v Y => push v 1 Y) X

theorem ex_pushes (l : List Nat) (X : Runs) : ex (pushes l X) = l ++ ex X := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [pushes, List.foldr_cons, ex_push] at ih ⊢; rw [ih]; rfl

theorem frame_right {m m' : Mode} {w v w' v' : List Nat} (Y : List Nat) (h : next (m, w, v) = some (m', w', v'))
    (hv : v ≠ []) : next (m, w, v ++ Y) = some (m', w', v' ++ Y) := by
  obtain ⟨r, v, rfl⟩ := List.exists_cons_of_ne_nil hv
  unfold next at h
  split at h <;> rename_i e <;> cases e <;> cases h <;> rfl

theorem frame_left {m m' : Mode} {a b : Nat} {v w' v' : List Nat} (X : List Nat)
    (h : next (m, [a, b], v) = some (m', w', v')) : next (m, a :: b :: X, v) = some (m', w' ++ X, v') := by
  unfold next at h
  split at h <;> rename_i e <;> cases e <;> cases h <;> rfl

/-- A move of the map only looks at two numbers on one side and one on the other. -/
theorem next_frame {m m' : Mode} {w v w' v' X Y : List Nat} (h : next (m, w, v) = some (m', w', v'))
    (hw : w.length = 2 ∨ X = []) (hv : v.length = 1 ∨ Y = []) :
    next (m, w ++ X, v ++ Y) = some (m', w' ++ X, v' ++ Y) := by
  have h' : next (m, w ++ X, v) = some (m', w' ++ X, v') := by
    rcases hw with hw | rfl
    · match w, hw with
      | [a, b], _ => exact frame_left X h
    · simpa using h
  rcases hv with hv | rfl
  · exact frame_right Y h' (by rintro rfl; cases hv)
  · simpa using h'

structure RS where
  m : Mode
  L : Runs
  R : Runs
  t : Nat

def RS.st (s : RS) : S := (s.m, ex s.L, ex s.R)

/-- One move of the map. -/
def single (s : RS) : Option RS :=
  let l := take 2 s.L
  let r := take 1 s.R
  match next (s.m, l.1, r.1) with
  | none => none
  | some (m, w, v) => some ⟨m, pushes w l.2, pushes v r.2, s.t + 1⟩

/-- A wall 2 in front of `k + 1` digits, `a` digits behind the head. -/
def meal (a k : Nat) (L R : Runs) (t : Nat) : Option RS :=
  match R with
  | [] => some ⟨.C, push 1 (a + 3 * (k + 1)) (push 2 1 L), [], t + (4 * a * (k + 1) + 6 * (k + 1) * k)⟩
  | (r, b) :: R =>
    if r = 1 ∧ 3 ≤ b then
      let j := min (k + 1) ((b + 1) / 4)
      some ⟨.C, push 1 (a + 5 * j) (push 2 1 (push 1 (k + 1 - j) L)), push 1 (b + 1 - 4 * j) R,
        t + (4 * a * j + 10 * j * (j - 1))⟩
    else none

def rstep (s : RS) : Option RS :=
  match s with
  | ⟨.C, (1, c) :: (2, 0) :: (1, k) :: L, R, t⟩ =>
    match meal (c + 1) k L R t with
    | some s' => some s'
    | none => some ⟨.C, (2, 0) :: (1, k) :: L, rseat c R, t + (c + 1)⟩
  | ⟨.C, (2, 0) :: (1, k) :: L, R, t⟩ =>
    match meal 0 k L R t with
    | some s' => some s'
    | none => single s
  | ⟨.C, (1, c) :: L, R, t⟩ => some ⟨.C, L, rseat c R, t + (c + 1)⟩
  | ⟨.B, L, (1, c) :: R, t⟩ => some ⟨.B, rseat c L, R, t + (c + 1)⟩
  | s => single s

def rrun : Nat → RS → Option RS
  | 0, s => some s
  | n + 1, s => match rstep s with
    | none => none
    | some s' => rrun n s'

def first : RS := ⟨.B, [(0, 0)], [], 0⟩

theorem ex_ones (c : Nat) (X : Runs) : ex ((1, c) :: X) = ones (c + 1) (ex X) := rfl
theorem ex_two (X : Runs) : ex ((2, 0) :: X) = 2 :: ex X := rfl

/-- From `s` the map goes to `s'` in at least as many moves as were counted. -/
def Counts (s s' : RS) : Prop := ∃ u, s'.t = s.t + u ∧ Go u s.st s'.st

theorem single_counts {s s' : RS} (h : single s = some s') : Counts s s' := by
  unfold single at h
  simp only at h
  split at h
  · cases h
  · next m w v e =>
    cases h
    refine ⟨1, rfl, Go.one ?_⟩
    have f := next_frame (X := ex (take 2 s.L).2) (Y := ex (take 1 s.R).2) e
      ((take_full 2 s.L).imp id (fun h => by rw [h]; rfl)) ((take_full 1 s.R).imp id (fun h => by rw [h]; rfl))
    rw [← ex_take, ← ex_take] at f
    simp only [RS.st, ex_pushes]
    exact f

theorem meal_counts {a k t : Nat} {L R : Runs} {s' : RS} (h : meal a k L R t = some s') :
    ∃ u, s'.t = t + u ∧ Go u (.C, ones a (2 :: ones (k + 1) (ex L)), ex R) s'.st := by
  unfold meal at h
  split at h
  · cases h
    refine ⟨_, rfl, ?_⟩
    simp only [RS.st, ex_push]
    exact walk (k + 1) a (ex L)
  · next r b R =>
    split at h
    · next hr =>
      obtain ⟨rfl, hb⟩ := hr
      cases h
      refine ⟨_, rfl, ?_⟩
      simp only [RS.st, ex_push]
      have hj : min (k + 1) ((b + 1) / 4) ≤ k + 1 := Nat.min_le_left _ _
      have hj' : 4 * min (k + 1) ((b + 1) / 4) ≤ b + 1 := by
        have := Nat.min_le_right (k + 1) ((b + 1) / 4)
        omega
      generalize min (k + 1) ((b + 1) / 4) = j at hj hj' ⊢
      have e := eat j a (ones (k + 1 - j) (ex L)) (ones (b + 1 - 4 * j) (ex R))
      rw [ones_add, ones_add, show j + (k + 1 - j) = k + 1 by omega, show 4 * j + (b + 1 - 4 * j) = b + 1 by omega] at e
      exact e
    · cases h

theorem rstep_counts {s s' : RS} (h : rstep s = some s') : Counts s s' := by
  unfold rstep at h
  split at h
  · split at h
    · next e => cases h; exact meal_counts e
    · cases h
      refine ⟨_, rfl, ?_⟩
      simp only [RS.st, ex_rseat]
      exact c_run _ _ _
  · split at h
    · next e => cases h; exact meal_counts e
    · exact single_counts h
  · cases h
    refine ⟨_, rfl, ?_⟩
    simp only [RS.st, ex_rseat]
    exact c_run _ _ _
  · cases h
    refine ⟨_, rfl, ?_⟩
    simp only [RS.st, ex_rseat]
    exact b_run _ _ _
  · exact single_counts h

theorem go_run {n : Nat} {s s' : RS} (h : rrun n s = some s') : Counts s s' := by
  induction n generalizing s with
  | zero => cases h; exact ⟨0, rfl, Go.refl _⟩
  | succ n ih =>
    unfold rrun at h
    split at h
    · cases h
    · next e =>
      obtain ⟨u, hu, g⟩ := rstep_counts e
      obtain ⟨v, hv, g'⟩ := ih h
      exact ⟨u + v, by omega, g.trans g'⟩

/-- `n` moves of the map are at least `n` steps of the machine. -/
theorem alive {n : Nat} {s : S} (h : orbit next (.B, [0], []) n = some s) :
    ∃ t c, n ≤ t ∧ steps t init = some c ∧ Rel s c := by
  induction n generalizing s with
  | zero =>
    cases h
    obtain ⟨t, c, h, r⟩ := start_run
    exact ⟨t, c, Nat.zero_le _, h, r⟩
  | succ n ih =>
    simp only [orbit] at h
    cases e : orbit next (.B, [0], []) n with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e] at h
      obtain ⟨t, c, ht, hc, r⟩ := ih e
      have hs := step_rel s₁ c r
      rw [show next s₁ = some s from h] at hs
      obtain ⟨c', ⟨u, hu⟩, r'⟩ := hs
      exact ⟨t + (u + 1), c', by omega, steps_seq trans hc hu, r'⟩

/-- Does the run in blocks make `T` moves within `n` operations? -/
def reaches (n T : Nat) : Bool :=
  match rrun n first with
  | none => false
  | some s => decide (T ≤ s.t)

theorem steps_of_reaches {n T : Nat} (h : reaches n T = true) : ∃ t c, T ≤ t ∧ steps t init = some c := by
  unfold reaches at h
  split at h
  · cases h
  · next s e =>
    obtain ⟨u, hu, m, hm, g⟩ := go_run e
    obtain ⟨t, c, ht, hc, _⟩ := alive g
    have : T ≤ s.t := of_decide_eq_true h
    have : first.t = 0 := rfl
    exact ⟨t, c, by omega, hc⟩

/-- 4,000 operations, by the kernel alone. -/
theorem short_run : ∃ t c, 10 ^ 9 ≤ t ∧ steps t init = some c := steps_of_reaches (n := 4000) (by decide +kernel)

/-- 1.2 million operations, by `native_decide`. -/
theorem medium_run : ∃ t c, 10 ^ 100 ≤ t ∧ steps t init = some c := steps_of_reaches (n := 1200000) (by native_decide)

end H41716

#print axioms H41716.steps_of_reaches
#print axioms H41716.short_run
#print axioms H41716.medium_run
