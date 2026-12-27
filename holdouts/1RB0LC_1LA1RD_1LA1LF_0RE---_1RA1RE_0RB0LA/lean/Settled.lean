import QueueMap

/-!
# Which rows bring two walls together

A tape *shows* the tokens `S 0, S 1, ...` if these are the tokens the head finds there one after the other, whatever visits come
between, with every wall already standing on the tape taken into account (`Shows`; `n` bounds how far this is claimed).  A wall that is sent into the tape
changes what is shown in a simple way (`pass`): from the first token of each pair one goes over to the second, unless the first
is 0.  This holds as long as no pair `0 0` is followed by a 0 (`Clear`), which is a bad meeting.

* `Shows.cons`, `Shows.wall`, `Shows.front`: tokens, walls on the tape, and walls that are sent.
* `left_step`: **the left end is a walk.**  With the number `j` and the next token `z` it goes to `j + z - 1` and sends `j` walls at
  once.  So two walls leave together exactly when the number is 2 or more.  With `j = z = 0` it skips a token (`left_skip`).
* `two_walls`: **one round later.**  Two walls together at the right end write `3 1 0 0 0`, where one wall writes `0 0 0`.
* `three_stay`: the number 3 in front of `1 0 0 0 0` stays 3 for as long as tokens 1 follow, and no wall leaves.
-/

namespace H124153

open TM Piece

/-- The tokens that are seen, without end. -/
abbrev Seen := Nat → Nat

def onto (x : Nat) (S : Seen) : Seen
  | 0 => x
  | i + 1 => S i

def Seen.drop (k : Nat) (S : Seen) : Seen := fun i => S (i + k)

theorem split_two (S : Seen) : S = onto (S 0) (onto (S 1) (S.drop 2)) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- What a wall leaves behind when it runs over the places in pairs. -/
def pass (S : Seen) : Seen := fun i => if i % 2 = 0 then S i - 1 else if S (i - 1) = 0 then S i else S i + 1

/-- No bad meeting: no pair `0 0` is followed by a 0. -/
def Clear (S : Seen) : Prop := ∀ i, ¬(S (2 * i) = 0 ∧ S (2 * i + 1) = 0 ∧ S (2 * i + 2) = 0)

theorem pass_onto (x y : Nat) (T : Seen) :
    pass (onto x (onto y T)) = onto (x - 1) (onto (if x = 0 then y else y + 1) (pass T)) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 =>
    show (if (i + 2) % 2 = 0 then T i - 1 else if onto x (onto y T) (i + 1) = 0 then T i else T i + 1) = pass T i
    unfold pass
    by_cases h : i % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
      match i, h with
      | i + 1, _ => rfl

theorem clear_tail {x y : Nat} {T : Seen} (h : Clear (onto x (onto y T))) : Clear T := fun i => h (i + 1)

theorem clear_onto {x y : Nat} {T : Seen} (h : ¬(x = 0 ∧ y = 0 ∧ T 0 = 0)) (hT : Clear T) : Clear (onto x (onto y T))
  | 0 => h
  | i + 1 => hT i

/-- The tape `R` shows the tokens `S`, at least for `n` rounds of looking. -/
def Shows : Nat → Seen → Tape → Prop
  | 0, _, _ => True
  | n + 1, S, R => match S 0 with
    | 0 => ∃ Z, Reg R (S 1) Z ∧ Shows n (S.drop 2) Z
    | u + 1 => (∃ Z, (∀ m V, Fronts m Z V → Next (rep m wall R) (app (tk (u + 1)) (app (tk (S 1 + m)) V))) ∧ Shows n (S.drop 2) Z)
      ∧ (Clear S → ∃ F, Turn R F ∧ Shows n (pass S) F)

theorem Shows.less : ∀ {n : Nat} {S : Seen} {R : Tape}, Shows (n + 1) S R → Shows n S R
  | 0, _, _, _ => trivial
  | n + 1, S, R, h => by
    unfold Shows at h ⊢
    split at h
    · obtain ⟨Z, h1, h2⟩ := h
      exact ⟨Z, h1, h2.less⟩
    · obtain ⟨⟨Z, h1, h2⟩, h3⟩ := h
      refine ⟨⟨Z, h1, h2.less⟩, fun c => ?_⟩
      obtain ⟨F, h4, h5⟩ := h3 c
      exact ⟨F, h4, h5.less⟩

/-- **A wall that is sent into the tape.** -/
theorem Shows.front : ∀ {n : Nat} {S : Seen} {R : Tape}, Shows (n + 1) S R → Clear S → ∃ V, Front R V ∧ Shows n (pass S) V := by
  intro n
  induction n with
  | zero =>
    intro S R h c
    unfold Shows at h
    split at h
    · obtain ⟨Z, h1, _⟩ := h
      exact ⟨_, h1.front, trivial⟩
    · obtain ⟨F, h4, _⟩ := h.2 c
      exact ⟨F, h4.front, trivial⟩
  | succ n ih =>
    intro S R h c
    rw [split_two S] at h c ⊢
    generalize S 0 = x at h c ⊢
    generalize S 1 = y at h c ⊢
    generalize S.drop 2 = T at h c ⊢
    cases x with
    | succ u =>
      obtain ⟨F, h4, h5⟩ := h.2 c
      exact ⟨F, h4.front, h5⟩
    | zero =>
      obtain ⟨Z, h1, h2⟩ := h
      refine ⟨_, h1.front, ?_⟩
      rw [pass_onto]
      have c' := clear_tail c
      cases y with
      | succ w =>
        obtain ⟨V, h3, h4⟩ := ih (S := T) h2 c'
        exact ⟨V, reg_ahead w h3, h4⟩
      | zero =>
        have h2 : Shows (n + 1) T Z := h2
        unfold Shows at h2
        split at h2
        · rename_i e
          exact absurd ⟨rfl, rfl, e⟩ (c 0)
        · obtain ⟨F, h4, h5⟩ := h2.2 c'
          exact ⟨F, reg_ahead_zero h4, h5⟩

theorem rep_succ_right (m : Nat) (w : List Bool) (R : Tape) : rep m w (app w R) = rep (m + 1) w R := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (app w) ih

/-- **A wall that stands on the tape.** -/
theorem Shows.wall : ∀ {n x y : Nat} {T : Seen} {R : Tape}, Shows (n + 1) (onto x (onto y T)) R → Clear T →
    Shows n (onto x (onto (y + 1) (pass T))) (app wall R) := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro x y T R h c
    cases x with
    | zero =>
      obtain ⟨Z, h1, h2⟩ := h
      obtain ⟨V, h3, h4⟩ := Shows.front (S := T) h2 c
      exact ⟨V, reg_wall h1 h3, h4⟩
    | succ u =>
      obtain ⟨⟨Z, h1, h2⟩, h3⟩ := h
      obtain ⟨Z', h4, h5⟩ := Shows.front (S := T) h2 c
      refine ⟨⟨Z', fun m V hV => ?_, h5⟩, fun c' => ?_⟩
      · rw [rep_succ_right]
        have := h1 (m + 1) V (.succ h4 hV)
        rwa [show onto (u + 1) (onto y T) 1 + (m + 1) = onto (u + 1) (onto (y + 1) (pass T)) 1 + m from by
          show y + (m + 1) = y + 1 + m; omega] at this
      · obtain ⟨F, h6, h7⟩ := h3 (clear_onto (by simp) c)
        rw [pass_onto] at h7
        refine ⟨_, turn_wall h6, ?_⟩
        rw [pass_onto]
        exact ih h7 (clear_tail c')

mutual
/-- **A token in front.** -/
theorem Shows.cons : ∀ (n x : Nat) {S : Seen} {R : Tape}, Shows n S R → Shows n (onto x S) (app (tk x) R)
  | 0, _, _, _, _ => trivial
  | n + 1, 0, S, R, h => by
    obtain ⟨Z, h1, h2⟩ := Shows.next n h
    exact ⟨Z, reg_token h1, h2⟩
  | n + 1, u + 1, S, R, h => by
    obtain ⟨Z, h1, h2⟩ := Shows.next n h
    refine ⟨⟨Z, fun m V hV => next_token m (u + 1) (S 0) h1 hV, h2⟩, fun c => ?_⟩
    refine ⟨_, turn_take (app (tk u) R), ?_⟩
    have h3 := Shows.cons (n + 1) u h
    have e : S = onto (S 0) (S.drop 1) := by funext i; cases i <;> rfl
    rw [e] at h3 c ⊢
    rw [pass_onto]
    exact Shows.wall h3 (clear_tail c)

/-- **A visit** finds the first token. -/
theorem Shows.next : ∀ (n : Nat) {S : Seen} {R : Tape}, Shows (n + 1) S R →
    ∃ Z, Next R (app (tk (S 0)) Z) ∧ Shows n (S.drop 1) Z := by
  intro n S R h
  have e : S.drop 1 = onto (S 1) (S.drop 2) := by funext i; cases i <;> rfl
  unfold Shows at h
  split at h <;> rename_i e0
  · obtain ⟨Z, h1, h2⟩ := h
    refine ⟨_, by rw [e0]; exact next_reg h1, ?_⟩
    rw [e]
    exact Shows.cons n _ h2
  · obtain ⟨⟨Z, h1, h2⟩, _⟩ := h
    refine ⟨_, by rw [e0]; exact h1 0 Z (.zero Z), ?_⟩
    rw [e]
    exact Shows.cons n _ h2
end

/-! ## The left end is a walk -/

/-- `j` walls sent one after the other. -/
def passes : Nat → Seen → Seen
  | 0, S => S
  | j + 1, S => passes j (pass S)

/-- None of `j` walls has a bad meeting. -/
def Clears : Nat → Seen → Prop
  | 0, _ => True
  | j + 1, S => Clear S ∧ Clears j (pass S)

theorem Shows.fronts {n : Nat} : ∀ (j : Nat) {S : Seen} {Z : Tape}, Shows (n + j) S Z → Clears j S →
    ∃ V, Fronts j Z V ∧ Shows n (passes j S) V
  | 0, _, Z, h, _ => ⟨Z, .zero Z, h⟩
  | j + 1, _, _, h, c => by
    obtain ⟨V, h1, h2⟩ := Shows.front (n := n + j) h c.1
    obtain ⟨W, h3, h4⟩ := Shows.fronts j h2 c.2
    exact ⟨W, .succ h1 h3, h4⟩

/-- From `none` the next token becomes the number. -/
theorem left_eats_next {n : Nat} {S : Seen} {R : Tape} (h : Shows (n + 1) S R) :
    ∃ k Z, steps (k + 1) (conf none R) = some (conf (some (S 0)) Z) ∧ Shows n (S.drop 1) Z := by
  obtain ⟨Z, h1, h2⟩ := h.next
  obtain ⟨k, hk⟩ := move_none h1
  exact ⟨k, Z, hk, h2⟩

/-- **One step of the walk.**  From the number `j` and the next token `z` to `j + z - 1`; `j` walls leave together. -/
theorem left_step {n j x : Nat} {S : Seen} {R : Tape} (h : Shows (n + 2 + j + 1) S R) (c : Clears j (S.drop 1)) (e : S 0 + j = x + 1) :
    ∃ k Z, steps (k + 1) (conf (some j) R) = some (conf (some x) Z) ∧ Shows n (passes j (S.drop 1)) Z := by
  obtain ⟨Z, h1, h2⟩ := h.next
  obtain ⟨V, h3, h4⟩ := h2.fronts j c
  obtain ⟨k1, hk1⟩ := move_some h1 h3
  rw [e] at hk1
  obtain ⟨Z1, h5, h6⟩ := (Shows.cons _ 0 (Shows.cons _ x h4)).next
  obtain ⟨k2, hk2⟩ := move_some h5 (.zero Z1)
  obtain ⟨k3, Z2, hk3, h7⟩ := left_eats_next h6
  have e1 : app (tT [0, x]) V = app (tk 0) (app (tk x) V) := by simp only [tT, List.append_nil, ← app_app]
  rw [← e1] at hk2
  exact ⟨k1 + k2 + k3 + 2, Z2, steps_congr trans (by omega) (steps_seq trans (steps_seq trans hk1 hk2) hk3), h7⟩

/-- The number 0 and a token 0: the next token becomes the number. -/
theorem left_skip {n : Nat} {S : Seen} {R : Tape} (h : Shows (n + 2) S R) (e : S 0 = 0) :
    ∃ k Z, steps (k + 1) (conf (some 0) R) = some (conf (some (S 1)) Z) ∧ Shows n (S.drop 2) Z := by
  obtain ⟨Z, h1, h2⟩ := h.next
  obtain ⟨k1, hk1⟩ := move_some h1 (.zero Z)
  rw [e] at hk1
  obtain ⟨k2, Z2, hk2, h3⟩ := left_eats_next h2
  exact ⟨k1 + k2 + 1, Z2, steps_congr trans (by omega) (steps_seq trans hk1 hk2), h3⟩

/-! ## Two walls together at the right end -/

/-- Both walls in front of the tokens 1 that the right end has made. -/
def couple (k : Nat) : Tape := ahead 2 (app wall (app (tk 0) (ones k)))

theorem front_ones (k : Nat) : Front (ones (k + 1)) (app wall (app (tk 0) (ones k))) := by
  rw [ones_succ]
  exact (turn_take (app (tk 0) (ones k))).front

theorem couple_step (k : Nat) : Next (couple (k + 1)) (app (tT [0, 2]) (couple k)) :=
  row_empty 1 [] 1 1 (by rw [← ones_succ]; exact next_ones (k + 1)) (.succ (front_ones k) (.zero _))

/-- What two walls together leave of `k` pairs of tokens at the end. -/
def written : Nat → List Nat
  | 0 => [3, 1, 0, 0, 0, 1]
  | k + 1 => 0 :: 2 :: written k

theorem couple_end : Nexts 7 (couple 0) (app (tT (written 2)) E) := by
  have h : visitsRow 1000 7 ([N 2, U, tok 0, tok 0], []) = some ((written 2 ++ [0]).map tok, []) := by decide +kernel
  exact whole_visits 7 h

theorem couple_run (k : Nat) : Nexts (k + 7) (couple k) (app (tT (written (k + 2))) E) := by
  induction k with
  | zero => exact couple_end
  | succ k ih => exact .succ (couple_step k) (nexts_behind [0, 2] _ ih)

/-- **Two walls together, one round later.**  They arrive at the right end behind `x y` and `k + 1` tokens 1. -/
theorem two_walls (x y k : Nat) : Nexts (k + 8) (app wall (app wall (app (tT [x, y]) (ones (k + 1)))))
    (app (tT (x :: (y + 2) :: written (k + 2))) E) := by
  have h : Next (app (tk y) (ones (k + 1))) (app (tk y) (ones (k + 2))) := by
    have := next_tokens [y] (next_ones (k + 1))
    rwa [show tT [y] = tk y from List.append_nil _] at this
  have f : Front (app wall (app (tk 0) (ones (k + 1)))) (couple k) :=
    front_empty 1 1 (by rw [← ones_succ]; exact next_ones (k + 1)) (.succ (front_ones k) (.zero _))
  have s := trip_walls 1 x y h (.succ (front_ones (k + 1)) (.succ f (.zero _)))
  have s : Next (app wall (app wall (app (tT [x, y]) (ones (k + 1))))) (app (tT [x, y + 2]) (couple k)) := by
    simp only [tT, List.append_nil, ← app_app]
    exact s
  exact .succ s (nexts_behind [x, y + 2] _ (couple_run k))

/-! ## Three walls that stay -/

/-- **The number 3 stays** in front of `1 0 0 0 0`: the walls it sends have a bad meeting there and none leaves.  Each round eats one token 1,
and the rest gets three visits. -/
theorem three_stay {Y : Nat → Tape} (hY : ∀ i, Next (Y i) (Y (i + 1))) :
    ∃ k, steps (k + 1) (conf (some 3) (app (tT [1, 0, 0, 0, 0, 1]) (Y 0))) = some (conf (some 3) (app (tT [1, 0, 0, 0, 0]) (Y 3))) := by
  have hX := unknown_sound hY
  have visit : ∀ {R R' : Row} {i j : Nat}, trip (unknown Y) 100 R i = some (R', j) → Next (R.on (Y i)) (R'.on (Y j)) := trip_sound hX
  have a1 := visit (R := [tok 1, tok 0, tok 0, tok 0, tok 0, tok 1]) (R' := [tok 1, tok 0, tok 0, tok 0, tok 0, tok 1]) (i := 0) (j := 1) rfl
  have f : Fronts 3 _ _ := frontsOf_sound hX (sound hX 100).1 3 [tok 0, tok 0, tok 0, tok 0, tok 1] 1 ([N 0, N 0, tok 1], 3) rfl
  obtain ⟨k1, h1⟩ := move_some (j := 3) a1 f
  have a2 := visit (R := [tok 0, tok 3, N 0, N 0, tok 1]) (R' := [tok 0, tok 3, tok 1, H, tok 0]) (i := 3) (j := 3) rfl
  obtain ⟨k2, h2⟩ := move_some a2 (.zero _)
  have a3 := visit (R := [tok 3, tok 1, H, tok 0]) (R' := [tok 3, tok 1, tok 0, tok 0, tok 0, tok 0]) (i := 3) (j := 3) rfl
  obtain ⟨k3, h3⟩ := move_none a3
  exact ⟨k1 + k2 + k3 + 2, steps_congr trans (by omega) (steps_seq trans (steps_seq trans h1 h2) h3)⟩

/-- The same for a whole gap of `m` tokens 1. -/
theorem three_stay_long (m : Nat) : ∀ {Y : Nat → Tape}, (∀ i, Next (Y i) (Y (i + 1))) →
    ∃ k, steps (k + m) (conf (some 3) (app (tT [1, 0, 0, 0, 0]) (app (tT (List.replicate m 1)) (Y 0))))
      = some (conf (some 3) (app (tT [1, 0, 0, 0, 0]) (Y (3 * m)))) := by
  induction m with
  | zero => intro Y _; exact ⟨0, rfl⟩
  | succ m ih =>
    intro Y hY
    obtain ⟨k1, h1⟩ := three_stay (Y := fun i => app (tT (List.replicate m 1)) (Y i)) fun i => next_tokens _ (hY i)
    obtain ⟨k2, h2⟩ := ih (Y := fun i => Y (i + 3)) fun i => by
      have := hY (i + 3)
      rwa [show i + 3 + 1 = i + 1 + 3 by omega] at this
    have e : app (tT [1, 0, 0, 0, 0]) (app (tT (List.replicate (m + 1) 1)) (Y 0))
        = app (tT [1, 0, 0, 0, 0, 1]) (app (tT (List.replicate m 1)) (Y 0)) := by
      rw [app_app, app_app]; rfl
    rw [← e] at h1
    exact ⟨k1 + k2, steps_congr trans (by omega) (steps_seq trans h1 h2)⟩

#print axioms left_step
#print axioms left_skip
#print axioms two_walls
#print axioms three_stay_long

end H124153
