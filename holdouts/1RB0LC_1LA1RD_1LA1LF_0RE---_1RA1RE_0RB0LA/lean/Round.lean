import Settled

/-!
# One whole round

`Settled.lean` says what the left end does with the tokens a tape shows.  Here the right end is included, so that nothing is left open: a word
of tokens, then `k` tokens 1, then the end `E` where the head makes one more token 1 at each visit.

`Ends n L S R`: the tape `R` shows the tokens `S`, and `L` of them are there; the others are still to be made.  A wall that is sent in runs over
the `L` tokens and over the `L` that are made on its way, and then it writes `0 0 0` (`passEnd`).  `ClearEnd L S`: it has no bad meeting.

* `ends_row`: every row of tokens in front of `1^k E`.
* `Walk.step`: the walk as a program on the number, the count of tokens there and the tokens; **`walk_sound`: the machine does the same**, whole rounds included.
* `two_meet`: two walls that are sent together always end in a bad meeting.
-/

namespace H124153

open TM Piece

def allOnes : Seen := fun _ => 1

/-- What a wall leaves when `L` tokens are there: it runs over `2 L` places and then writes `0 0 0`. -/
def passEnd : Nat → Seen → Seen
  | 0, _ => onto 0 (onto 0 (onto 0 allOnes))
  | L + 1, S => onto (S 0 - 1) (onto (if S 0 = 0 then S 1 else S 1 + 1) (passEnd L (S.drop 2)))

/-- No pair `0 0` is followed by a 0, and the last place in front of the end is not 0. -/
def ClearEnd : Nat → Seen → Prop
  | 0, _ => False
  | L + 1, S => ¬(S 0 = 0 ∧ S 1 = 0 ∧ S 2 = 0) ∧ (S 1 ≠ 0 ∧ L = 0 ∨ ClearEnd L (S.drop 2))

instance : ∀ L S, Decidable (ClearEnd L S)
  | 0, _ => inferInstanceAs (Decidable False)
  | L + 1, S =>
    have := instDecidableClearEnd L (S.drop 2)
    inferInstanceAs (Decidable (_ ∧ _))

/-- The end while it still makes the `0 0 0` of the last wall. -/
def young : Nat → Tape
  | 0 => app [false, true, false, true, false, true, false, false, true] blank
  | _ => ahead 0 blank

/-- The end itself, and what it shows. -/
def AtEnd (S : Seen) (R : Tape) : Prop :=
  R = E ∧ S = allOnes ∨ R = young 0 ∧ S = allOnes ∨ R = young 1 ∧ S = onto 0 allOnes

/-- The tape `R` shows the tokens `S`, and `L` of them are there. -/
def Ends : Nat → Nat → Seen → Tape → Prop
  | 0, _, _, _ => True
  | _ + 1, 0, S, R => AtEnd S R
  | n + 1, L + 1, S, R => match S 0 with
    | 0 => ∃ Z, Reg R (S 1) Z ∧ Ends n L (S.drop 2) Z ∧ (S 1 ≠ 0 ∧ L = 0 → Z = E)
    | u + 1 => (∃ Z, (∀ m V, Fronts m Z V → Next (rep m wall R) (app (tk (u + 1)) (app (tk (S 1 + m)) V))) ∧ Ends n L (S.drop 2) Z ∧
        (S 1 ≠ 0 ∧ L = 0 → Z = E))
      ∧ (ClearEnd (L + 1) S → ∃ F, Turn R F ∧ Ends n (L + 2) (passEnd (L + 1) S) F)

/-! ## The end -/

theorem young_visit : Next (young 1) (app (tk 0) (young 0)) :=
  isVisit_sound (S := [false, true, false, false]) (S' := tk 0 ++ [false, true, false, true, false, true, false, false, true]) (by decide +kernel)

theorem young_last : Next (young 0) (app (tk 1) E) :=
  isVisit_sound (S := [false, true, false, true, false, true, false, false, true]) (S' := tT [1, 0]) (by decide +kernel)

theorem AtEnd.visit {S : Seen} {R : Tape} (h : AtEnd S R) :
    ∃ Z, Next R (app (tk (S 0)) Z) ∧ AtEnd (S.drop 1) Z ∧ (S 0 ≠ 0 → Z = E) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨E, next_end, .inl ⟨rfl, rfl⟩, fun _ => rfl⟩
  · exact ⟨E, young_last, .inl ⟨rfl, rfl⟩, fun _ => rfl⟩
  · exact ⟨young 0, young_visit, .inr (.inl ⟨rfl, rfl⟩), fun h => absurd rfl h⟩

/-- A wall meets the end. -/
theorem front_at_end (n : Nat) (S : Seen) : ∃ V, Front E V ∧ Ends n 1 (passEnd 0 S) V := by
  refine ⟨mirrored 0 blank, front_end, ?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      refine ⟨young 1, reg_mirrored 0 blank, ?_, fun h => absurd rfl h.1⟩
      cases n with
      | zero => trivial
      | succ n => exact .inr (.inr ⟨rfl, rfl⟩)

/-! ## The rest as in `Settled.lean` -/

theorem Ends.less : ∀ {n L : Nat} {S : Seen} {R : Tape}, Ends (n + 1) L S R → Ends n L S R
  | 0, _, _, _, _ => trivial
  | n + 1, 0, _, _, h => h
  | n + 1, L + 1, S, R, h => by
    unfold Ends at h ⊢
    split at h
    · obtain ⟨Z, h1, h2, h3⟩ := h
      exact ⟨Z, h1, h2.less, h3⟩
    · obtain ⟨⟨Z, h1, h2, h3⟩, h4⟩ := h
      refine ⟨⟨Z, h1, h2.less, h3⟩, fun c => ?_⟩
      obtain ⟨F, h5, h6⟩ := h4 c
      exact ⟨F, h5, h6.less⟩

/-- A wall can run on into `Z`, which shows `T`. -/
def Open (L : Nat) (T : Seen) (Z : Tape) : Prop := L = 0 ∧ Z = E ∨ ClearEnd L T

theorem open_of {L : Nat} {S : Seen} {Z : Tape} (c : ClearEnd (L + 1) S) (h : S 1 ≠ 0 ∧ L = 0 → Z = E) : Open L (S.drop 2) Z :=
  c.2.imp (fun h' => ⟨h'.2, h h'⟩) id

/-- **A wall that is sent into the tape.** -/
theorem Ends.front : ∀ {n L : Nat} {S : Seen} {R : Tape}, Ends (n + 1) L S R → Open L S R →
    ∃ V, Front R V ∧ Ends n (L + 1) (passEnd L S) V := by
  intro n
  induction n with
  | zero =>
    intro L S R h c
    cases L with
    | zero =>
      rcases c with ⟨_, rfl⟩ | c
      · exact front_at_end 0 S
      · exact c.elim
    | succ L =>
      have c : ClearEnd (L + 1) S := c.resolve_left fun h => absurd h.1 (by omega)
      unfold Ends at h
      split at h
      · obtain ⟨Z, h1, _⟩ := h
        exact ⟨_, h1.front, trivial⟩
      · obtain ⟨F, h4, _⟩ := h.2 c
        exact ⟨F, h4.front, trivial⟩
  | succ n ih =>
    intro L S R h c
    cases L with
    | zero =>
      rcases c with ⟨_, rfl⟩ | c
      · exact front_at_end _ S
      · exact c.elim
    | succ L =>
      have c : ClearEnd (L + 1) S := c.resolve_left fun h => absurd h.1 (by omega)
      rw [split_two S] at h c ⊢
      generalize S 0 = x at h c ⊢
      generalize S 1 = y at h c ⊢
      generalize S.drop 2 = T at h c ⊢
      cases x with
      | succ u =>
        obtain ⟨F, h4, h5⟩ := h.2 c
        exact ⟨F, h4.front, h5⟩
      | zero =>
        obtain ⟨Z, h1, h2, h0⟩ := h
        have o : Open L T Z := open_of c h0
        refine ⟨_, h1.front, ?_⟩
        cases y with
        | succ w =>
          obtain ⟨V, h3, h4⟩ := ih (S := T) h2 o
          exact ⟨V, reg_ahead w h3, h4, fun h => absurd h.2 (by omega)⟩
        | zero =>
          have c2 : ClearEnd L T := c.2.resolve_left fun h => h.1 rfl
          cases L with
          | zero => exact c2.elim
          | succ L =>
            have h2 : Ends (n + 1) (L + 1) T Z := h2
            unfold Ends at h2
            split at h2
            · rename_i e
              exact absurd ⟨rfl, rfl, e⟩ c.1
            · obtain ⟨F, h4, h5⟩ := h2.2 c2
              exact ⟨F, reg_ahead_zero h4, h5, fun h => absurd h.2 (by omega)⟩

/-- **A wall that stands on the tape.** -/
theorem Ends.wall : ∀ {n L x y : Nat} {T : Seen} {R : Tape}, Ends (n + 1) (L + 1) (onto x (onto y T)) R → (y ≠ 0 ∧ L = 0 ∨ ClearEnd L T) →
    Ends n (L + 2) (onto x (onto (y + 1) (passEnd L T))) (app wall R) := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro L x y T R h c
    have o : ∀ {Z : Tape}, (y ≠ 0 ∧ L = 0 → Z = E) → Open L T Z := fun h => c.imp (fun h' => ⟨h'.2, h h'⟩) id
    cases x with
    | zero =>
      obtain ⟨Z, h1, h2, h0⟩ := h
      obtain ⟨V, h3, h4⟩ := Ends.front (S := T) h2 (o h0)
      exact ⟨V, reg_wall h1 h3, h4, fun h => absurd h.2 (by omega)⟩
    | succ u =>
      obtain ⟨⟨Z, h1, h2, h0⟩, h3⟩ := h
      obtain ⟨Z', h4, h5⟩ := Ends.front (S := T) h2 (o h0)
      refine ⟨⟨Z', fun m V hV => ?_, h5, fun h => absurd h.2 (by omega)⟩, fun c' => ?_⟩
      · rw [rep_succ_right]
        have := h1 (m + 1) V (.succ h4 hV)
        rwa [show onto (u + 1) (onto y T) 1 + (m + 1) = onto (u + 1) (onto (y + 1) (passEnd L T)) 1 + m from by
          show y + (m + 1) = y + 1 + m; omega] at this
      · obtain ⟨F, h6, h7⟩ := h3 ⟨by simp [onto], c⟩
        refine ⟨_, turn_wall h6, ?_⟩
        exact ih (L := L + 1) (T := passEnd L T) h7 (.inr (c'.2.resolve_left fun h => absurd h.2 (by omega)))

mutual
/-- **A token in front.** -/
theorem Ends.cons : ∀ (n L x : Nat) {S : Seen} {R : Tape}, Ends n L S R → Ends n (L + 1) (onto x S) (app (tk x) R)
  | 0, _, _, _, _, _ => trivial
  | n + 1, L, 0, S, R, h => by
    obtain ⟨Z, h1, h2, h3⟩ := Ends.next n L h
    exact ⟨Z, reg_token h1, h2, h3⟩
  | n + 1, L, u + 1, S, R, h => by
    obtain ⟨Z, h1, h2, h3⟩ := Ends.next n L h
    refine ⟨⟨Z, fun m V hV => next_token m (u + 1) (S 0) h1 hV, h2, h3⟩, fun c => ?_⟩
    refine ⟨_, turn_take (app (tk u) R), ?_⟩
    have h4 := Ends.cons (n + 1) L u h
    have e : S = onto (S 0) (S.drop 1) := by funext i; cases i <;> rfl
    rw [e] at h4 c ⊢
    exact Ends.wall h4 c.2

/-- **A visit** finds the first token, and one more is made. -/
theorem Ends.next : ∀ (n L : Nat) {S : Seen} {R : Tape}, Ends (n + 1) L S R →
    ∃ Z, Next R (app (tk (S 0)) Z) ∧ Ends n L (S.drop 1) Z ∧ (S 0 ≠ 0 ∧ L = 0 → Z = E)
  | n, 0, S, R, h => by
    obtain ⟨Z, h1, h2, h3⟩ := AtEnd.visit h
    refine ⟨Z, h1, ?_, fun h => h3 h.1⟩
    cases n with
    | zero => trivial
    | succ n => exact h2
  | n, L + 1, S, R, h => by
    have e : S.drop 1 = onto (S 1) (S.drop 2) := by funext i; cases i <;> rfl
    unfold Ends at h
    split at h <;> rename_i e0
    · obtain ⟨Z, h1, h2, _⟩ := h
      refine ⟨_, by rw [e0]; exact next_reg h1, ?_, fun h => absurd h.2 (by omega)⟩
      rw [e]
      exact Ends.cons n L _ h2
    · obtain ⟨⟨Z, h1, h2, _⟩, _⟩ := h
      refine ⟨_, by rw [e0]; exact h1 0 Z (.zero Z), ?_, fun h => absurd h.2 (by omega)⟩
      rw [e]
      exact Ends.cons n L _ h2
end

/-! ## Rows of tokens -/

/-- The tokens of a list, and then 1 for ever. -/
def seen : List Nat → Seen
  | [] => allOnes
  | x :: l => onto x (seen l)

theorem ends_row (n : Nat) : ∀ l : List Nat, Ends n l.length (seen l) (app (tT l) E)
  | [] => by
    cases n with
    | zero => trivial
    | succ n => exact .inl ⟨rfl, rfl⟩
  | x :: l => by
    have := Ends.cons n l.length x (ends_row n l)
    rwa [app_app] at this

/-- `passEnd` on lists. -/
def passList : Nat → List Nat → List Nat
  | 0, _ => [0, 0, 0]
  | L + 1, x :: y :: l => (x - 1) :: (if x = 0 then y else y + 1) :: passList L l
  | L + 1, [x] => (x - 1) :: (if x = 0 then 1 else 2) :: passList L []
  | L + 1, [] => 0 :: 2 :: passList L []

theorem seen_pass : ∀ (L : Nat) (l : List Nat), passEnd L (seen l) = seen (passList L l)
  | 0, _ => rfl
  | L + 1, x :: y :: l => congrArg (fun S => onto (x - 1) (onto (if x = 0 then y else y + 1) S)) (seen_pass L l)
  | L + 1, [x] => congrArg (fun S => onto (x - 1) (onto (if x = 0 then 1 else 2) S)) (seen_pass L [])
  | L + 1, [] => congrArg (fun S => onto 0 (onto 2 S)) (seen_pass L [])

def clearList : Nat → List Nat → Bool
  | 0, _ => false
  | L + 1, l => !(seen l 0 == 0 && seen l 1 == 0 && seen l 2 == 0) && ((seen l 1 != 0 && L == 0) || clearList L (l.drop 2))

theorem seen_drop : ∀ l : List Nat, (seen l).drop 2 = seen (l.drop 2)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem clear_list : ∀ {L : Nat} {l : List Nat}, clearList L l = true → ClearEnd L (seen l)
  | 0, _, h => by cases h
  | L + 1, l, h => by
    simp only [clearList, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at h
    refine ⟨fun h' => ?_, ?_⟩
    · rcases h.1 with (h | h) | h
      · exact h h'.1
      · exact h h'.2.1
      · exact h h'.2.2
    · exact h.2.imp id fun h => by rw [seen_drop]; exact clear_list h

/-! ## The walk with the right end -/

/-- `j` walls sent together; `none` if one of them has a bad meeting. -/
def send : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, l => some l
  | j + 1, L, l => if clearList L l then send j (L + 1) (passList L l) else none

theorem send_sound {n : Nat} : ∀ (j : Nat) {L : Nat} {l l' : List Nat} {Z : Tape}, send j L l = some l' → Ends (n + j) L (seen l) Z →
    ∃ V, Fronts j Z V ∧ Ends n (L + j) (seen l') V
  | 0, _, _, _, Z, h, hZ => by cases h; exact ⟨Z, .zero Z, hZ⟩
  | j + 1, L, l, l', Z, h, hZ => by
    unfold send at h
    split at h
    · rename_i c
      obtain ⟨V, h1, h2⟩ := Ends.front (n := n + j) hZ (.inr (clear_list c))
      rw [seen_pass] at h2
      obtain ⟨W, h3, h4⟩ := send_sound j h h2
      exact ⟨W, .succ h1 h3, by rwa [show L + 1 + j = L + (j + 1) by omega] at h4⟩
    · cases h

/-- The number at the left end, how many tokens are there, and the tokens; behind the list all are 1. -/
structure Walk where
  number : Nat
  there : Nat
  tokens : List Nat
  deriving DecidableEq, Repr

/-- One step: the left end takes one token, or two if the number and the token are 0. -/
def Walk.step (w : Walk) : Option Walk :=
  match (seen w.tokens 0) + w.number with
  | 0 => some ⟨seen w.tokens 1, w.there, w.tokens.drop 2⟩
  | x + 1 => (send w.number w.there (w.tokens.drop 1)).map fun l => ⟨x, w.there + w.number + 2, l⟩

def Walk.steps : Nat → Walk → Option Walk
  | 0, w => some w
  | k + 1, w => w.step.bind (Walk.steps k)

theorem seen_drop_one : ∀ l : List Nat, (seen l).drop 1 = seen (l.drop 1)
  | [] => rfl
  | _ :: _ => rfl

/-- The machine stands at `w`, for as far as `n` says. -/
def At (n : Nat) (w : Walk) (c : Config) : Prop := ∃ R, c = conf (some w.number) R ∧ Ends n w.there (seen w.tokens) R

theorem step_sound {w w' : Walk} (h : w.step = some w') : ∃ b, ∀ n c, At (n + b) w c → ∃ k c', steps (k + 1) c = some c' ∧ At n w' c' := by
  obtain ⟨j, L, l⟩ := w
  refine ⟨j + 3, ?_⟩
  rintro n _ ⟨R, rfl, hR⟩
  obtain ⟨Z, h1, h2, _⟩ := Ends.next (n + j + 2) L hR
  unfold Walk.step at h
  dsimp only at h h1 h2 ⊢
  split at h <;> rename_i e
  · cases h
    obtain ⟨e1, rfl⟩ : seen l 0 = 0 ∧ j = 0 := by omega
    obtain ⟨k1, hk1⟩ := move_some h1 (.zero Z)
    rw [e1] at hk1
    obtain ⟨Z2, h3, h4, _⟩ := Ends.next (n + 1) L h2
    obtain ⟨k2, hk2⟩ := move_none h3
    refine ⟨k1 + k2 + 1, _, steps_congr trans (by omega) (steps_seq trans hk1 hk2), Z2, rfl, ?_⟩
    have := h4.less
    rwa [show ((seen l).drop 1).drop 1 = (seen l).drop 2 from rfl, seen_drop] at this
  · obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    rw [seen_drop_one] at h2
    obtain ⟨V, h3, h4⟩ := send_sound (n := n + 2) j hl (by rwa [show n + 2 + j = n + j + 2 by omega])
    obtain ⟨k1, hk1⟩ := move_some h1 h3
    rw [e] at hk1
    obtain ⟨Z1, h5, h6, _⟩ := Ends.next (n + 1) _ (Ends.cons _ _ 0 (Ends.cons _ _ _ h4))
    obtain ⟨k2, hk2⟩ := move_some h5 (.zero Z1)
    obtain ⟨Z2, h7, h8, _⟩ := Ends.next n _ h6
    obtain ⟨k3, hk3⟩ := move_none h7
    have e1 : ∀ x, app (tT [0, x]) V = app (tk 0) (app (tk x) V) := fun x => by simp only [tT, List.append_nil, ← app_app]
    rw [← e1] at hk2
    exact ⟨k1 + k2 + k3 + 2, _, steps_congr trans (by omega) (steps_seq trans (steps_seq trans hk1 hk2) hk3), Z2, rfl, h8⟩

/-- **The machine follows the walk**, for any number of steps and so for whole rounds. -/
theorem walk_sound : ∀ (k : Nat) {w w' : Walk}, w.steps k = some w' →
    ∃ b, ∀ n c, At (n + b) w c → ∃ m c', steps (m + k) c = some c' ∧ At n w' c'
  | 0, w, w', h => by cases h; exact ⟨0, fun n c hc => ⟨0, c, rfl, hc⟩⟩
  | k + 1, w, w', h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, h1⟩ := step_sound hv
    obtain ⟨b2, h2⟩ := walk_sound k h
    refine ⟨b2 + b1, fun n c hc => ?_⟩
    obtain ⟨m1, c1, s1, a1⟩ := h1 (n + b2) c (by rwa [Nat.add_assoc])
    obtain ⟨m2, c2, s2, a2⟩ := h2 n c1 a1
    exact ⟨m1 + m2, c2, steps_congr trans (by omega) (steps_seq trans s1 s2), a2⟩

/-- A word of tokens in front of the end, with the number `j` at the left end. -/
def start (j : Nat) (l : List Nat) : Walk := ⟨j, l.length, l⟩

/-- **If the walk never has a bad meeting, the machine never halts.** -/
theorem walk_forever {j : Nat} {l : List Nat} (h : ∀ k, ((start j l).steps k).isSome) :
    ¬ Halts trans (conf (some j) (app (tT l) E)) := by
  apply not_halts_of_forall
  intro k
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h k)
  obtain ⟨b, hb⟩ := walk_sound k hw
  obtain ⟨m, c, hm, _⟩ := hb 0 _ ⟨_, rfl, ends_row (0 + b) l⟩
  exact steps_le trans (steps_congr trans (Nat.add_comm m k) hm)

/-! ## Two walls together -/

theorem never_two : ∀ (L : Nat) (S : Seen), ¬ClearEnd (L + 1) (passEnd L S)
  | 0, _, h => h.1 ⟨rfl, rfl, rfl⟩
  | L + 1, S, h => h.2.elim (fun h => absurd h.2 (by omega)) (never_two L (S.drop 2))

/-- **Two walls that are sent together always end in a bad meeting**: the second one meets the `0 0 0` of the first.  So a walk without
bad meetings has only the numbers 0 and 1, but for the last one. -/
theorem two_meet {w : Walk} (h : 2 ≤ w.number) : w.step = none := by
  obtain ⟨j, L, l⟩ := w
  match j, h with
  | j + 2, _ =>
    have c : clearList (L + 1) (passList L (l.drop 1)) = false := by
      cases e : clearList (L + 1) (passList L (l.drop 1)) with
      | false => rfl
      | true =>
        have := clear_list e
        rw [← seen_pass] at this
        exact absurd this (never_two _ _)
    have s : send (j + 2) L (l.drop 1) = none := by
      unfold send
      split
      · unfold send
        rw [c]; rfl
      · rfl
    unfold Walk.step
    dsimp only
    rw [s]; rfl

/-- 150 steps, and so more than one round, of the smallest walk with walls that was found to go on. -/
example : ((start 1 [1, 0]).steps 150).isSome = true := by decide +kernel

#print axioms walk_sound
#print axioms walk_forever
#print axioms two_meet

end H124153
