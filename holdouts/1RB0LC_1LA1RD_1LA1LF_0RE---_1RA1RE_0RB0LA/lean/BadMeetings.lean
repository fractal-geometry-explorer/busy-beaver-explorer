import Meetings

/-!
# The bad meetings: three empty tokens in a row

The one case that `Good` leaves out is `ahead 0` in front of an empty token.  The token after it decides:

* `crash_zero`, `mirror`: with a third empty token the wall is ahead again two visits later, in front of the token after
  those three, and the rest has had one visit instead of two: it falls back by one visit.
* `crash_one`: with a token `t_5` there are two walls afterwards, both ahead, one right behind the other.
* `rounds_sound`: a check by computation for a given word: `rounds` runs the machine on the word alone; each time the head
  leaves it on the right the unknown rest gets a visit.  So its result holds for every rest.
-/

namespace H124153

open TM

/-- The wall between the two visits of a crash. -/
def mirrored (w : Nat) (X : Tape) : Tape := app [false, true, false, true, true, false, true, false] (rep (3 * w) [true, false] X)

theorem visit_token (w : Nat) {X Q : Tape} (h : Visit X Q) :
    Visit (app (tT [w]) X) (app [true, false] (rep (3 * w) [true, false] (app [false, true, false] Q))) := by
  obtain ⟨n, h⟩ := h
  refine ⟨rcost [w] + n + lcost [w], fun L => ?_⟩
  have e : app (tW [w]) Q = app [true, false] (rep (3 * w) [true, false] (app [false, true, false] Q)) := by
    simp only [tW, wk, List.append_nil, ← app_app, app_pw']; rfl
  rw [← e]
  exact steps_seq trans (steps_seq trans (rsweep [w] L X) (h _)) (lsweep [w] L Q)

theorem crash_zero (w : Nat) {X X' : Tape} (h : Next X X') :
    Next (ahead 0 (app (tT [0, 0, w]) X)) (app (tT [1]) (mirrored w X')) := by
  obtain ⟨Q, h, rfl⟩ := h
  obtain ⟨n, h⟩ := visit_token w h
  refine ⟨app [true, false, true, false, true, false, true, false, false, true, false, true, true, false, true, false]
    (rep (3 * w) [true, false] (app [false, true, false] Q)), ⟨14 + n + 58, fun L => ?_⟩, rfl⟩
  have s : steps 14 ⟨app [true, true, false] L, ahead 0 (app (tT [0, 0, w]) X), .A⟩ = some ⟨app [true, true, false]
      (app [true, true, true, true, false, true, true, true, false, true, true, true, true, false] L), app (tT [w]) X, .A⟩ := rfl
  exact steps_seq trans (steps_seq trans s (h _)) rfl

theorem mirror (w : Nat) (X : Tape) : Next (mirrored w X) (app (tT [0, 0]) (ahead w X)) :=
  ⟨app [true, false, false, true, false, true, false, false, true, false, false] (rep (3 * w) [true, false] X),
    ⟨16, fun _ => rfl⟩, rfl⟩

/-- **Three empty tokens**: after two visits the wall is ahead again, and the rest has had one visit. -/
theorem crash (w : Nat) {X X' : Tape} (h : Next X X') :
    Nexts 2 (ahead 0 (app (tT [0, 0, w]) X)) (app (tT [1, 0, 0]) (ahead w X')) :=
  .succ (crash_zero w h) (.succ (next_tokens [1] (mirror w X')) (.zero _))

set_option maxRecDepth 4000 in
/-- Two empty tokens and `t_5`: one wall becomes two. -/
theorem crash_one (w : Nat) {X X' : Tape} (h : Next X X') :
    Next (ahead 0 (app (tT [0, 1, w]) X)) (app (tT [2]) (ahead 0 (ahead w X'))) := by
  obtain ⟨Q, h, rfl⟩ := h
  obtain ⟨n, h⟩ := visit_token w h
  refine ⟨app [true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false,
    false, false, true, false, false] (rep (3 * w) [true, false] (app [false, true, false] Q)),
    ⟨46 + n + 152, fun L => ?_⟩, rfl⟩
  have s : steps 46 ⟨app [true, true, false] L, ahead 0 (app (tT [0, 1, w]) X), .A⟩ = some ⟨app [true, true, false]
      (app [true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, true,
        true, false] L), app (tT [w]) X, .A⟩ := rfl
  exact steps_seq trans (steps_seq trans s (h _)) rfl

/-! ## A given word with an unknown rest -/

/-- The head is about to leave the word on the right, as at the start of a visit; `b`: the rest has been visited, so that
its first `010` still lies in the word.  The result is the tape left of the head after the visit. -/
def edge : St → List Bool → List Bool → Bool → Option (List Bool)
  | .A, true :: true :: false :: l, [], false => some l
  | .A, true :: true :: false :: l, [false, true, false], true => some l
  | _, _, _, _ => none

/-- Run until the head leaves the word on the left; `i` counts the visits to the rest. -/
def go : Nat → List Bool → List Bool → St → Bool → Nat → Option (List Bool × Bool × Nat)
  | 0, _, _, _, _, _ => none
  | n + 1, l, r, q, b, i =>
    match edge q l r b with
    | some [] => some ([], true, i + 1)
    | some (a :: l) => go n l [a] .A true (i + 1)
    | none =>
      match r with
      | [] => none
      | a :: r =>
        match trans q a with
        | none => none
        | some (w, .R, q) => go n (w :: l) r q b i
        | some (w, .L, q) =>
          match l with
          | c :: l => go n l (c :: w :: r) q b i
          | [] => match q with
            | .A => some (w :: r, b, i)
            | _ => none

/-- `Y` is the rest behind the word, after `i` visits. -/
def Rest (X : Nat → Tape) (b : Bool) (i : Nat) (Y : Tape) : Prop :=
  X i = app (if b then [false, true, false] else []) Y

theorem edge_sound {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) {q : St} {l r l' : List Bool} {b : Bool} {i : Nat}
    (h : edge q l r b = some l') {Y : Tape} (hY : Rest X b i Y) : ∃ m Q, Rest X true (i + 1) Q ∧
      ∀ L, steps m ⟨app l L, app r Y, q⟩ = some (lcfg (app l' L) Q .A) := by
  obtain ⟨Q, ⟨m, h1⟩, h2⟩ := hX i
  refine ⟨m, Q, h2, fun L => ?_⟩
  have h3 := h1 (app l' L)
  rw [hY] at h3
  unfold edge at h
  split at h
  · cases h; exact h3
  · cases h; exact h3
  · cases h

theorem go_sound {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) (n : Nat) : ∀ (l r : List Bool) (q : St) (b : Bool)
    (i : Nat) (R : List Bool) (b' : Bool) (j : Nat), go n l r q b i = some (R, b', j) → ∀ Y, Rest X b i Y →
      ∃ m Y', Rest X b' j Y' ∧ ∀ L, steps m ⟨app l L, app r Y, q⟩ = some (lcfg L (app R Y') .A) := by
  induction n with
  | zero => intro l r q b i R b' j h; cases h
  | succ n ih =>
    intro l r q b i R b' j h Y hY
    have one : ∀ {c c' : Config}, step c = some c' → steps 1 c = some c' := by
      intro c c' h; exact TM.steps_succ_of_step trans 0 h
    unfold go at h
    split at h
    · cases h; exact edge_sound hX (by assumption) hY
    · obtain ⟨m, Q, hQ, h1⟩ := edge_sound hX (by assumption) hY
      obtain ⟨m', Y', hY', h2⟩ := ih _ _ _ _ _ _ _ _ h Q hQ
      exact ⟨m + m', Y', hY', fun L => steps_seq trans (h1 L) (h2 L)⟩
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i ht
          obtain ⟨m, Y', hY', h2⟩ := ih _ _ _ _ _ _ _ _ h Y hY
          refine ⟨1 + m, Y', hY', fun L => steps_seq trans (one ?_) (h2 L)⟩
          simp only [TM.step, app_cons, cons_zero, ht]
          rfl
        · rename_i ht
          split at h
          · obtain ⟨m, Y', hY', h2⟩ := ih _ _ _ _ _ _ _ _ h Y hY
            refine ⟨1 + m, Y', hY', fun L => steps_seq trans (one ?_) (h2 L)⟩
            simp only [TM.step, app_cons, cons_zero, ht]
            rfl
          · split at h
            · cases h
              refine ⟨1, Y, hY, fun L => one ?_⟩
              simp only [TM.step, app_cons, cons_zero, ht]
              rfl
            · cases h

/-- Take off the `010` at the end. -/
def beforeMark (T : List Bool) : Option (List Bool) :=
  let S := T.take (T.length - 3)
  if S ++ [false, true, false] = T then some S else none

/-- `k` visits to the word `S`: the word afterwards, and how many visits the rest has had. -/
def rounds (fuel : Nat) : Nat → List Bool → Nat → Option (List Bool × Nat)
  | 0, S, i => some (S, i)
  | k + 1, S, i =>
    match go fuel [true, true, false] S .A false i with
    | none => none
    | some (R, false, j) => rounds fuel k ([false, true, false] ++ R) j
    | some (R, true, j) =>
      match beforeMark ([false, true, false] ++ R) with
      | none => none
      | some S => rounds fuel k S j

theorem rounds_sound {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) (fuel k : Nat) : ∀ (S : List Bool) (i : Nat)
    (S' : List Bool) (j : Nat), rounds fuel k S i = some (S', j) → Nexts k (app S (X i)) (app S' (X j)) := by
  induction k with
  | zero => intro S i S' j h; cases h; exact .zero _
  | succ k ih =>
    intro S i S' j h
    unfold rounds at h
    split at h
    · cases h
    · rename_i R i' hg
      obtain ⟨m, Y, hY, h1⟩ := go_sound hX _ _ _ _ _ _ _ _ _ hg (X i) rfl
      refine .succ ⟨app R Y, ⟨m, h1⟩, ?_⟩ (ih _ _ _ _ h)
      rw [show X i' = Y from hY, app_app]
    · rename_i R i' hg
      obtain ⟨m, Y, hY, h1⟩ := go_sound hX _ _ _ _ _ _ _ _ _ hg (X i) rfl
      split at h
      · cases h
      · rename_i S1 ht
        refine .succ ⟨app R Y, ⟨m, h1⟩, ?_⟩ (ih _ _ _ _ h)
        unfold beforeMark at ht
        simp only at ht
        split at ht
        · rename_i e
          cases ht
          rw [show X i' = app [false, true, false] Y from hY, app_app, app_app, e]
        · cases ht

/-- The piece of tape of `ahead w`. -/
def aheadW (w : Nat) : List Bool := [false, true, false, false] ++ pw (3 * w) [true, false]

theorem ahead_eq (w : Nat) (X : Tape) : ahead w X = app (aheadW w) X := by
  rw [aheadW, ← app_app, app_pw']; rfl

/-- Words behind `ahead 0`, with the visits and the visits to the rest until one wall is left that is ahead in front of `w`,
the tokens before it, `w` and the tokens after it.  With 38 of them begin 463 of the 1081 bad meetings in the runs with 41
and 66 copies up to arrival 171000 at the left end (`py/meeting_words.py`). -/
def table : List (List Nat × Nat × Nat × List Nat × Nat × List Nat) := [
  ([0, 0, 1], 2, 1, [1, 0, 0], 1, []),
  ([0, 0, 2], 2, 1, [1, 0, 0], 2, []),
  ([0, 0, 3], 2, 1, [1, 0, 0], 3, []),
  ([0, 0, 4], 2, 1, [1, 0, 0], 4, []),
  ([0, 0, 0, 1], 2, 1, [1, 0, 0], 0, [1]),
  ([0, 0, 0, 2], 2, 1, [1, 0, 0], 0, [2]),
  ([0, 0, 0, 3], 2, 1, [1, 0, 0], 0, [3]),
  ([0, 1, 2, 2], 3, 2, [2, 3, 0, 0], 1, []),
  ([0, 1, 2, 3], 3, 2, [2, 3, 0, 0], 2, []),
  ([0, 1, 0, 0, 2], 3, 2, [2, 0, 0, 0, 0], 2, []),
  ([0, 1, 0, 0, 3], 3, 2, [2, 0, 0, 0, 0], 3, []),
  ([0, 1, 1, 1, 1], 4, 2, [2, 2, 1, 0, 0], 1, []),
  ([0, 1, 1, 1, 2], 4, 2, [2, 2, 1, 0, 0], 2, []),
  ([0, 0, 0, 0, 0, 1], 4, 2, [1, 0, 0, 1, 0, 0], 1, []),
  ([0, 0, 0, 0, 0, 2], 4, 2, [1, 0, 0, 1, 0, 0], 2, []),
  ([0, 0, 0, 0, 0, 3], 4, 2, [1, 0, 0, 1, 0, 0], 3, []),
  ([0, 1, 0, 0, 0, 1], 3, 2, [2, 0, 0, 0, 0], 0, [1]),
  ([0, 1, 0, 0, 0, 2], 3, 2, [2, 0, 0, 0, 0], 0, [2]),
  ([0, 1, 1, 1, 0, 1], 4, 2, [2, 2, 1, 0, 0], 0, [1]),
  ([0, 2, 0, 0, 0, 1], 4, 2, [3, 1, 0, 0, 0, 0], 1, []),
  ([0, 2, 0, 0, 0, 2], 4, 2, [3, 1, 0, 0, 0, 0], 2, []),
  ([0, 0, 0, 0, 1, 1, 1, 1], 6, 3, [1, 0, 0, 2, 2, 1, 0, 0], 1, []),
  ([0, 1, 0, 0, 0, 0, 0, 2], 5, 3, [2, 0, 0, 0, 0, 1, 0, 0], 2, []),
  ([0, 3, 0, 0, 0, 0, 0, 2], 4, 3, [4, 0, 0, 0, 0, 0, 0], 0, [2]),
  ([0, 0, 0, 0, 0, 0, 0, 0, 1], 6, 3, [1, 0, 0, 1, 0, 0, 1, 0, 0], 1, []),
  ([0, 1, 3, 2, 1, 0, 0, 0, 1], 7, 4, [2, 4, 2, 1, 0, 0, 1, 0, 0], 1, []),
  ([0, 2, 3, 2, 1, 0, 0, 0, 1], 5, 4, [3, 0, 0, 0, 3, 0, 3, 0, 0], 1, []),
  ([0, 0, 0, 0, 3, 1, 0, 3, 1, 2], 7, 4, [1, 0, 0, 4, 2, 2, 1, 1, 0, 0], 2, []),
  ([0, 1, 1, 0, 0, 1, 0, 0, 0, 1], 7, 3, [2, 2, 1, 1, 0, 0, 0, 1, 0, 0], 1, []),
  ([0, 1, 1, 4, 1, 0, 0, 0, 0, 1], 7, 4, [2, 2, 4, 2, 0, 0, 0, 0, 0, 0], 1, []),
  ([0, 2, 0, 2, 0, 0, 0, 1, 1, 1, 1], 6, 5, [3, 0, 0, 0, 0, 0, 2, 3, 0, 0], 0, [1]),
  ([0, 2, 1, 1, 2, 3, 1, 0, 0, 0, 1], 6, 5, [3, 0, 0, 0, 1, 0, 3, 1, 3, 0, 0], 1, []),
  ([0, 3, 0, 1, 2, 2, 1, 0, 0, 0, 1], 6, 5, [4, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0], 1, []),
  ([0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 1], 8, 5, [3, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0], 1, []),
  ([0, 2, 0, 2, 0, 2, 0, 0, 0, 1, 1, 1, 1], 7, 6, [3, 0, 0, 0, 0, 0, 2, 0, 2, 3, 0, 0], 0, [1]),
  ([0, 0, 0, 0, 2, 1, 2, 2, 2, 1, 0, 0, 0, 1], 8, 6, [1, 0, 0, 3, 0, 0, 0, 1, 0, 4, 0, 3, 0, 0], 1, []),
  ([0, 2, 2, 0, 3, 0, 3, 1, 2, 2, 1, 0, 0, 0, 1], 8, 7, [3, 0, 0, 0, 2, 0, 3, 0, 3, 0, 3, 0, 3, 0, 0], 1, []),
  ([0, 2, 3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 1, 1, 1], 10, 8, [3, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 2, 3, 0, 0], 0, [1]),
  ([0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 1, 1, 1, 3, 0, 1, 0, 0, 0, 1, 1, 1, 1], 12, 11, [3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 0, 2, 1, 2, 0, 1, 3, 0, 0], 0, [1]),
  ([0, 2, 3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 1, 1, 1, 1], 15, 13, [3, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 3, 0, 0], 0, [1])]

def agrees : List Nat × Nat × Nat × List Nat × Nat × List Nat → Bool
  | (word, k, j, before, w, after) => rounds 20000 k (aheadW 0 ++ tT word) 0 == some (tT before ++ aheadW w ++ tT after, j)

theorem table_agrees : table.all agrees = true := by decide +kernel

/-- **Each of these bad meetings comes to the same end whatever follows**, if only the rest can be visited often enough. -/
theorem bad_meetings {word before after : List Nat} {k j w : Nat} (h : (word, k, j, before, w, after) ∈ table)
    (X : Nat → Tape) (hX : ∀ i, Next (X i) (X (i + 1))) (i : Nat) :
    Nexts k (ahead 0 (app (tT word) (X i))) (app (tT before) (ahead w (app (tT after) (X (i + j))))) := by
  have h1 := List.all_eq_true.mp table_agrees _ h
  have h2 := rounds_sound (X := fun n => X (i + n)) (fun n => hX (i + n)) _ _ _ _ _ _ (beq_iff_eq.mp h1)
  rw [ahead_eq, ahead_eq]
  simpa only [← app_app, List.append_assoc, Nat.add_zero] using h2

#print axioms crash
#print axioms crash_one
#print axioms bad_meetings

end H124153
