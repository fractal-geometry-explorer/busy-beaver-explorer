import TwoWalls

/-!
# The open place: `N 0` in front of an empty token and one that is not empty

`Moves` (one wall) and `Moves2` (two walls) stop there.  This is what comes of it.

* `crash_any`: one visit to `N 0` in front of `0 v+1 w`, for all `v` and `w`.  The rest is `Front` done `v+1` times.
* **`even_token`**: if the second token is even, `2k+2`, and the third is not empty, the wall leaves `2k+3 0 0` and stands in front of the rest again,
  with `k+1` more walls made from the rest: the bad meeting is over after two visits.
* `Past`, `Past.sound`: the cases that come up most, for one wall and for `N 0 U`; all go on as one wall or two.
* `gone`: in front of `0 1 0 u+1` the wall is gone after three visits.
* **`odd_token`**: in front of `0 2k+1 0 u+k+1` there are `k` walls in step after three visits.
* `four_empty`: in front of `0 1 0 0` it leaves four empty tokens.
* **`course_short`**: one wall or two, with any of these moves: at most five empty tokens in a row.  So more can only come from `four_empty`,
  from a wall that is gone, or from places without a move here.
-/

namespace H124153

open TM

/-! ## Any second token -/

theorem mirrored_token (w : Nat) (X : Tape) : ∃ Z, app (tk w) X = app [false, true, false] Z ∧ app wall Z = mirrored w X :=
  ⟨rep (3 * w + 1) [true, false] X, token_cells w X, rfl⟩

theorem crash_any (v w : Nat) {X X' V : Tape} (h : Next X X') (f : Fronts (v + 1) (mirrored w X') V) :
    Next (ahead 0 (app (tT [0, v + 1, w]) X)) (app (tT [v + 2]) V) := by
  have r := reg_token (next_cons (v + 1) (next_cons w h))
  obtain ⟨Z, e, e'⟩ := mirrored_token w X'
  rw [e] at r
  rw [← e'] at f
  have h := next_crash r f
  simp only [tokens_cons]
  exact h

theorem front_mirrored (w : Nat) (X : Tape) : Front (mirrored w X) (ahead 0 (ahead w X)) := (reg_mirrored w X).front

theorem front_zero_ahead (w : Nat) {X V : Tape} (h : Front X V) : Front (ahead 0 (ahead (w + 1) X)) (mirrored (w + 1) V) :=
  (turn_crash (reg_ahead w h)).front

theorem fronts_mirrored (w : Nat) {k : Nat} {X V : Tape} (h : Fronts k X V) : Fronts (2 * k) (mirrored (w + 1) X) (mirrored (w + 1) V) := by
  induction h with
  | zero Z => exact .zero _
  | succ f _ ih => exact .succ (front_mirrored _ _) (.succ (front_zero_ahead w f) ih)

/-- **An even second token**: after two visits the wall is ahead again, and `k + 1` more have been made behind it. -/
theorem even_token (k w : Nat) {X X' V : Tape} (h : Next X X') (f : Fronts (k + 1) X' V) :
    Nexts 2 (ahead 0 (app (tT [0, 2 * k + 2, w + 1]) X)) (app (tT [2 * k + 3, 0, 0]) (ahead (w + 1) V)) := by
  have h := crash_any (2 * k + 1) (w + 1) h (fronts_mirrored w f)
  have h' := next_tokens [2 * k + 3] (mirror (w + 1) V)
  rw [← cut_tokens] at h'
  exact .succ h (.succ h' (.zero _))

/-! ## The cases that come up most -/

/-- As `Move2`, but the walls stand at the open place. -/
inductive Past : Pair → List Nat → List Nat → Pair → List Nat → Prop
  | oneOne (u : Nat) (l : List Nat) : Past (.one (.ahead 0)) (0 :: 1 :: 1 :: (u + 1) :: l) [2, 2] (.one (.ahead 0)) (0 :: u :: l)
  | oneTwo (u : Nat) (l : List Nat) : Past (.one (.ahead 0)) (0 :: 1 :: 2 :: (u + 1) :: l) [2, 3, 0, 0] (.one (.ahead u)) l
  | twoFull (w u : Nat) (l : List Nat) : Past (.one (.ahead 0)) (0 :: 2 :: w :: (u + 1) :: l) [3, 0, 0] (.late w) (u :: l)
  | twoEmpty (w v : Nat) (l : List Nat) : Past (.one (.ahead 0)) (0 :: 2 :: (w + 1) :: 0 :: v :: l) [3, 0, 0] (.apart w v) l
  | pair (u : Nat) (l : List Nat) : Past (.late 0) (0 :: 1 :: (u + 1) :: l) [3, 0, 0] (.one (.ahead u)) l

/-- `N 0` in front of a wall that is ahead and a token that is not empty. -/
theorem zero_ahead_full (w u : Nat) {X V : Tape} (f : Fronts (w + 1) (app wallH (app (tk u) X)) V) :
    Next (ahead 0 (ahead (w + 1) (app (tk (u + 1)) X))) (app (tT [w + 2]) V) := by
  have h := next_crash (Z := app [true, true, false] (app (tk u) X)) (reg_ahead w (front_step u X)) f
  rw [tokens_cons]
  exact h

theorem front_H (R : Tape) : Front (app wallH R) (ahead 0 (app (tk 0) R)) := (reg_H R).front

/-- Two visits, and then the wall that has been turned round is ahead again. -/
theorem then_mirror_at (a b : List Nat) (v : Nat) {R S X : Tape} (h : Next R (app (tT a) S)) (h' : Next S (app (tT b) (mirrored v X))) :
    Nexts 3 R (app (tT (a ++ b ++ [0, 0])) (ahead v X)) := by
  have h1 := next_tokens a h'
  have h2 := next_tokens (a ++ b) (mirror v X)
  rw [← cut_tokens] at h1 h2
  exact .succ h (.succ h1 (.succ h2 (.zero _)))

theorem front_ahead_mirror (w u : Nat) (R : Tape) : Front (ahead 0 (ahead w (app (tk (u + 1)) R))) (mirrored w (app wall (app (tk u) R))) := by
  cases w with
  | zero => exact (turn_crash (reg_ahead_zero (by
      have e : app (tk (u + 1)) R = app w6 (app (tk u) R) := by simp only [tk, pw, List.append_assoc, app_app]
      rw [e]; exact turn_take _))).front
  | succ w => exact front_zero_ahead w (front_step u R)

theorem Past.sound {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) {p p' : Pair} {l out l' : List Nat} (h : Past p l out p' l') :
    ∃ k j, Nexts k (p.on (app (tT l) (X 0))) (app (tT out) (p'.on (app (tT l') (X j)))) := by
  have go : ∀ (l : List Nat) (i : Nat), Next (app (tT l) (X i)) (app (tT l) (X (i + 1))) := fun l i => next_tokens l (hX i)
  cases h with
  | oneOne u l =>
    refine ⟨2, 1, ?_⟩
    have h1 := crash_one 1 (go ((u + 1) :: l) 0)
    rw [tokens_cons (u + 1) l (X (0 + 1)), ← cut_tokens] at h1
    have h2 := next_tokens [2] (zero_ahead_full 0 u (.succ (front_H (app (tk u) (app (tT l) (X (0 + 1))))) (.zero _)))
    rw [← cut_tokens] at h2
    simp only [Pair.on, Form.on, tokens_cons 0 (u :: _), tokens_cons u]
    exact .succ h1 (.succ h2 (.zero _))
  | oneTwo u l =>
    refine ⟨3, 2, ?_⟩
    have h1 := crash_one 2 (go ((u + 1) :: l') 0)
    rw [tokens_cons (u + 1) l' (X (0 + 1)), ← cut_tokens] at h1
    exact then_mirror_at [2] [3] u h1 (zero_ahead_full 1 u (.succ (front_H _) (.succ (front_mirror u (go l' 1)) (.zero _))))
  | twoFull w u l =>
    refine ⟨2, 1, ?_⟩
    have g := go ((u + 1) :: l) 0
    rw [tokens_cons (u + 1) l (X (0 + 1))] at g
    have h1 := crash_any 1 w g (.succ (front_mirrored _ _) (.succ (front_ahead_mirror w u _) (.zero _)))
    have h2 := next_tokens [3] (mirror w (app wall (app (tk u) (app (tT l) (X (0 + 1))))))
    rw [← cut_tokens] at h1 h2
    simp only [Pair.on, tokens_cons u]
    exact .succ h1 (.succ h2 (.zero _))
  | twoEmpty w v l =>
    refine ⟨2, 2, ?_⟩
    have g := go (0 :: v :: l') 0
    rw [tokens_cons 0 _ (X (0 + 1))] at g
    have g' := go (v :: l') 1
    rw [tokens_cons v l' (X (1 + 1))] at g'
    have h := even_token 0 w g (.succ (front_none v g') (.zero _))
    rw [← cut_tokens] at h
    exact h
  | pair u l =>
    refine ⟨2, 2, ?_⟩
    have r := reg_wall (reg_token (next_cons 1 (next_cons (u + 1) (go l' 0)))) (front_step u _)
    have h1 := next_crash (Z := app [true, true, false] (app (tk u) (app (tT l') (X (0 + 1))))) r
      (.succ (front_H _) (.succ (front_mirror u (go l' 1)) (.zero _)))
    have h2 := next_tokens [3] (mirror u (app (tT l') (X (1 + 1))))
    rw [← cut_tokens] at h2
    simp only [Pair.on, Form.on, tokens_cons 0 (1 :: _), tokens_cons 1, tokens_cons (u + 1)]
    refine .succ ?_ (.succ h2 (.zero _))
    rw [tokens_cons 3 []]
    exact h1

theorem turn_token (u : Nat) (R : Tape) : Turn (app (tk (u + 1)) R) (app wall (app (tk u) R)) := by
  have e : app (tk (u + 1)) R = app w6 (app (tk u) R) := by simp only [tk, pw, List.append_assoc, app_app]
  rw [e]; exact turn_take _

/-- `N 0` in front of `0 1 0 u+1`: the wall is gone after three visits. -/
theorem gone (u : Nat) {X X' : Tape} (h : Next X X') :
    Nexts 3 (ahead 0 (app (tT [0, 1, 0, u + 1]) X)) (app (tT [2, 1, 0, 0, 0, u]) X') := by
  have h1 := crash_one 0 (next_tokens [u + 1] h)
  rw [← cut_tokens] at h1
  have h2 := next_tokens [2] (next_crash (Z := app [true, true, false] (app (tk u) X')) (reg_ahead_zero (turn_token u X')) (.zero _))
  have h3 := next_tokens [2, 1] (next_reg (reg_H (app (tk u) X')))
  simp only [List.cons_append, List.nil_append, tokens_cons] at h1 h2 h3 ⊢
  exact .succ h1 (.succ h2 (.succ h3 (.zero _)))

/-- `N 0` in front of `0 1 0 0`: four empty tokens in a row, and the wall goes on right behind them. -/
theorem four_empty (v : Nat) {X X' X'' : Tape} (h : Next X X') (h' : Next X' X'') :
    Nexts 3 (ahead 0 (app (tT [0, 1, 0, 0, v]) X)) (app (tT [2, 0, 0, 0, 0]) (ahead v X'')) := by
  have h1 := crash_one 0 (next_tokens [0, v] h)
  rw [← cut_tokens] at h1
  have h2 := next_reg (reg_ahead_zero (turn_crash (reg_token (next_cons v h'))))
  have e : ∀ Y : Tape, app (tk 0) (app (tk 0) Y) = app (tT [0, 0]) Y := fun _ => rfl
  refine then_mirror_at [2] [0, 0] v h1 ?_
  rw [tokens_cons 0, tokens_cons v]
  exact h2

/-- Walls in step in front of a token that is not empty: the head turns back at the token, and there is one wall more. -/
theorem turn_walls (u : Nat) (R : Tape) : ∀ m, Turn (rep m wall (app (tk (u + 1)) R)) (rep (m + 1) wall (app (tk u) R))
  | 0 => turn_token u R
  | m + 1 => turn_wall (turn_walls u R m)

theorem fronts_zero (u : Nat) (R : Tape) : ∀ (k m : Nat),
    Fronts (2 * k) (mirrored 0 (rep m wall (app (tk (u + k)) R))) (mirrored 0 (rep (m + k) wall (app (tk u) R)))
  | 0, _ => .zero _
  | k + 1, m => by
    have h := fronts_zero u R k (m + 1)
    rw [show m + 1 + k = m + (k + 1) by omega] at h
    exact .succ (front_mirrored _ _) (.succ (turn_crash (reg_ahead_zero (turn_walls (u + k) R m))).front h)

/-- **An odd second token and an empty third one**, `N 0` in front of `0 2k+1 0 u+k+1`: after three visits `k` walls in step are left, for `k = 0` none (`gone`). -/
theorem odd_token (k u : Nat) {X X' : Tape} (h : Next X X') :
    Nexts 3 (ahead 0 (app (tT [0, 2 * k + 1, 0, u + k + 1]) X)) (app (tT [2 * k + 2, 1, 0, 0, 0]) (rep k wall (app (tk u) X'))) := by
  have f : ∀ {j : Nat} {A B C : Tape}, Fronts j A B → Front B C → Fronts (j + 1) A C := by
    intro j A B C h h'
    induction h with
    | zero => exact .succ h' (.zero _)
    | succ g _ ih => exact .succ g (ih h')
  have f1 := f (fronts_zero (u + 1) X' k 0) (front_mirrored _ _)
  rw [Nat.zero_add] at f1
  have g := next_cons (u + k + 1) h
  rw [show u + k + 1 = u + 1 + k by omega] at g
  have h1 := crash_any (2 * k) 0 g f1
  have h2 := next_tokens [2 * k + 2] (next_crash (Z := app [true, true, false] (rep k wall (app (tk u) X'))) (reg_ahead_zero (turn_walls u X' k)) (.zero _))
  have h3 := next_tokens [2 * k + 2, 1] (next_reg (reg_H (rep k wall (app (tk u) X'))))
  rw [show u + k + 1 = u + 1 + k by omega]
  simp only [tokens_cons] at h1 h2 h3 ⊢
  exact .succ h1 (.succ h2 (.succ h3 (.zero _)))

/-! ## Empty tokens in a row, with all these moves -/

/-- A move of one wall, of two walls, or at the open place. -/
inductive Step : Pair → List Nat → List Nat → Pair → List Nat → Prop
  | one {f f' : Form} {l out l' : List Nat} : Move f l out f' l' → Step (.one f) l out (.one f') l'
  | two {p p' : Pair} {l out l' : List Nat} : Move2 p l out p' l' → Step p l out p' l'
  | past {p p' : Pair} {l out l' : List Nat} : Past p l out p' l' → Step p l out p' l'

inductive Course : Pair → List Nat → List Nat → Pair → List Nat → Prop
  | none (p : Pair) (l : List Nat) : Course p l [] p l
  | more {p p' p'' : Pair} {l l' l'' out out' : List Nat} : Step p l out p' l' → Course p' l' out' p'' l'' → Course p l (out ++ out') p'' l''

theorem Step.sound {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) {p p' : Pair} {l out l' : List Nat} (h : Step p l out p' l') :
    ∃ k j, Nexts k (p.on (app (tT l) (X 0))) (app (tT out) (p'.on (app (tT l') (X j)))) := by
  cases h with
  | one m => exact m.sound hX
  | two m => exact m.sound hX
  | past m => exact m.sound hX

theorem Course.sound {p p' : Pair} {l out l' : List Nat} (h : Course p l out p' l') :
    ∀ {X : Nat → Tape}, (∀ i, Next (X i) (X (i + 1))) → ∃ k j, Nexts k (p.on (app (tT l) (X 0))) (app (tT out) (p'.on (app (tT l') (X j)))) := by
  induction h with
  | none p l => exact fun _ => ⟨0, 0, .zero _⟩
  | more m _ ih =>
    intro X hX
    obtain ⟨k, j, h1⟩ := m.sound hX
    obtain ⟨k', j', h2⟩ := ih (X := fun i => X (j + i)) fun i => hX (j + i)
    refine ⟨k + k', j + j', ?_⟩
    rw [cut_tokens]
    exact h1.trans (nexts_tokens _ h2)

/-- So many empty tokens in a row can stand right in front of the walls: `Pair.room` with the open place. -/
def Pair.space : Pair → Nat
  | both => 4
  | late _ => 2
  | apart _ _ => 2
  | one f => f.room

theorem five_start (x y : Nat) (s : List Nat) {c : Nat} (hc : c ≤ 4) : five c (x :: (y + 1) :: s) = five 0 s := by
  cases x with
  | zero => show (if c < 5 then _ else _) = _; rw [ite_eq_left (by omega)]; rfl
  | succ x => rfl

theorem Step.short {p p' : Pair} {l out l' : List Nat} (h : Step p l out p' l') {c : Nat} (hc : c ≤ p.space) : ∃ e, five c out = some e ∧ e ≤ p'.space := by
  cases h with
  | one m => exact m.short hc
  | past m => cases m <;> exact ⟨_, rfl, by show _ ≤ 2; decide⟩
  | two m =>
    have low : c ≤ 2 → c ≤ 4 := fun h => Nat.le_trans h (by decide)
    cases m with
    | full x y | oneFull x y | oneEmpty x y | emptyFull x y | emptyEmpty x y => exact ⟨0, five_start x (y + 1) [] hc, Nat.zero_le _⟩
    | merge x y => exact ⟨2, five_start x (y + 1) [0, 0] hc, Nat.le_refl _⟩
    | take w =>
      have hc : c ≤ 2 := hc
      cases w with
      | zero =>
        refine ⟨c + 2, ?_, by show c + 2 ≤ 4; omega⟩
        show (if c < 5 then (if c + 1 < 5 then _ else _) else _) = _
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
      | succ w => exact ⟨0, five_start 0 w [] (low hc), Nat.zero_le _⟩
    | lose => exact ⟨0, rfl, Nat.zero_le _⟩
    | lateFull w | lateEmpty w | apartFull w | apartEmpty w => exact ⟨0, five_start 0 w [] (low hc), Nat.zero_le _⟩
    | apartMerge w => exact ⟨2, five_start 0 w [0, 0] (low hc), Nat.le_refl _⟩

/-- **One wall or two, with all these moves, leave at most five empty tokens in a row**, for tokens of every size and rows of every length. -/
theorem course_short {p p' : Pair} {l out l' : List Nat} (h : Course p l out p' l') :
    ∀ {c : Nat}, c ≤ p.space → ∃ e, five c out = some e ∧ e ≤ p'.space := by
  induction h with
  | none p l => exact fun hc => ⟨_, rfl, hc⟩
  | more m _ ih =>
    intro c hc
    obtain ⟨e, h1, h2⟩ := m.short hc
    obtain ⟨e', h3, h4⟩ := ih h2
    exact ⟨e', by rw [five_append, h1]; exact h3, h4⟩

#print axioms even_token
#print axioms gone
#print axioms odd_token
#print axioms four_empty
#print axioms Course.sound
#print axioms course_short

end H124153
