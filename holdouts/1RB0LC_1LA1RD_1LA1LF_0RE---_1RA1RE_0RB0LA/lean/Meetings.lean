import Walls

/-!
# Irregular meetings of a wall and a word

A wall that comes upon an empty token `t_2` where it wants to take something (`pass_wall` asks for `z + 1`) sends the head
back to the right, before the sweep to the left is over.

* `Next R R'`: a visit turns the right part `R` of the tape into `R'`, whatever lies to its left.  `R` may be infinite.
* `ahead w X`: the wall after such a meeting, in front of the token `w` and the rest `X`: the rest has had one visit more
  than the left side.
* `meet_empty`, `catch_up`, `stay_ahead`: the three moves with an empty token or from `ahead`.
* `walk_visits`: so a wall crosses `2n` tokens in `n` visits also if some of them are empty, and the rest `X` gets exactly
  the visits it would have got anyway.  The one exception is `Good`: three empty tokens in a row, the first of them where
  the wall wants to take.
-/

namespace H124153

open TM

/-- A visit to the right part `R` of the tape: the head comes back over the left edge, and `Q` is what it leaves. -/
def Visit (R Q : Tape) : Prop :=
  ∃ n, ∀ L : Tape, steps n ⟨app [true, true, false] L, R, .A⟩ = some (lcfg L Q .A)

/-- One visit turns the right part `R` into `R'`, shifted by `010` as in `Pass`. -/
def Next (R R' : Tape) : Prop := ∃ Q, Visit R Q ∧ R' = app [false, true, false] Q

theorem Pass.next {S S' : List Bool} {R R' : Tape} : Pass S S' → Next R R' → Next (app S R) (app S' R') := by
  rintro ⟨V, W, n, m, h1, h2, h3⟩ ⟨Q, ⟨k, h⟩, rfl⟩
  refine ⟨app W Q, ⟨n + k + m, fun L => ?_⟩, ?_⟩
  · exact steps_seq trans (steps_seq trans (h1 L R) (h _)) (h2 L Q)
  · rw [app_app, app_app, h3]

theorem next_tokens (js : List Nat) {R R' : Tape} (h : Next R R') : Next (app (tT js) R) (app (tT js) R') :=
  (pass_tokens js).next h

/-- The wall while the rest `X` is one visit ahead. -/
def ahead (w : Nat) (X : Tape) : Tape := app [false, true, false, false] (rep (3 * w) [true, false] X)

/-- The head carrying `0100` meets an empty token: it goes back to the right over the next token `v` and the rest, and only
then on to the left. -/
theorem turn_back (k v : Nat) {X X' : Tape} (h : Next X X') : ∃ n, ∀ L : Tape,
    steps n ⟨rep k [true, false] L, app [false, true, false, false] (app (tk 0) (app (tk v) X)), .F⟩
      = some (lcfg L (rep (k + 2) [true, false] (ahead v X')) .A) := by
  obtain ⟨Q, ⟨n, h⟩, rfl⟩ := h
  refine ⟨9 + rcost [v] + n + lcost [v] + 20 + k * 2, fun L => ?_⟩
  let L1 := app [true, true, true, false, true, false] (rep k [true, false] L)
  have s1 : steps 9 ⟨rep k [true, false] L, app [false, true, false, false] (app (tk 0) (app (tk v) X)), .F⟩
      = some ⟨app [true, true, false] L1, app (tk v) X, .A⟩ := rfl
  have s2 := rsweep [v] L1 X
  have s4 := lsweep [v] L1 Q
  have s5 : ∀ R : Tape, steps 20 (lcfg L1 (app [true, false] R) .A)
      = some (lcfg (rep k [true, false] L) (app [true, false, true, false, false, true, false, false] R) .A) := fun _ => rfl
  have s6 := left_pairs k L (app [true, false, true, false] (ahead v (app [false, true, false] Q)))
  have e : app (tW [v]) Q = app [true, false] (rep (3 * v) [true, false] (app [false, true, false] Q)) := by
    simp only [tW, wk, List.append_nil, ← app_app, app_pw']; rfl
  have e0 : app (tT [v]) X = app (tk v) X := by simp only [tT, List.append_nil]
  rw [e0] at s2
  rw [e] at s4
  have h' := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) (h _)) s4) (s5 _)) s6
  refine h'.trans ?_
  rw [rep_add]
  rfl

/-- The way over the wall after `turn_back`. -/
theorem last_pairs (x : Nat) (L R : Tape) :
    steps (3 + (3 * x + 1) * 2) (lcfg (app [true, true, true, true, false] (rep (3 * x) [true, false] L)) R .A)
      = some (lcfg L (rep (3 * x + 1) [true, false] (app [false, true, false] R)) .A) :=
  steps_seq trans (left_111 (rep (3 * x + 1) [true, false] L) R) (left_pairs (3 * x + 1) L _)

theorem token_pairs (j : Nat) (R : Tape) :
    app [false, true, false] (rep (3 * j + 1) [true, false] (app [false, true, false] R)) = app (tk j) (app [false, true, false] R) := by
  have h := congrArg (app · R) (wt_tok j)
  simpa only [wk, ← app_app, app_pw'] using h

/-- The way from the left edge to the empty token, if the wall is ahead with `w + 1`. -/
theorem enter_ahead (w : Nat) (L R : Tape) :
    steps (6 + (3 * w + 2) * 6) ⟨app [true, true, false] L, ahead (w + 1) R, .A⟩
      = some ⟨rep (3 * w + 2) [true, false] (app [true, true, true, true, false] L), app [false, true, false, false] R, .F⟩ := by
  have s1 : steps 6 ⟨app [true, true, false] L, ahead (w + 1) R, .A⟩ = some ⟨app [true, true, true, true, false] L,
      app [false, true, false, false] (rep (3 * w + 2) [true, false] R), .F⟩ := rfl
  exact steps_seq trans s1 (carry (3 * w + 2) _ R)

/-- Ahead, then an empty token: `w + 1` stays, and the wall is still ahead. -/
theorem stay_ahead (w v : Nat) {X X' : Tape} (h : Next X X') :
    Next (ahead (w + 1) (app (tT [0, v]) X)) (app (tT [0, w + 1]) (ahead v X')) := by
  obtain ⟨n, h⟩ := turn_back (3 * w + 2) v h
  refine ⟨?Q, ⟨?n, fun L => ?_⟩, ?_⟩
  case refine_1 =>
    have s1 := enter_ahead w L (app (tT [0, v]) X)
    rw [show app (tT [0, v]) X = app (tk 0) (app (tk v) X) by simp only [tT, List.append_nil, app_app]] at s1 ⊢
    exact steps_seq trans (steps_seq trans s1 (h _)) (last_pairs 0 L _)
  case refine_2 =>
    have e := token_pairs (w + 1) (app [false] (rep (3 * v) [true, false] X'))
    simp only [tT, List.append_nil, ← app_app]
    exact congrArg (app (tk 0)) e.symm

/-- Ahead, then a token with something to take: the wall is back in step, and the rest has not been visited. -/
theorem catch_up (w u : Nat) (X : Tape) :
    Next (ahead w (app (tT [u + 1]) X)) (app (tT [0, w] ++ wall ++ tT [u]) X) := by
  have c : ∀ L R : Tape, steps 21 ⟨L, app [false, true, false, false] (app w6 R), .F⟩
      = some (lcfg L (app ([true, false, true, false] ++ wall) R) .A) := fun _ _ => rfl
  have e : app (tT [u + 1]) X = app w6 (app (tk u) X) := by simp only [tT, tk, pw, List.append_nil, List.append_assoc, app_app]
  rw [e]
  cases w with
  | zero =>
    refine ⟨app ([true, false, false, true, false, true, false] ++ wall) (app (tk u) X), ⟨24, fun L => rfl⟩, ?_⟩
    simp only [tT, List.append_nil, app_app]; rfl
  | succ w =>
    refine ⟨_, ⟨_, fun L => steps_seq trans (steps_seq trans (steps_seq trans (enter_ahead w L _) (c _ _))
      (left_pairs (3 * w + 2) _ _)) (last_pairs 0 L _)⟩, ?_⟩
    have h := token_pairs (w + 1) (app [true, true, false] (app (tk u) X))
    simp only [tT, List.append_nil, ← app_app]
    refine congrArg (app (tk 0)) (h.symm.trans ?_)
    rw [show 3 * (w + 1) + 1 = (3 * w + 2) + 2 by omega, rep_add]
    rfl

/-- **The wall wants to take from an empty token**: the rest gets two visits, and the wall is ahead. -/
theorem meet_empty (x y w : Nat) {X X' X'' : Tape} (h : Next X X') (h' : Next X' X'') :
    Next (app (wall ++ tT [x, y, 0, w]) X) (app (tT [x, y + 1]) (ahead w X'')) := by
  obtain ⟨Q, ⟨n, h⟩, rfl⟩ := h
  obtain ⟨m, h'⟩ := turn_back (3 * y + 2) w h'
  have s1 : ∀ L R : Tape, steps 5 (lcfg (app [true, true, true, true, true, false] L) (rep (3 * y + 1) [true, false] R) .A)
      = some ⟨L, app [false, true, false, false] (rep (3 * y + 2) [true, false] R), .F⟩ := fun _ _ => rfl
  refine ⟨?Q, ⟨?n, fun L => ?_⟩, ?_⟩
  case refine_1 =>
    have e : app (wall ++ tT [x, y, 0, w]) X = app (wall ++ tk x) (app (tT [y, 0, w]) X) := by
      rw [app_app, tT, List.append_assoc]
    have e1 : app (wv x) L = app [true, true, true, true, true, false]
        (app [true, true, true, true, false] (rep (3 * x) [true, false] L)) := by
      simp only [wv, ← app_app, app_pw', rep_six]; rfl
    have e2 : app (tW [y, 0, w]) Q = rep (3 * y + 1) [true, false] (app (tk 0) (app (tk w) (app [false, true, false] Q))) := by
      have t := token_pairs w Q
      rw [← t]
      simp only [tW, wk, List.append_nil, ← app_app, app_pw']; rfl
    have s := steps_seq trans (steps_seq trans (steps_seq trans (wall_right x L _) (rsweep [y, 0, w] _ X)) (h _))
      (lsweep [y, 0, w] _ Q)
    rw [e1, e2] at s
    rw [e]
    exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s (s1 _ _)) (carry (3 * y + 2) _ _)) (h' _))
      (last_pairs x L _)
  case refine_2 =>
    have a := token_pairs (y + 1) (app [false] (rep (3 * w) [true, false] X''))
    have b := token_pairs x (rep (3 * (y + 1) + 1) [true, false] (ahead w X''))
    simp only [tT, List.append_nil, ← app_app]
    refine Eq.trans ?_ b.symm
    exact congrArg (app (tk x)) a.symm

/-- The same for a regular meeting (`pass_wall`). -/
theorem meet_full (x y z : Nat) {X X' : Tape} (h : Next X X') :
    Next (app (wall ++ tT [x, y, z + 1]) X) (app (tT [x, y + 1]) (app (wall ++ tT [z]) X')) := by
  have h' := (pass_wall x y z).next h
  rwa [List.append_assoc, ← app_app (tT [x, y + 1])] at h'

/-- `n` visits to the right part of the tape. -/
inductive Nexts : Nat → Tape → Tape → Prop
  | zero (R : Tape) : Nexts 0 R R
  | succ {n : Nat} {R R' R'' : Tape} : Next R R' → Nexts n R' R'' → Nexts (n + 1) R R''

theorem nexts_tokens (js : List Nat) {n : Nat} {R R' : Tape} (h : Nexts n R R') :
    Nexts n (app (tT js) R) (app (tT js) R') := by
  induction h with
  | zero => exact .zero _
  | succ p _ ih => exact .succ (next_tokens js p) ih

/-- The tokens `y₁, z₁, y₂, z₂, ..., e`. -/
def flat (e : Nat) : List (Nat × Nat) → List Nat
  | [] => [e]
  | (y, z) :: ps => y :: z :: flat e ps

/-- The tape from the wall on: `some x`, the wall stands in front of `x` and is in step; `none`, it is ahead. -/
def front (e : Nat) (X : Tape) : Option Nat → List (Nat × Nat) → Tape
  | some x, ps => app (wall ++ tT (x :: flat e ps)) X
  | none, [] => ahead e X
  | none, (w, z) :: ps => ahead w (app (tT (z :: flat e ps)) X)

/-- What the wall leaves behind.  Each pair loses one from `z`, if there is one, and the next pair gains it at `y`. -/
def left : Option Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | some x, (y, 0) :: ps => x :: (y + 1) :: left none ps
  | some x, (y, z + 1) :: ps => x :: (y + 1) :: left (some z) ps
  | none, (y, 0) :: ps => 0 :: y :: left none ps
  | none, (y, z + 1) :: ps => 0 :: y :: left (some z) ps

/-- The wall at the end of the word. -/
def final : Option Nat → List (Nat × Nat) → Option Nat
  | s, [] => s
  | _, (_, 0) :: ps => final none ps
  | _, (_, z + 1) :: ps => final (some z) ps

/-- The wall never comes upon three empty tokens in a row, the first of them where it wants to take. -/
def Good : Option Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | some _, (_, 0) :: ps => Good none ps
  | none, (0, 0) :: _ => False
  | none, (_ + 1, 0) :: ps => Good none ps
  | _, (_, z + 1) :: ps => Good (some z) ps

/-- How many visits the rest is ahead. -/
def lead : Option Nat → Nat
  | some _ => 0
  | none => 1

theorem flat_cons (e : Nat) (ps : List (Nat × Nat)) : ∃ w js, flat e ps = w :: js ∧
    ∀ X, front e X none ps = ahead w (app (tT js) X) := by
  cases ps with
  | nil => exact ⟨e, [], rfl, fun _ => rfl⟩
  | cons p ps => exact ⟨p.1, p.2 :: flat e ps, rfl, fun _ => rfl⟩

/-- One visit: the wall crosses a pair, and the rest gets the visits that its new lead asks for. -/
theorem walk_visit (e : Nat) (X : Nat → Tape) (hX : ∀ i, Next (X i) (X (i + 1))) (s : Option Nat) (p : Nat × Nat)
    (ps : List (Nat × Nat)) (h : Good s (p :: ps)) (i : Nat) :
    Next (front e (X (i + lead s)) s (p :: ps))
      (app (tT (left s [p])) (front e (X (i + 1 + lead (final s [p]))) (final s [p]) ps)) ∧ Good (final s [p]) ps := by
  obtain ⟨y, z⟩ := p
  obtain ⟨w, js, hw, hf⟩ := flat_cons e ps
  have cut : ∀ (a : List Nat) (R : Tape), app (tT (a ++ js)) R = app (tT a) (app (tT js) R) := by
    intro a R; rw [tT_append, app_app]
  have hj : ∀ i, Next (app (tT js) (X i)) (app (tT js) (X (i + 1))) := fun i => next_tokens js (hX i)
  match s, y, z, h with
  | some x, y, 0, h =>
    refine ⟨?_, h⟩
    have := meet_empty x y w (hj i) (hj (i + 1))
    show Next (app (wall ++ tT (x :: y :: 0 :: flat e ps)) (X i)) (app (tT [x, y + 1]) (front e (X (i + 1 + 1)) none ps))
    rw [hf, hw, ← app_app, show x :: y :: 0 :: w :: js = [x, y, 0, w] ++ js from rfl, cut, app_app]
    exact this
  | some x, y, z + 1, h =>
    refine ⟨?_, h⟩
    have := meet_full x y z (next_tokens (flat e ps) (hX i))
    have a : ∀ R, app (wall ++ tT (z :: flat e ps)) R = app (wall ++ tT [z]) (app (tT (flat e ps)) R) := by
      intro R; simp only [tT, ← app_app, List.append_nil]
    have b : ∀ R, app (wall ++ tT (x :: y :: (z + 1) :: flat e ps)) R
        = app (wall ++ tT [x, y, z + 1]) (app (tT (flat e ps)) R) := by
      intro R; simp only [tT, ← app_app, List.append_nil]
    show Next (app (wall ++ tT (x :: y :: (z + 1) :: flat e ps)) (X i))
      (app (tT [x, y + 1]) (app (wall ++ tT (z :: flat e ps)) (X (i + 1))))
    rw [a, b]
    exact this
  | none, 0, 0, h => exact h.elim
  | none, y + 1, 0, h =>
    refine ⟨?_, h⟩
    have := stay_ahead y w (hj (i + 1))
    show Next (ahead (y + 1) (app (tT (0 :: flat e ps)) (X (i + 1)))) (app (tT [0, y + 1]) (front e (X (i + 1 + 1)) none ps))
    rw [hf, hw, show 0 :: w :: js = [0, w] ++ js from rfl, cut]
    exact this
  | none, y, z + 1, h =>
    refine ⟨?_, by cases y <;> exact h⟩
    have := catch_up y z (app (tT (flat e ps)) (X (i + 1)))
    show Next (ahead y (app (tT ((z + 1) :: flat e ps)) (X (i + 1))))
      (app (tT [0, y]) (app (wall ++ tT (z :: flat e ps)) (X (i + 1))))
    have a : ∀ (k : Nat) (R : Tape), app (tT (k :: flat e ps)) R = app (tT [k]) (app (tT (flat e ps)) R) := by
      intro k R; simp only [tT, ← app_app, List.append_nil]
    rw [a, ← app_app wall, a, app_app wall, app_app (tT [0, y])]
    simpa only [List.append_assoc] using this

theorem left_cons (s : Option Nat) (p : Nat × Nat) (ps : List (Nat × Nat)) :
    left s (p :: ps) = left s [p] ++ left (final s [p]) ps ∧ final s (p :: ps) = final (final s [p]) ps := by
  obtain ⟨y, z⟩ := p
  cases s <;> cases z <;> exact ⟨rfl, rfl⟩

/-- **Irregular meetings do not disturb the rest**: a wall crosses `2n` tokens in `n` visits, whether some of them are empty
or not, and the rest `X 0, X 1, ...` is then where `n` ordinary visits take it, or one visit further if the last token that
the wall wanted to take from was empty. -/
theorem walk_visits (e : Nat) (X : Nat → Tape) (hX : ∀ i, Next (X i) (X (i + 1))) (ps : List (Nat × Nat)) :
    ∀ (s : Option Nat) (i : Nat), Good s ps → Nexts ps.length (front e (X (i + lead s)) s ps)
      (app (tT (left s ps)) (front e (X (i + ps.length + lead (final s ps))) (final s ps) [])) := by
  induction ps with
  | nil => intro s i _; cases s <;> exact .zero _
  | cons p ps ih =>
    intro s i h
    obtain ⟨h1, h2⟩ := walk_visit e X hX s p ps h i
    have h3 := nexts_tokens (left s [p]) (ih (final s [p]) (i + 1) h2)
    obtain ⟨a, b⟩ := left_cons s p ps
    rw [a, b, tT_append, ← app_app, List.length_cons, show i + (ps.length + 1) = i + 1 + ps.length by omega]
    exact .succ h1 h3

#print axioms walk_visits

end H124153
