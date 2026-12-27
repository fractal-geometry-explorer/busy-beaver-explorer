import OneWall

/-!
# Two walls that were sent together, for tokens of every size

Two walls with nothing between them are `both` in step, or the left one is `late` in front of one in step, or both are `apart`.
`Move2` lists what they do with the next tokens: what they leave, and how they go on, as two walls or as `one`.

* `Move2.sound`: the machine does this, whatever follows.
* **`only_trouble_two`**: with six tokens in front of them two walls can always move, but for one case: `N 0 U` in front of an empty token,
  if the next two are not `0` and one that is not empty.
* **`two_walls_short`**: as long as they move, they leave at most three empty tokens in a row, whatever the row.
* **`then_one_wall`**: if they have become one wall, there are still at most five in a row, as long as that one stays one wall.
-/

namespace H124153

open TM

inductive Pair
  | both
  | late (w : Nat)
  | apart (w v : Nat)
  | one (f : Form)

def Pair.on : Pair → Tape → Tape
  | both, R => app wall (app wall R)
  | late w, R => ahead w (app wall R)
  | apart w v, R => ahead (w + 1) (ahead v R)
  | one f, R => f.on R

/-- `Move2 p l out p' l'`: the walls `p` in front of the tokens `l` leave `out`, and `p'` stands in front of `l'`. -/
inductive Move2 : Pair → List Nat → List Nat → Pair → List Nat → Prop
  | full (x y u : Nat) (l : List Nat) : Move2 .both (x :: y :: (u + 2) :: l) [x, y + 2] .both (u :: l)
  | oneFull (x y d u : Nat) (l : List Nat) : Move2 .both (x :: y :: 1 :: d :: (u + 1) :: l) [x, y + 2] (.late (d + 1)) (u :: l)
  | oneEmpty (x y d v : Nat) (l : List Nat) : Move2 .both (x :: y :: 1 :: d :: 0 :: v :: l) [x, y + 2] (.apart d v) l
  | emptyFull (x y d u : Nat) (l : List Nat) : Move2 .both (x :: y :: 0 :: d :: (u + 1) :: l) [x, y + 2] (.late d) (u :: l)
  | emptyEmpty (x y d v : Nat) (l : List Nat) : Move2 .both (x :: y :: 0 :: (d + 1) :: 0 :: v :: l) [x, y + 2] (.apart d v) l
  | merge (x y v : Nat) (l : List Nat) : Move2 .both (x :: y :: 0 :: 0 :: 0 :: v :: l) [x, y + 2, 0, 0] (.one (.ahead v)) l
  | take (w u : Nat) (l : List Nat) : Move2 (.late w) ((u + 1) :: l) [0, w] .both (u :: l)
  | lateFull (w d u : Nat) (l : List Nat) : Move2 (.late (w + 1)) (0 :: d :: (u + 1) :: l) [0, w + 1] (.late (d + 1)) (u :: l)
  | lateEmpty (w d v : Nat) (l : List Nat) : Move2 (.late (w + 1)) (0 :: d :: 0 :: v :: l) [0, w + 1] (.apart d v) l
  | lose (u : Nat) (l : List Nat) : Move2 (.late 0) (0 :: 0 :: (u + 1) :: l) [2] (.one (.ahead 0)) (0 :: u :: l)
  | apartFull (w v u : Nat) (l : List Nat) : Move2 (.apart w v) ((u + 1) :: l) [0, w + 1] (.late v) (u :: l)
  | apartEmpty (w v u : Nat) (l : List Nat) : Move2 (.apart w (v + 1)) (0 :: u :: l) [0, w + 1] (.apart v u) l
  | apartMerge (w u : Nat) (l : List Nat) : Move2 (.apart w 0) (0 :: u :: l) [0, w + 1, 0, 0] (.one (.ahead u)) l

/-! ## The moves of the machine -/

theorem tokens_cons (a : Nat) (l : List Nat) (X : Tape) : app (tT (a :: l)) X = app (tk a) (app (tT l) X) := by
  rw [tT, ← app_app]

theorem next_cons (a : Nat) {R R' : Tape} (h : Next R R') : Next (app (tk a) R) (app (tk a) R') := by
  have h := next_tokens [a] h
  rwa [tokens_cons, tokens_cons] at h

theorem front_step (u : Nat) (R : Tape) : Front (app (tk (u + 1)) R) (app wall (app (tk u) R)) := front_take 0 u R

theorem front_two (u : Nat) (R : Tape) : Front (app wall (app (tk (u + 1)) R)) (app wall (app wall (app (tk u) R))) := front_take 1 u R

theorem front_none (z : Nat) {R Z : Tape} (h : Next R (app (tk z) Z)) : Front (app (tk 0) R) (ahead z Z) := front_empty 0 z h (.zero _)

theorem front_wall_none (z : Nat) {R Z V : Tape} (h : Next R (app (tk z) Z)) (h' : Front Z V) :
    Front (app wall (app (tk 0) R)) (ahead (z + 1) V) := front_empty 1 z h (.succ h' (.zero _))

/-- `N 0` in front of an empty token: the wall is turned round. -/
theorem front_mirror (v : Nat) {X X' : Tape} (h : Next X X') : Front (ahead 0 (app (tk 0) (app (tk v) X))) (mirrored v X') :=
  (turn_crash (reg_token (next_cons v h))).front

/-- A visit to two walls in step. -/
theorem visit_both (x y : Nat) {l : List Nat} {X R V V' : Tape} (h : Next (app (tT l) X) R) (h1 : Front R V) (h2 : Front V V') :
    Next (app wall (app wall (app (tT (x :: y :: l)) X))) (app (tT [x, y + 2]) V') := by
  have h := trip_walls 1 x y (next_cons y h) (.succ h1 (.succ h2 (.zero _)))
  rw [← tokens_cons, ← tokens_cons] at h
  rw [tokens_cons x [y + 2], tokens_cons (y + 2) []]
  exact h

/-- Two walls of which one is lost. -/
theorem lose_wall (u : Nat) {X X' : Tape} (h : Next X X') :
    Next (ahead 0 (app wall (app (tT [0, 0, u + 1]) X))) (app (tT [2]) (ahead 0 (app (tT [0, u]) X'))) := by
  have r := reg_wall (reg_token (next_cons 0 (next_cons (u + 1) h))) (front_step u X')
  have f : Front (app wall (app [true, true, false] (app (tk u) X'))) (ahead 0 (app (tk 0) (app (tk u) X'))) := by
    rw [token_cells u]; exact ⟨31, fun _ => rfl⟩
  have h := next_crash (Z := app [true, true, false] (app (tk u) X')) r (.succ f (.zero _))
  simp only [tokens_cons]
  exact h

/-- A wall that is ahead, in front of a token that is not empty. -/
theorem front_ahead_take (w u : Nat) (R : Tape) : Front (ahead w (app (tk (u + 1)) R)) (ahead w (app wall (app (tk u) R))) := by
  cases w with
  | zero => exact front_ahead_zero 0 u R
  | succ w => exact front_ahead w (front_step u R)

/-- The wall that has been turned round is one wall again after one more visit. -/
theorem then_mirror (a b v : Nat) {R X : Tape} (h : Next R (app (tT [a, b]) (mirrored v X))) :
    Nexts 2 R (app (tT [a, b, 0, 0]) (ahead v X)) := by
  have h' := next_tokens [a, b] (mirror v X)
  rw [app_app, ← tT_append] at h'
  exact .succ h (.succ h' (.zero _))

theorem Move2.sound {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) {p p' : Pair} {l out l' : List Nat} (h : Move2 p l out p' l') :
    ∃ k j, Nexts k (p.on (app (tT l) (X 0))) (app (tT out) (p'.on (app (tT l') (X j)))) := by
  have go : ∀ (l : List Nat) (i : Nat), Next (app (tT l) (X i)) (app (tT l) (X (i + 1))) := fun l i => next_tokens l (hX i)
  have goes : ∀ (a : Nat) (l : List Nat) (i : Nat), Next (app (tT (a :: l)) (X i)) (app (tk a) (app (tT l) (X (i + 1)))) := by
    intro a l i; have h := go (a :: l) i; rwa [tokens_cons a l (X (i + 1))] at h
  cases h with
  | full x y u l =>
    refine ⟨1, 1, .one ?_⟩
    simp only [Pair.on, tokens_cons u]
    exact visit_both x y (goes (u + 2) l 0) (front_step (u + 1) _) (front_two u _)
  | oneFull x y d u l =>
    refine ⟨1, 2, .one ?_⟩
    simp only [Pair.on, tokens_cons u]
    exact visit_both x y (goes 1 _ 0) (front_step 0 _)
      (front_wall_none d (goes d _ 1) (by rw [tokens_cons (u + 1) l]; exact front_step u _))
  | oneEmpty x y d v l =>
    refine ⟨1, 3, .one ?_⟩
    exact visit_both x y (goes 1 _ 0) (front_step 0 _)
      (front_wall_none d (goes d _ 1) (by rw [tokens_cons]; exact front_none v (goes v l' 2)))
  | emptyFull x y d u l =>
    refine ⟨1, 2, .one ?_⟩
    simp only [Pair.on, tokens_cons u]
    exact visit_both x y (goes 0 _ 0) (front_none d (goes d _ 1)) (by rw [tokens_cons (u + 1) l]; exact front_ahead_take d u _)
  | emptyEmpty x y d v l =>
    refine ⟨1, 3, .one ?_⟩
    exact visit_both x y (goes 0 _ 0) (front_none (d + 1) (goes (d + 1) _ 1))
      (front_ahead d (by rw [tokens_cons]; exact front_none v (goes v l' 2)))
  | merge x y v l =>
    refine ⟨2, 3, then_mirror x (y + 2) v ?_⟩
    refine visit_both x y (goes 0 _ 0) (front_none 0 (goes 0 _ 1)) ?_
    rw [tokens_cons, tokens_cons]
    exact front_mirror v (go l' 2)
  | take w u l =>
    refine ⟨1, 0, .one ?_⟩
    simp only [Pair.on, tokens_cons (u + 1), tokens_cons u]
    cases w with
    | zero => exact trip_ahead_zero 1 u _
    | succ w => exact trip_ahead w (front_two u _)
  | lateFull w d u l =>
    refine ⟨1, 1, .one ?_⟩
    simp only [Pair.on, tokens_cons 0 (d :: _), tokens_cons u]
    exact trip_ahead w (front_wall_none d (goes d _ 0) (by rw [tokens_cons (u + 1) l]; exact front_step u _))
  | lateEmpty w d v l =>
    refine ⟨1, 2, .one ?_⟩
    simp only [Pair.on, tokens_cons 0 (d :: _)]
    exact trip_ahead w (front_wall_none d (goes d _ 0) (by rw [tokens_cons]; exact front_none v (goes v l' 1)))
  | lose u l =>
    refine ⟨1, 1, .one ?_⟩
    have h := lose_wall u (go l 0)
    rwa [← cut_tokens, ← cut_tokens] at h
  | apartFull w v u l =>
    refine ⟨1, 0, .one ?_⟩
    simp only [Pair.on, tokens_cons (u + 1), tokens_cons u]
    exact trip_ahead w (front_ahead_take v u _)
  | apartEmpty w v u l =>
    refine ⟨1, 1, .one ?_⟩
    simp only [Pair.on, tokens_cons 0 (u :: _)]
    exact trip_ahead w (front_ahead v (front_none u (goes u l' 0)))
  | apartMerge w u l =>
    refine ⟨2, 1, then_mirror 0 (w + 1) u ?_⟩
    simp only [Pair.on, tokens_cons 0 (u :: _), tokens_cons u]
    exact trip_ahead w (front_mirror u (go l' 0))

/-- Any number of moves; once the two walls are `one`, there are no more. -/
inductive Moves2 : Pair → List Nat → List Nat → Pair → List Nat → Prop
  | none (p : Pair) (l : List Nat) : Moves2 p l [] p l
  | more {p p' p'' : Pair} {l l' l'' out out' : List Nat} : Move2 p l out p' l' → Moves2 p' l' out' p'' l'' → Moves2 p l (out ++ out') p'' l''

theorem Moves2.sound {p p' : Pair} {l out l' : List Nat} (h : Moves2 p l out p' l') :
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

/-- **The only place where two walls can do something else.** -/
theorem only_trouble_two (p : Pair) (hp : ∀ f, p ≠ .one f) (a b c d e g : Nat) (l : List Nat) :
    (∃ out p' l', Move2 p (a :: b :: c :: d :: e :: g :: l) out p' l') ∨ (p = .late 0 ∧ a = 0 ∧ ¬(b = 0 ∧ c ≠ 0)) := by
  match p, a, b, c, d, e with
  | .one f, _, _, _, _, _ => exact absurd rfl (hp f)
  | .both, a, b, c + 2, d, e => exact .inl ⟨_, _, _, .full a b c _⟩
  | .both, a, b, 1, d, e + 1 => exact .inl ⟨_, _, _, .oneFull a b d e _⟩
  | .both, a, b, 1, d, 0 => exact .inl ⟨_, _, _, .oneEmpty a b d g _⟩
  | .both, a, b, 0, d, e + 1 => exact .inl ⟨_, _, _, .emptyFull a b d e _⟩
  | .both, a, b, 0, d + 1, 0 => exact .inl ⟨_, _, _, .emptyEmpty a b d g _⟩
  | .both, a, b, 0, 0, 0 => exact .inl ⟨_, _, _, .merge a b g _⟩
  | .late w, a + 1, _, _, _, _ => exact .inl ⟨_, _, _, .take w a _⟩
  | .late (w + 1), 0, b, c + 1, _, _ => exact .inl ⟨_, _, _, .lateFull w b c _⟩
  | .late (w + 1), 0, b, 0, d, _ => exact .inl ⟨_, _, _, .lateEmpty w b d _⟩
  | .late 0, 0, 0, c + 1, _, _ => exact .inl ⟨_, _, _, .lose c _⟩
  | .late 0, 0, 0, 0, _, _ => exact .inr ⟨rfl, rfl, fun h => h.2 rfl⟩
  | .late 0, 0, b + 1, _, _, _ => exact .inr ⟨rfl, rfl, fun h => Nat.succ_ne_zero b h.1⟩
  | .apart w v, a + 1, _, _, _, _ => exact .inl ⟨_, _, _, .apartFull w v a _⟩
  | .apart w (v + 1), 0, b, _, _, _ => exact .inl ⟨_, _, _, .apartEmpty w v b _⟩
  | .apart w 0, 0, b, _, _, _ => exact .inl ⟨_, _, _, .apartMerge w b _⟩

/-! ## Empty tokens in a row -/

/-- The empty tokens in a row at the end, if there were `c` before; `none` if there are more than three at some place. -/
def three : Nat → List Nat → Option Nat
  | c, [] => some c
  | c, 0 :: l => if c < 3 then three (c + 1) l else none
  | _, (_ + 1) :: l => three 0 l

theorem three_append : ∀ (l l' : List Nat) (c : Nat), three c (l ++ l') = (three c l).bind fun e => three e l'
  | [], _, _ => rfl
  | 0 :: l, l', c => by
    show (if c < 3 then three (c + 1) (l ++ l') else none) = (if c < 3 then three (c + 1) l else none).bind _
    by_cases z : c < 3
    · rw [ite_eq_left z, ite_eq_left z]; exact three_append l l' _
    · rw [ite_eq_right z, ite_eq_right z]; rfl
  | (_ + 1) :: l, l', _ => three_append l l' 0

theorem three_five : ∀ (l : List Nat) (c : Nat) {e : Nat}, three c l = some e → five c l = some e
  | [], _, _, h => h
  | 0 :: l, c, e, h => by
    have h : (if c < 3 then three (c + 1) l else none) = some e := h
    show (if c < 5 then five (c + 1) l else none) = some e
    by_cases z : c < 3
    · rw [ite_eq_left z] at h
      rw [ite_eq_left (by omega)]; exact three_five l _ h
    · rw [ite_eq_right z] at h; cases h
  | (_ + 1) :: l, _, _, h => three_five l 0 h

/-- So many empty tokens in a row can stand right in front of the walls. -/
def Pair.room : Pair → Nat
  | both => 2
  | late _ => 0
  | apart _ _ => 0
  | one f => f.room

theorem Move2.short {p p' : Pair} {l out l' : List Nat} (h : Move2 p l out p' l') {c : Nat} (hc : c ≤ p.room) : ∃ e, three c out = some e ∧ e ≤ p'.room := by
  have two : ∀ x y s, c ≤ 2 → three c (x :: (y + 1) :: s) = three 0 s := by
    intro x y s hc
    cases x with
    | zero => show (if c < 3 then _ else _) = _; rw [ite_eq_left (by omega)]; rfl
    | succ x => rfl
  cases h with
  | full x y | oneFull x y | oneEmpty x y | emptyFull x y | emptyEmpty x y => exact ⟨0, two x (y + 1) [] hc, Nat.zero_le _⟩
  | merge x y => exact ⟨2, two x (y + 1) [0, 0] hc, Nat.le_refl _⟩
  | take w =>
    obtain rfl : c = 0 := Nat.le_zero.1 hc
    cases w with
    | zero => exact ⟨2, rfl, Nat.le_refl _⟩
    | succ w => exact ⟨0, rfl, Nat.zero_le _⟩
  | lose => exact ⟨0, rfl, Nat.zero_le _⟩
  | lateFull w | lateEmpty w | apartFull w | apartEmpty w => exact ⟨0, two 0 w [] (Nat.le_trans hc (Nat.zero_le _)), Nat.zero_le _⟩
  | apartMerge w => exact ⟨2, two 0 w [0, 0] (Nat.le_trans hc (Nat.zero_le _)), Nat.le_refl _⟩

/-- **As long as two walls move like this, they leave at most three empty tokens in a row**, for tokens of every size and rows of every length. -/
theorem two_walls_short {p p' : Pair} {l out l' : List Nat} (h : Moves2 p l out p' l') :
    ∀ {c : Nat}, c ≤ p.room → ∃ e, three c out = some e ∧ e ≤ p'.room := by
  induction h with
  | none p l => exact fun hc => ⟨_, rfl, hc⟩
  | more m _ ih =>
    intro c hc
    obtain ⟨e, h1, h2⟩ := m.short hc
    obtain ⟨e', h3, h4⟩ := ih h2
    exact ⟨e', by rw [three_append, h1]; exact h3, h4⟩

/-- **If they become one wall**, there are at most five in a row in all that is left, as long as that wall stays one. -/
theorem then_one_wall {p : Pair} {f f' : Form} {l out l' out' l'' : List Nat} (h : Moves2 p l out (.one f) l') (h' : Moves f l' out' f' l'') :
    ∃ e, five 0 (out ++ out') = some e := by
  obtain ⟨e, h1, h2⟩ := two_walls_short h (Nat.zero_le _)
  obtain ⟨e', h3, _⟩ := one_wall_short h' h2
  exact ⟨e', by rw [five_append, three_five _ _ h1]; exact h3⟩

/-- Three do come up. -/
example : Moves2 .both [0, 0, 0, 0, 2, 5, 2] [0, 2, 0, 0, 0, 7] .both [0] :=
  .more (.emptyFull 0 0 0 1 [5, 2]) (.more (.take 0 0 [5, 2]) (.more (.full 0 5 0 []) (.none _ _)))

#print axioms Moves2.sound
#print axioms only_trouble_two
#print axioms two_walls_short
#print axioms then_one_wall

end H124153
