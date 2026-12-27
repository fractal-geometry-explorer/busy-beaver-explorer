import Stretch

/-!
# A wall as long as it stays one wall, for tokens of every size

A single wall is in step (`U`) or ahead (`N w`).  `Move` lists what it does with the next tokens: what it leaves, and how it goes on.

* `Move.sound`: the machine does this, whatever follows.
* **`only_trouble`**: with four tokens in front of it a wall can always move, but for one case: `N 0` in front of an empty token and one that is not empty.
  Only there one wall can become several; with a token 1 it does so at once (`splits`).
* **`one_wall_short`**: as long as it moves, the wall leaves at most five empty tokens in a row, whatever the row.
-/

namespace H124153

open TM Piece

inductive Form
  | step
  | ahead (w : Nat)

def Form.on : Form → Tape → Tape
  | step, R => app wall R
  | ahead w, R => H124153.ahead w R

/-- `Move f l out f' l'`: the wall `f` in front of the tokens `l` leaves `out`, and `f'` stands in front of `l'`. -/
inductive Move : Form → List Nat → List Nat → Form → List Nat → Prop
  | full (x y z : Nat) (l : List Nat) : Move .step (x :: y :: (z + 1) :: l) [x, y + 1] .step (z :: l)
  | empty (x y w : Nat) (l : List Nat) : Move .step (x :: y :: 0 :: w :: l) [x, y + 1] (.ahead w) l
  | take (w z : Nat) (l : List Nat) : Move (.ahead w) ((z + 1) :: l) [0, w] .step (z :: l)
  | stay (w v : Nat) (l : List Nat) : Move (.ahead (w + 1)) (0 :: v :: l) [0, w + 1] (.ahead v) l
  | cross (v : Nat) (l : List Nat) : Move (.ahead 0) (0 :: 0 :: v :: l) [1, 0, 0] (.ahead v) l

theorem cut_tokens (a b : List Nat) (R : Tape) : app (tT (a ++ b)) R = app (tT a) (app (tT b) R) := by rw [tT_append, app_app]

theorem Move.sound {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) {f f' : Form} {l out l' : List Nat} (h : Move f l out f' l') :
    ∃ k j, Nexts k (f.on (app (tT l) (X 0))) (app (tT out) (f'.on (app (tT l') (X j)))) := by
  cases h with
  | full x y z l =>
    refine ⟨1, 1, ?_⟩
    have h := meet_full x y z (next_tokens l (hX 0))
    rw [← app_app, ← app_app] at h
    rw [show x :: y :: (z + 1) :: l = [x, y, z + 1] ++ l from rfl, show z :: l = [z] ++ l from rfl, cut_tokens, cut_tokens]
    exact .one h
  | empty x y w l =>
    refine ⟨1, 2, ?_⟩
    have h := meet_empty x y w (next_tokens l' (hX 0)) (next_tokens l' (hX 1))
    rw [← app_app] at h
    rw [show x :: y :: 0 :: w :: l' = [x, y, 0, w] ++ l' from rfl, cut_tokens]
    exact .one h
  | take w z l =>
    refine ⟨1, 0, ?_⟩
    have h := catch_up w z (app (tT l) (X 0))
    rw [← app_app, ← app_app] at h
    rw [show (z + 1) :: l = [z + 1] ++ l from rfl, show z :: l = [z] ++ l from rfl, cut_tokens, cut_tokens]
    exact .one h
  | stay w v l =>
    refine ⟨1, 1, ?_⟩
    rw [show 0 :: v :: l' = [0, v] ++ l' from rfl, cut_tokens]
    exact .one (stay_ahead w v (next_tokens l' (hX 0)))
  | cross v l =>
    refine ⟨2, 1, ?_⟩
    rw [show 0 :: 0 :: v :: l' = [0, 0, v] ++ l' from rfl, cut_tokens]
    exact crash v (next_tokens l' (hX 0))

/-- Any number of moves. -/
inductive Moves : Form → List Nat → List Nat → Form → List Nat → Prop
  | none (f : Form) (l : List Nat) : Moves f l [] f l
  | more {f f' f'' : Form} {l l' l'' out out' : List Nat} : Move f l out f' l' → Moves f' l' out' f'' l'' → Moves f l (out ++ out') f'' l''

theorem Moves.sound {f f' : Form} {l out l' : List Nat} (h : Moves f l out f' l') :
    ∀ {X : Nat → Tape}, (∀ i, Next (X i) (X (i + 1))) → ∃ k j, Nexts k (f.on (app (tT l) (X 0))) (app (tT out) (f'.on (app (tT l') (X j)))) := by
  induction h with
  | none f l => exact fun _ => ⟨0, 0, .zero _⟩
  | more m _ ih =>
    intro X hX
    obtain ⟨k, j, h1⟩ := m.sound hX
    obtain ⟨k', j', h2⟩ := ih (X := fun i => X (j + i)) fun i => hX (j + i)
    refine ⟨k + k', j + j', ?_⟩
    rw [cut_tokens]
    exact h1.trans (nexts_tokens _ h2)

/-- **The only place where a wall can stop being one wall.** -/
theorem only_trouble (f : Form) (a b c d : Nat) (l : List Nat) :
    (∃ out f' l', Move f (a :: b :: c :: d :: l) out f' l') ∨ ∃ v, f = .ahead 0 ∧ a = 0 ∧ b = v + 1 := by
  match f, a, b, c with
  | .step, a, b, 0 => exact .inl ⟨_, _, _, .empty a b d l⟩
  | .step, a, b, c + 1 => exact .inl ⟨_, _, _, .full a b c (d :: l)⟩
  | .ahead w, a + 1, b, c => exact .inl ⟨_, _, _, .take w a (b :: c :: d :: l)⟩
  | .ahead (w + 1), 0, b, c => exact .inl ⟨_, _, _, .stay w b (c :: d :: l)⟩
  | .ahead 0, 0, 0, c => exact .inl ⟨_, _, _, .cross c (d :: l)⟩
  | .ahead 0, 0, v + 1, c => exact .inr ⟨v, rfl, rfl, rfl⟩

/-- With a token 1 there are two walls after one visit. -/
theorem splits (w : Nat) {X X' : Tape} (h : Next X X') :
    Next (Form.on (.ahead 0) (app (tT [0, 1, w]) X)) (app (tT [2]) (Form.on (.ahead 0) (Form.on (.ahead w) X'))) := crash_one w h

/-- The empty tokens in a row at the end, if there were `c` before; `none` if there are more than five at some place. -/
def five : Nat → List Nat → Option Nat
  | c, [] => some c
  | c, 0 :: l => if c < 5 then five (c + 1) l else none
  | _, (_ + 1) :: l => five 0 l

theorem five_append : ∀ (l l' : List Nat) (c : Nat), five c (l ++ l') = (five c l).bind fun e => five e l'
  | [], _, _ => rfl
  | 0 :: l, l', c => by
    show (if c < 5 then five (c + 1) (l ++ l') else none) = (if c < 5 then five (c + 1) l else none).bind _
    by_cases z : c < 5
    · rw [ite_eq_left z, ite_eq_left z]; exact five_append l l' _
    · rw [ite_eq_right z, ite_eq_right z]; rfl
  | (_ + 1) :: l, l', _ => five_append l l' 0

/-- So many empty tokens in a row can stand right in front of a wall. -/
def Form.room : Form → Nat
  | step => 4
  | ahead _ => 2

theorem Move.short {f f' : Form} {l out l' : List Nat} (h : Move f l out f' l') {c : Nat} (hc : c ≤ f.room) : ∃ e, five c out = some e ∧ e ≤ f'.room := by
  have begin_step : ∀ x y, c ≤ 4 → five c [x, y + 1] = some 0 := by
    intro x y hc
    cases x with
    | zero => show (if c < 5 then _ else _) = _; rw [ite_eq_left (by omega)]; rfl
    | succ x => rfl
  cases h with
  | full x y z l => exact ⟨0, begin_step x y hc, Nat.zero_le _⟩
  | empty x y w l => exact ⟨0, begin_step x y hc, Nat.zero_le _⟩
  | take w z l =>
    have hc : c ≤ 2 := hc
    cases w with
    | zero =>
      refine ⟨c + 2, ?_, by show c + 2 ≤ 4; omega⟩
      show (if c < 5 then (if c + 1 < 5 then _ else _) else _) = _
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
    | succ w => exact ⟨0, begin_step 0 w (by omega), Nat.zero_le _⟩
  | stay w v l => exact ⟨0, begin_step 0 w (Nat.le_trans (show c ≤ 2 from hc) (by decide)), Nat.zero_le _⟩
  | cross v l => exact ⟨2, rfl, Nat.le_refl _⟩

/-- **As long as a wall stays one wall, it leaves at most five empty tokens in a row**, for tokens of every size and rows of every length. -/
theorem one_wall_short {f f' : Form} {l out l' : List Nat} (h : Moves f l out f' l') :
    ∀ {c : Nat}, c ≤ f.room → ∃ e, five c out = some e ∧ e ≤ f'.room := by
  induction h with
  | none f l => exact fun hc => ⟨_, rfl, hc⟩
  | more m _ ih =>
    intro c hc
    obtain ⟨e, h1, h2⟩ := m.short hc
    obtain ⟨e', h3, h4⟩ := ih h2
    exact ⟨e', by rw [five_append, h1]; exact h3, h4⟩

/-- Five do come up. -/
example : Moves (.ahead 0) [0, 0, 0, 1, 7, 1] [1, 0, 0, 0, 0, 0, 8] .step [0] :=
  .more (.cross 0 [1, 7, 1]) (.more (.take 0 0 [7, 1]) (.more (.full 0 7 0 []) (.none _ _)))

#print axioms Moves.sound
#print axioms only_trouble
#print axioms one_wall_short

end H124153
