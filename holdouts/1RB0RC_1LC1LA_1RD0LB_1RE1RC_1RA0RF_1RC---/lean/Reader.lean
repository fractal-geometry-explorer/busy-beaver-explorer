import Law

/-!
# Reading a whole list of words: one theorem for every excursion in state F

`Law.lean` gives the single rules.  Here they are chained by induction over a gap list of **any length** made of the
two words P (gaps 2 2) and Q (gaps 4 2).  The head enters the list in state F with a nonempty block `b + 1` behind it,
reads the list, turns at the first thing that is not P or Q, and comes back onto the block it started from.
`sigma` is what it leaves: P stays P, and Q becomes S P (gaps 1 2 2).

What it turns on decides the tail (`v` is any further gap list, untouched):

* `f_turn`: a gap 1 followed by a gap `g`; the two become one gap `g + 2`.  So `S P` ends as Q and `S S` as T (a gap 3).
* `f_turn_last`: a gap 1 with blank tape after it; it disappears.
* `f_end_run`: blank tape; a new word P is written there.

The table is shared by four holdouts, which start it in the states A, B, D and E; nothing here depends on the start.
-/

namespace H156554

open TM

/-- The two words that state F passes. -/
inductive Word where
  | P | Q
  deriving DecidableEq, Repr

/-- The gaps of a list of words, in front of the gaps `v`. -/
def put : List Word → List Nat → List Nat
  | [], v => v
  | .P :: u, v => 2 :: 2 :: put u v
  | .Q :: u, v => 4 :: 2 :: put u v

/-- What the excursion leaves: P stays, Q becomes S P. -/
def sigma : List Word → List Nat → List Nat
  | [], v => v
  | .P :: u, v => 2 :: 2 :: sigma u v
  | .Q :: u, v => 1 :: 2 :: 2 :: sigma u v

/-- The blocks that a list of words turns into on the way out, nearest the head first. -/
def image : List Word → List Nat → List Nat
  | [], L => L
  | .P :: u, L => image u (5 :: L)
  | .Q :: u, L => image u (2 :: 4 :: L)

/-- `c` reaches `d` in some number of steps. -/
def Reaches (c d : Config) : Prop := ∃ n, steps n c = some d

theorem Reaches.trans {a b c : Config} : Reaches a b → Reaches b c → Reaches a c := by
  rintro ⟨n, h⟩ ⟨m, k⟩
  exact ⟨n + m, TM.steps_seq H156554.trans h k⟩

/-- Return onto a block 5 that has just been entered: the word P. -/
theorem back_P (L : List Nat) (b : Nat) (G : List Nat) (X Y : Tape) :
    Reaches (bc ((b + 1) :: L) 4 1 G X Y) (bc L b 1 (2 :: 2 :: G) X Y) :=
  .trans ⟨_, b_triple _ 1 1 G X Y⟩ ⟨_, b_one L b 1 _ X Y⟩

/-- Return onto a block 2 that has just been entered, with a 4 behind it: the words S P. -/
theorem back_Q (L : List Nat) (b : Nat) (G : List Nat) (X Y : Tape) :
    Reaches (bc (4 :: (b + 1) :: L) 1 1 G X Y) (bc L b 1 (1 :: 2 :: 2 :: G) X Y) :=
  .trans ⟨_, b_one _ 3 1 G X Y⟩ (.trans ⟨_, b_triple _ 0 1 _ X Y⟩ ⟨_, b_zero L b 1 _ X Y⟩)

/-- State F reads any list of words P, Q; the configuration behind it is the image of the list. -/
theorem f_read (u : List Word) (L : List Nat) (g : Nat) (v : List Nat) (X Y : Tape) :
    ∀ a w, put u (g :: v) = a :: w → Reaches (rc .F L 0 a w X Y) (rc .F (image u L) 0 g v X Y) := by
  induction u generalizing L with
  | nil => intro a w h; cases h; exact ⟨0, rfl⟩
  | cons x u ih =>
    intro a w h
    obtain ⟨a', w', e⟩ : ∃ a' w', put u (g :: v) = a' :: w' := by
      cases u with
      | nil => exact ⟨_, _, rfl⟩
      | cons y u => cases y <;> exact ⟨_, _, rfl⟩
    cases x <;> simp only [put, e] at h <;> cases h
    · exact .trans ⟨_, pair_f L a' w' X Y⟩ (ih _ a' w' e)
    · exact .trans ⟨_, long_f L a' w' X Y⟩ (ih _ a' w' e)

/-- The way back: if the head can come back onto the nearest block of the image with the gaps `G` ahead, it comes back
over the whole image, writing `sigma u`. -/
theorem f_back (u : List Word) (X Y : Tape) (G : List Nat) {c : Config}
    (L : List Nat) (b : Nat)
    (turn : ∀ L' b', image u ((b + 1) :: L) = (b' + 1) :: L' → Reaches c (bc L' b' 1 G X Y)) :
    Reaches c (bc L b 1 (sigma u G) X Y) := by
  induction u generalizing L b with
  | nil => exact turn L b rfl
  | cons x u ih =>
    cases x
    · exact .trans (ih ((b + 1) :: L) 4 turn) (back_P L b _ X Y)
    · exact .trans (ih (4 :: (b + 1) :: L) 1 turn) (back_Q L b _ X Y)

/-- The image of a list of words on top of a nonempty block starts with a nonempty block. -/
theorem image_pos (u : List Word) (L : List Nat) (b : Nat) :
    ∃ b' L', image u ((b + 1) :: L) = (b' + 1) :: L' := by
  induction u generalizing L b with
  | nil => exact ⟨b, L, rfl⟩
  | cons x u ih => cases x <;> exact ih _ _

/-- **Excursion in F, turning on a gap 1.**  Over any list `u` of words P, Q, then a gap 1, a gap `g` and any gaps
`v`: the head comes back onto its block, `u` has become `sigma u`, and the gaps 1 and `g` have merged into `g + 2`. -/
theorem f_turn (u : List Word) (L : List Nat) (b g : Nat) (v : List Nat) (X Y : Tape) (a : Nat) (w : List Nat)
    (h : put u (1 :: g :: v) = a :: w) :
    Reaches (rc .F ((b + 1) :: L) 0 a w X Y) (bc L b 1 (sigma u ((g + 2) :: v)) X Y) := by
  refine f_back u X Y _ L b fun L' b' e => ?_
  refine .trans (f_read u _ 1 (g :: v) X Y a w h) ?_
  rw [e]
  exact .trans ⟨_, f_step _ 0 0 _ X Y⟩ (.trans ⟨_, c_turn0 _ 1 g v X Y⟩ ⟨_, b_one L' b' (g + 1) v X Y⟩)

/-- The same when the gap 1 is the last one: it disappears. -/
theorem f_turn_last (u : List Word) (L : List Nat) (b : Nat) (X : Tape) (a : Nat) (w : List Nat)
    (h : put u [1] = a :: w) :
    Reaches (rc .F ((b + 1) :: L) 0 a w X blank) (bc L b 1 (sigma u []) X blank) := by
  refine f_back u X blank _ L b fun L' b' e => ?_
  refine .trans (f_read u _ 1 [] X blank a w h) ?_
  rw [e]
  exact .trans ⟨_, f_step _ 0 0 _ X blank⟩ (.trans ⟨_, c_turn0_last _ 1 X⟩ ⟨_, b_one_inf L' b' X⟩)

/-- `f_read` when the list is the whole rest of the tape: the head comes out on blank tape, still in F. -/
theorem f_read_end (u : List Word) (L : List Nat) (X : Tape) :
    ∀ a w, put u [] = a :: w → Reaches (rc .F L 0 a w X blank) (rce .F (image u L) 0 X) := by
  induction u generalizing L with
  | nil => intro a w h; cases h
  | cons x u ih =>
    intro a w h
    cases u with
    | nil =>
      cases x <;> cases h
      · exact .trans ⟨_, f_step _ 0 1 _ X blank⟩ (.trans ⟨_, c_gap1 _ 1 2 [] X blank⟩ ⟨_, c_gap2_last _ 3 X⟩)
      · exact .trans ⟨_, f_step _ 0 3 _ X blank⟩ (.trans ⟨_, c_gap3 _ 1 2 [] X blank⟩ ⟨_, c_gap2_last _ 0 X⟩)
    | cons y u =>
      obtain ⟨a', w', e⟩ : ∃ a' w', put (y :: u) [] = a' :: w' := by cases y <;> exact ⟨_, _, rfl⟩
      cases x <;> simp only [put] at h e <;> simp only [e] at h <;> cases h
      · exact .trans ⟨_, pair_f L a' w' X blank⟩ (ih _ a' w' e)
      · exact .trans ⟨_, long_f L a' w' X blank⟩ (ih _ a' w' e)

/-- **Excursion in F to the end of the tape.**  The list `u` is all there is before the blank tape: the head goes to
the end, writes a new word P there, and comes back; `u` has become `sigma u`. -/
theorem f_end_run (u : List Word) (L : List Nat) (b : Nat) (X : Tape) (a : Nat) (w : List Nat)
    (h : put u [] = a :: w) :
    Reaches (rc .F ((b + 1) :: L) 0 a w X blank) (bc L b 1 (sigma u [2, 2]) X blank) := by
  refine f_back u X blank _ L b fun L' b' e => ?_
  refine .trans (f_read_end u _ X a w h) ?_
  rw [e]
  exact .trans ⟨_, f_end _ 0 X⟩ (.trans ⟨_, c_end _ 1 X⟩ (.trans ⟨_, b_zero_inf _ 4 X⟩ (back_P L' b' [] X blank)))

/-- The case used most: `S P` after the list ends as Q. -/
theorem f_turn_SP (u : List Word) (L : List Nat) (b : Nat) (v : List Nat) (X Y : Tape) (a : Nat) (w : List Nat)
    (h : put u (1 :: 2 :: 2 :: v) = a :: w) :
    Reaches (rc .F ((b + 1) :: L) 0 a w X Y) (bc L b 1 (sigma u (put [.Q] v)) X Y) :=
  f_turn u L b 2 (2 :: v) X Y a w h

/-- The dangerous case: a gap 1 directly before a word Q.  The head comes back leaving a gap **6**, which is not in
any of the words. -/
theorem f_turn_SQ (u : List Word) (L : List Nat) (b : Nat) (v : List Nat) (X Y : Tape) (a : Nat) (w : List Nat)
    (h : put u (1 :: 4 :: 2 :: v) = a :: w) :
    Reaches (rc .F ((b + 1) :: L) 0 a w X Y) (bc L b 1 (sigma u (6 :: 2 :: v)) X Y) :=
  f_turn u L b 4 (2 :: v) X Y a w h

end H156554
