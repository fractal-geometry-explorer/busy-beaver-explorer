import Pulse

/-!
# 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD: a fast simulator, proved against the Turing machine

The tape is two lists of cells and *blocks*, the head between them.  A block is a list of words (`01`, `011`): right of the head it stands
for the words themselves, left of the head for their images `11`, `100`.  By `right_words` and `left_words` the head crosses a block in one
move, however long it is, and the block does not change; only what it stands for does.  Where the head meets a block in another way, the
block is split and one word at its near end becomes cells.  `next` makes one move and gives the number of steps, `next_sound` says that the
machine makes exactly these steps.  The idea is that of `c/wsim.cpp`, which is not used here.
-/

namespace H126068

open TM

/-! ## Blocks -/

/-- A list of words as a balanced tree of height `h`, so that lists are quickly joined and split.  A leaf is `n + 1` equal words; a node
keeps the steps `a`, `b` that it takes to cross its words to the right and to the left (`Rope.Ok`).  No proof uses the balance. -/
inductive Rope where
  | leaf (w : Bool) (n : Nat)
  | node (h a b : Nat) (l r : Rope)

namespace Rope

def list : Rope → List Bool
  | .leaf w n => List.replicate (n + 1) w
  | .node _ _ _ l r => l.list ++ r.list

@[inline] def ht : Rope → Nat
  | .leaf _ _ => 0
  | .node h _ _ _ _ => h

/-- Steps to the right over the words. -/
@[inline] def a : Rope → Nat
  | .leaf w n => cr w * (n + 1)
  | .node _ a _ _ _ => a

/-- Steps to the left over the words. -/
@[inline] def b : Rope → Nat
  | .leaf w n => cl w * (n + 1)
  | .node _ _ b _ _ => b

def Ok : Rope → Prop
  | .leaf _ _ => True
  | .node _ a b l r => a = l.a + r.a ∧ b = l.b + r.b ∧ l.Ok ∧ r.Ok

theorem leaf_ok (w : Bool) (n : Nat) : (leaf w n).Ok := trivial

@[inline] def node' (l r : Rope) : Rope := .node (max l.ht r.ht + 1) (l.a + r.a) (l.b + r.b) l r

/-- Two trees side by side; two leaves with the same word become one. -/
@[inline] def mk (l r : Rope) : Rope :=
  match l, r with
  | .leaf v m, .leaf w n => if v = w then .leaf v (m + n + 1) else node' (.leaf v m) (.leaf w n)
  | l, r => node' l r

/-- Joins two trees whose heights differ by at most 2. -/
def bal (l r : Rope) : Rope :=
  if l.ht > r.ht + 1 then
    match l with
    | .node _ _ _ a (.node h x y c d) => if a.ht ≥ h then mk a (mk (.node h x y c d) r) else mk (mk a c) (mk d r)
    | l => mk l r
  else if r.ht > l.ht + 1 then
    match r with
    | .node _ _ _ (.node h x y c d) b => if b.ht ≥ h then mk (mk l (.node h x y c d)) b else mk (mk l c) (mk d b)
    | r => mk l r
  else mk l r

def joinR (r : Rope) : Rope → Rope
  | .leaf w n => mk (.leaf w n) r
  | .node h x y a b => if h ≤ r.ht + 1 then mk (.node h x y a b) r else bal a (joinR r b)

def joinL (l : Rope) : Rope → Rope
  | .leaf w n => mk l (.leaf w n)
  | .node h x y a b => if h ≤ l.ht + 1 then mk l (.node h x y a b) else bal (joinL l a) b

def join (l r : Rope) : Rope := if l.ht ≥ r.ht then joinR r l else joinL l r

/-- `t` holds the words of `l` and then those of `r`, and its step counts are right if theirs are. -/
def Is (t l r : Rope) : Prop := t.list = l.list ++ r.list ∧ (l.Ok → r.Ok → t.Ok)

theorem mk_is (l r : Rope) : Is (mk l r) l r := by
  unfold mk
  split
  · split
    · next h => subst h; exact ⟨by simp [list, List.replicate_append_replicate]; omega, fun _ _ => trivial⟩
    · exact ⟨rfl, fun h k => ⟨rfl, rfl, h, k⟩⟩
  · exact ⟨rfl, fun h k => ⟨rfl, rfl, h, k⟩⟩

theorem bal_is (l r : Rope) : Is (bal l r) l r := by
  have h := fun l r => (mk_is l r).1
  have k := fun l r => (mk_is l r).2
  unfold bal
  split
  · split
    · split <;> exact ⟨by simp [h, list], fun o p => k _ _ (by first | exact o.2.2.1 | exact k _ _ o.2.2.1 o.2.2.2.2.2.1)
        (by first | exact k _ _ o.2.2.2 p | exact k _ _ o.2.2.2.2.2.2 p)⟩
    · exact mk_is _ _
  · split
    · split
      · split <;> exact ⟨by simp [h, list], fun o p => k _ _ (by first | exact k _ _ o p.2.2.1 | exact k _ _ o p.2.2.1.2.2.1)
          (by first | exact p.2.2.2 | exact k _ _ p.2.2.1.2.2.2 p.2.2.2)⟩
      · exact mk_is _ _
    · exact mk_is _ _

theorem joinR_is (r l : Rope) : Is (joinR r l) l r := by
  induction l with
  | leaf w n => exact mk_is _ _
  | node h x y a b _ ih =>
    unfold joinR; split
    · exact mk_is _ _
    · exact ⟨by rw [(bal_is _ _).1, ih.1]; simp [list], fun o p => (bal_is _ _).2 o.2.2.1 (ih.2 o.2.2.2 p)⟩

theorem joinL_is (l r : Rope) : Is (joinL l r) l r := by
  induction r with
  | leaf w n => exact mk_is _ _
  | node h x y a b ih _ =>
    unfold joinL; split
    · exact mk_is _ _
    · exact ⟨by rw [(bal_is _ _).1, ih.1]; simp [list], fun o p => (bal_is _ _).2 (ih.2 o p.2.2.1) p.2.2.2⟩

theorem join_is (l r : Rope) : Is (join l r) l r := by
  unfold join; split
  · exact joinR_is r l
  · exact joinL_is l r

end Rope

theorem crs_append (a b : List Bool) : crs (a ++ b) = crs a + crs b := by
  induction a with
  | nil => simp [crs]
  | cons x a ih => simp [crs, ih]; omega

theorem cls_append (a b : List Bool) : cls (a ++ b) = cls a + cls b := by
  induction a with
  | nil => simp [cls]
  | cons x a ih => simp [cls, ih]; omega

theorem Rope.a_eq (t : Rope) (h : t.Ok) : t.a = crs t.list := by
  induction t with
  | leaf w n =>
    show cr w * (n + 1) = crs (List.replicate (n + 1) w)
    generalize n + 1 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, crs, ← ih, Nat.mul_succ]; omega
  | node x a b l r h₁ h₂ => rw [Rope.list, crs_append, ← h₁ h.2.2.1, ← h₂ h.2.2.2]; exact h.1

theorem Rope.b_eq (t : Rope) (h : t.Ok) : t.b = cls t.list := by
  induction t with
  | leaf w n =>
    show cl w * (n + 1) = cls (List.replicate (n + 1) w)
    generalize n + 1 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, cls, ← ih, Nat.mul_succ]
  | node x a b l r h₁ h₂ => rw [Rope.list, cls_append, ← h₁ h.2.2.1, ← h₂ h.2.2.2]; exact h.2.1

/-! ## Configurations -/

/-- An item of the tape: a cell or a block. -/
inductive I where
  | c (b : Bool)
  | w (x : Rope) (ok : x.Ok)

/-- State, items left of the head (nearest first), cell under the head, items right of it (nearest first). -/
structure X where
  q : St
  l : List I
  h : Bool
  r : List I

def RT : List I → Tape
  | [] => blank
  | .c b :: r => cons b (RT r)
  | .w x _ :: r => words x.list (RT r)

def LT : List I → Tape
  | [] => blank
  | .c b :: l => cons b (LT l)
  | .w x _ :: l => images x.list (LT l)

def X.cfg (x : X) : Config := ⟨LT x.l, cons x.h (RT x.r), x.q⟩

@[inline] def pushR (x : Rope) (ok : x.Ok) (r : List I) : List I :=
  match r with
  | .w y ok' :: r => .w (x.join y) ((Rope.join_is x y).2 ok ok') :: r
  | r => .w x ok :: r

@[inline] def pushL (x : Rope) (ok : x.Ok) (l : List I) : List I :=
  match l with
  | .w y ok' :: l => .w (y.join x) ((Rope.join_is y x).2 ok' ok) :: l
  | l => .w x ok :: l

/-- `n` equal words in front of the items `r`. -/
@[inline] def more (w : Bool) (n : Nat) (r : List I) : List I :=
  match n with
  | 0 => r
  | n + 1 => .w (.leaf w n) (Rope.leaf_ok _ _) :: r

/-- The head at the near end of a block on its right, in another state than A: the first word becomes cells. -/
def openR (q : St) (l : List I) : (x : Rope) → x.Ok → List I → X
  | .leaf false n, _, r => ⟨q, l, false, .c true :: more false n r⟩
  | .leaf true n, _, r => ⟨q, l, false, .c true :: .c true :: more true n r⟩
  | .node _ _ _ s t, ok, r => openR q l s ok.2.2.1 (.w t ok.2.2.2 :: r)

/-- The head moves onto the near end of a block on its left: the last image becomes cells. -/
def openL (q : St) (r : List I) : (x : Rope) → x.Ok → List I → X
  | .leaf false n, _, l => ⟨q, .c true :: more false n l, true, r⟩
  | .leaf true n, _, l => ⟨q, .c false :: .c true :: more true n l, false, r⟩
  | .node _ _ _ s t, ok, l => openL q r t ok.2.2.2 (.w s ok.2.2.1 :: l)

/-- The head, in state `q`, comes to the first item on the right after `t` steps. In state A it crosses blocks. -/
def fetchR (q : St) (l : List I) : List I → Nat → X × Nat
  | [], t => (⟨q, l, false, []⟩, t)
  | .c b :: r, t => (⟨q, l, b, r⟩, t)
  | .w x ok :: r, t =>
    match q with
    | .A => fetchR .A (pushL x ok l) r (t + x.a)
    | q => (openR q l x ok r, t)

/-- The head, in state `q`, comes to the first item on the left after `t` steps. -/
@[inline] def fetchL (q : St) (l r : List I) (t : Nat) : X × Nat :=
  match l with
  | [] => (⟨q, [], false, r⟩, t)
  | .c b :: l => (⟨q, l, b, r⟩, t)
  | .w x ok :: l => (openL q r x ok l, t)

/-- State A on a 0: a word is crossed, or one or two steps. -/
@[inline] def moveA0 (l r : List I) : X × Nat :=
  match r with
  | .c true :: .c true :: r => fetchR .A (pushL (.leaf true 0) (Rope.leaf_ok _ _) l) r 5
  | .c true :: r => fetchR .A (pushL (.leaf false 0) (Rope.leaf_ok _ _) l) r 2
  | .c false :: r => fetchR .C (.c true :: .c true :: l) r 2
  | r => fetchR .B (.c true :: l) r 1

/-- State A on the first cell of `111`, with a 1 and then the block `x` on its left.  Images `11` at the near end of the block are crossed,
as `1 11 = 11 1`; otherwise one step. -/
def shifted (r : List I) : (x : Rope) → x.Ok → List I → X × Nat
  | .leaf false n, ok, l => (⟨.A, .c true :: l, true, .c true :: .c true :: pushR (.leaf false n) ok r⟩, 8 * (n + 1))
  | .leaf true n, ok, l => (⟨.C, .w (.leaf true n) ok :: l, true, .c false :: .c true :: .c true :: r⟩, 1)
  | .node _ _ _ s t, ok, l => shifted r t ok.2.2.2 (.w s ok.2.2.1 :: l)

/-- State A on the first cell of `111`: a block or an image is crossed, or one step. -/
@[inline] def moveA1 (l r : List I) : X × Nat :=
  match r with
  | .c true :: .c true :: r => match l with
    | .w x ok :: l => (⟨.A, l, true, .c true :: .c true :: pushR x ok r⟩, x.b)
    | .c true :: .c true :: l => (⟨.A, l, true, .c true :: .c true :: pushR (.leaf false 0) (Rope.leaf_ok _ _) r⟩, 8)
    | .c true :: .w x ok :: l => shifted r x ok l
    | .c false :: .c false :: .c true :: l => (⟨.A, l, true, .c true :: .c true :: pushR (.leaf true 0) (Rope.leaf_ok _ _) r⟩, 5)
    | l => fetchL .C l (.c false :: .c true :: .c true :: r) 1
  | r => fetchL .C l (.c false :: r) 1

/-- State C: two or three steps where the next cell is known, else one. -/
@[inline] def moveC (l : List I) (h : Bool) (r : List I) : X × Nat :=
  match h, r with
  | false, .c false :: r => fetchL .E l (.c true :: .c false :: r) 3
  | true, .c false :: r => fetchR .A (.c false :: .c false :: l) r 2
  | true, .c true :: r => fetchL .E l (.c false :: .c true :: r) 3
  | false, r => fetchR .D (.c true :: l) r 1
  | true, r => fetchR .F (.c false :: l) r 1

/-- One move and its steps.  `none`: the machine halts. -/
@[inline] def next : X → Option (X × Nat)
  | ⟨.A, l, false, r⟩ => some (moveA0 l r)
  | ⟨.A, l, true, r⟩ => some (moveA1 l r)
  | ⟨.B, l, false, r⟩ => some (fetchR .C (.c true :: l) r 1)
  | ⟨.B, l, true, r⟩ => some (fetchR .A (.c true :: l) r 1)
  | ⟨.C, l, h, r⟩ => some (moveC l h r)
  | ⟨.D, l, false, r⟩ => some (fetchL .E l (.c false :: r) 1)
  | ⟨.D, _, true, _⟩ => none
  | ⟨.E, l, false, r⟩ => some (fetchL .A l (.c true :: r) 1)
  | ⟨.E, l, true, r⟩ => some (fetchL .E l (.c true :: r) 1)
  | ⟨.F, l, false, r⟩ => some (fetchR .A (.c false :: l) r 1)
  | ⟨.F, l, true, r⟩ => some (fetchL .D l (.c true :: r) 1)

/-! ## The moves are right -/

theorem words_append (a b : List Bool) (R : Tape) : words (a ++ b) R = words a (words b R) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, words, ih]

theorem images_append (a b : List Bool) (L : Tape) : images (a ++ b) L = images b (images a L) := by
  induction a generalizing L with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, images, ih]

theorem RT_pushR (x : Rope) (ok : x.Ok) (r : List I) : RT (pushR x ok r) = words x.list (RT r) := by
  unfold pushR; split
  · next y _ r => show words (x.join y).list _ = _; rw [(Rope.join_is x y).1]; exact words_append _ _ _
  · rfl

theorem LT_pushL (x : Rope) (ok : x.Ok) (l : List I) : LT (pushL x ok l) = images x.list (LT l) := by
  unfold pushL; split
  · next y _ l => show images (y.join x).list _ = _; rw [(Rope.join_is y x).1]; exact images_append _ _ _
  · rfl

theorem RT_more (w : Bool) (n : Nat) (r : List I) : RT (more w n r) = words (List.replicate n w) (RT r) := by
  cases n <;> rfl

theorem LT_more (w : Bool) (n : Nat) (l : List I) : LT (more w n l) = images (List.replicate n w) (LT l) := by
  cases n <;> rfl

/-- Equal words: the last image is the nearest one. -/
theorem images_succ (w : Bool) (n : Nat) (L : Tape) :
    images (List.replicate (n + 1) w) L = app (im w) (images (List.replicate n w) L) := by
  rw [show List.replicate (n + 1) w = List.replicate n w ++ [w] from List.replicate_succ' , images_append]; rfl

/-- Images `11` and a 1 change places. -/
theorem images_ones (n : Nat) (L : Tape) :
    images (List.replicate n false) (cons true L) = cons true (images (List.replicate n false) L) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [images_succ, images_succ, ih]; rfl

theorem openR_cfg (q : St) (l : List I) (x : Rope) : ∀ (ok : x.Ok) (r : List I),
    (openR q l x ok r).cfg = ⟨LT l, words x.list (RT r), q⟩ := by
  induction x with
  | leaf w n =>
    intro ok r
    cases w <;> simp only [openR, X.cfg, RT, RT_more] <;> rfl
  | node h a b s t ih _ =>
    intro ok r
    rw [openR, ih, Rope.list, words_append]; rfl

theorem openL_cfg (q : St) (r : List I) (x : Rope) : ∀ (ok : x.Ok) (l : List I),
    (openL q r x ok l).cfg = ⟨tail (images x.list (LT l)), cons (images x.list (LT l) 0) (RT r), q⟩ := by
  induction x with
  | leaf w n =>
    intro ok l
    rw [Rope.list, images_succ]
    cases w <;> simp only [openL, X.cfg, LT, LT_more] <;> rfl
  | node h a b s t _ ih =>
    intro ok l
    rw [openL, ih, Rope.list, images_append]; rfl

theorem fetchR_sound (q : St) (r : List I) : ∀ (l : List I) (t : Nat),
    ∃ s, (fetchR q l r t).2 = t + s ∧ steps s ⟨LT l, RT r, q⟩ = some (fetchR q l r t).1.cfg := by
  induction r with
  | nil => intro l t; exact ⟨0, rfl, by show some _ = some _; simp only [fetchR, X.cfg, RT, cons_false_blank]⟩
  | cons i r ih =>
    intro l t
    cases i with
    | c b => exact ⟨0, rfl, rfl⟩
    | w x ok =>
      cases q with
      | A =>
        obtain ⟨s, h₁, h₂⟩ := ih (pushL x ok l) (t + x.a)
        refine ⟨x.a + s, by simp only [fetchR, h₁]; omega, ?_⟩
        rw [LT_pushL] at h₂
        have h₃ := right_words x.list (LT l) (RT r)
        rw [← x.a_eq ok] at h₃
        exact TM.steps_seq trans h₃ h₂
      | _ => exact ⟨0, rfl, by show some _ = some _; simp only [fetchR, openR_cfg]; rfl⟩

theorem fetchL_sound (q : St) (l r : List I) (t : Nat) :
    (fetchL q l r t).2 = t ∧ (fetchL q l r t).1.cfg = ⟨tail (LT l), cons (LT l 0) (RT r), q⟩ := by
  unfold fetchL
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, openL_cfg _ _ _ _ _⟩

theorem goR {c : Config} {n : Nat} {q : St} {l r : List I} (h : steps n c = some ⟨LT l, RT r, q⟩) :
    steps (fetchR q l r n).2 c = some (fetchR q l r n).1.cfg := by
  obtain ⟨s, e, h₃⟩ := fetchR_sound q r l n
  exact TM.steps_congr trans e.symm (TM.steps_seq trans h h₃)

theorem goL {c : Config} {n : Nat} {q : St} {l r : List I} (h : steps n c = some ⟨tail (LT l), cons (LT l 0) (RT r), q⟩) :
    steps (fetchL q l r n).2 c = some (fetchL q l r n).1.cfg := by
  obtain ⟨e, h₃⟩ := fetchL_sound q l r n
  rw [e, h₃, h]

theorem moveA0_sound (l r : List I) :
    steps (moveA0 l r).2 ⟨LT l, cons false (RT r), .A⟩ = some (moveA0 l r).1.cfg := by
  unfold moveA0
  split
  · exact goR (by rw [LT_pushL]; exact right_word true _ _)
  · exact goR (by rw [LT_pushL]; exact right_word false _ _)
  · exact goR rfl
  · exact goR rfl

theorem left_block (x : Rope) (ok : x.Ok) (L : Tape) (r : List I) :
    steps x.b ⟨images x.list L, app [true, true, true] (RT r), .A⟩ = some ⟨L, app [true, true, true] (RT (pushR x ok r)), .A⟩ := by
  rw [RT_pushR, x.b_eq ok]; exact left_words x.list L (RT r)

theorem shifted_sound (r : List I) (x : Rope) : ∀ (ok : x.Ok) (l : List I),
    steps (shifted r x ok l).2 ⟨cons true (images x.list (LT l)), app [true, true, true] (RT r), .A⟩ = some (shifted r x ok l).1.cfg := by
  induction x with
  | leaf w n =>
    intro ok l
    cases w with
    | false =>
      have h := left_block (.leaf false n) ok (cons true (LT l)) r
      rw [Rope.list, images_ones] at h; exact h
    | true => rfl
  | node h a b s t _ ih =>
    intro ok l
    rw [shifted, Rope.list, images_append]; exact ih _ _

theorem moveA1_sound (l r : List I) :
    steps (moveA1 l r).2 ⟨LT l, cons true (RT r), .A⟩ = some (moveA1 l r).1.cfg := by
  have one : ∀ b l r, steps (cl b) ⟨app (im b) (LT l), app [true, true, true] (RT r), .A⟩
      = some ⟨LT l, app [true, true, true] (RT (pushR (.leaf b 0) (Rope.leaf_ok _ _) r)), .A⟩ := by
    intro b l r; rw [RT_pushR]; exact left_word b (LT l) (RT r)
  unfold moveA1
  split
  · split
    · next x ok l => exact left_block x ok (LT l) _
    · next l => exact one false l _
    · next x ok l => exact shifted_sound _ x ok l
    · next l => exact one true l _
    · exact goL rfl
  · exact goL rfl

theorem moveC_sound (l : List I) (h : Bool) (r : List I) : steps (moveC l h r).2 ⟨LT l, cons h (RT r), .C⟩ = some (moveC l h r).1.cfg := by
  unfold moveC
  split
  · exact goL rfl
  · exact goR rfl
  · exact goL rfl
  · exact goR rfl
  · exact goR rfl

/-- **One move of the simulator is what the Turing machine does**, with the exact number of steps. -/
theorem next_sound {x y : X} {t : Nat} (h : next x = some (y, t)) : steps t x.cfg = some y.cfg := by
  unfold next at h
  split at h
  · next l r => have e := moveA0_sound l r; rw [Option.some.inj h] at e; exact e
  · next l r => have e := moveA1_sound l r; rw [Option.some.inj h] at e; exact e
  · next l r => have e := goR (q := .C) (l := .c true :: l) (r := r) (rfl : steps 1 (X.cfg ⟨.B, l, false, r⟩) = _); rw [Option.some.inj h] at e; exact e
  · next l r => have e := goR (q := .A) (l := .c true :: l) (r := r) (rfl : steps 1 (X.cfg ⟨.B, l, true, r⟩) = _); rw [Option.some.inj h] at e; exact e
  · next l h' r => have e := moveC_sound l h' r; rw [Option.some.inj h] at e; exact e
  · next l r => have e := goL (q := .E) (l := l) (r := .c false :: r) (n := 1) (rfl : steps 1 (X.cfg ⟨.D, l, false, r⟩) = _); rw [Option.some.inj h] at e; exact e
  · cases h
  · next l r => have e := goL (q := .A) (l := l) (r := .c true :: r) (n := 1) (rfl : steps 1 (X.cfg ⟨.E, l, false, r⟩) = _); rw [Option.some.inj h] at e; exact e
  · next l r => have e := goL (q := .E) (l := l) (r := .c true :: r) (n := 1) (rfl : steps 1 (X.cfg ⟨.E, l, true, r⟩) = _); rw [Option.some.inj h] at e; exact e
  · next l r => have e := goR (q := .A) (l := .c false :: l) (r := r) (rfl : steps 1 (X.cfg ⟨.F, l, false, r⟩) = _); rw [Option.some.inj h] at e; exact e
  · next l r => have e := goL (q := .D) (l := l) (r := .c true :: r) (rfl : steps 1 (X.cfg ⟨.F, l, true, r⟩) = _); rw [Option.some.inj h] at e; exact e

/-! ## The run -/

/-- Moves until `goal` steps are made (at most `n` moves); gives the steps made.  Stops where the machine halts. -/
def run (goal : Nat) : Nat → X → Nat → Nat
  | 0, _, t => t
  | n + 1, x, t => if goal ≤ t then t else match next x with
    | none => t
    | some (y, s) => run goal n y (t + s)

theorem run_sound (goal n : Nat) : ∀ (x : X) (t : Nat), ∃ s y, run goal n x t = t + s ∧ steps s x.cfg = some y := by
  induction n with
  | zero => intro x t; exact ⟨0, _, rfl, rfl⟩
  | succ n ih =>
    intro x t
    simp only [run]
    split
    · exact ⟨0, _, rfl, rfl⟩
    · split
      · exact ⟨0, _, rfl, rfl⟩
      · next y s hy =>
        obtain ⟨s', z, h₁, h₂⟩ := ih y (t + s)
        exact ⟨s + s', z, by rw [h₁]; omega, TM.steps_seq trans (next_sound hy) h₂⟩

def start : X := ⟨.A, [], false, []⟩

theorem start_cfg : init = start.cfg := by
  show _ = (⟨blank, cons false blank, .A⟩ : Config)
  rw [cons_false_blank]; rfl

/-- If the simulator reaches `goal` steps, the machine runs that long from blank tape. -/
theorem blank_runs {goal n : Nat} (h : goal ≤ run goal n start 0) : ∃ c, steps goal init = some c := by
  obtain ⟨s, y, h₁, h₂⟩ := run_sound goal n start 0
  rw [start_cfg]
  exact TM.steps_le trans (b := s - goal) (by rw [show goal + (s - goal) = s by omega]; exact h₂)

end H126068
