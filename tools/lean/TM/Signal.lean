import TM

/-!
# The signal at a cut: a half line that answers from a finite table

A cut is the gap between two cells.  Its *word* is the list of the head's crossings, each with its direction and the state
after it.  This file proves statements "the word of this cut is a given eventually periodic word" for runs in which both
sides of the cut grow and one side is irregular.

* A half line `H` is one side of a cut with the head inside: the tape beyond the head, the cells between the head and the
  cut (nearest to the head first), and the state.  `hs` is one step of it: halt, stay inside, or leave through the cut.
* A language `Lang` says which crossings are allowed next, given a finite memory of the crossings so far.
* `Inside n c h`: for `n` more steps (time in the half line only), the half line leaves only in ways the language allows,
  as long as the head comes back only in ways the language allows.  `Outside n c R` is the same with the head away.
* `block_ok`: a finite table over a block of cells, closed under the machine (`Closed`), carries such a statement from the
  cut behind the block to the cut in front of it.  With blocks of one cell and one language for all cuts it proves the
  statement for the whole half line, however long and irregular it is (`tape_ok`, `blank_ok`).
* `word_ok`: if one side answers by the periodic word and the other sends by it, the word of the run is that word.

A halt ends the word, so nothing here says whether the machine halts.
-/

namespace TM.Signal

open TM

variable {Q : Type}

/-- The other direction. -/
def opp : Dir → Dir
  | .L => .R
  | .R => .L

/-- One side of a cut with the head inside: the tape from the head's cell on, away from the cut; the cells between the
head and the cut, nearest to the head first; the state. -/
structure H (Q : Type) where
  far : Tape
  near : List Bool
  st : Q

inductive Out (Q : Type) where
  | halt
  | ins (h : H Q)
  | ex (e : Q) (R : Tape)

section half
variable (δ : Q → Bool → Option (Bool × Dir × Q)) (a : Dir)

/-- One step in a half line that extends in direction `a`. -/
def hs (h : H Q) : Out Q :=
  match δ h.st (h.far 0) with
  | none => .halt
  | some (w, d, t) =>
    if d = a then .ins ⟨tail h.far, w :: h.near, t⟩
    else match h.near with
      | [] => .ex t (cons w (tail h.far))
      | b :: l => .ins ⟨cons b (cons w (tail h.far)), l, t⟩

/-- `k` steps that stay inside. -/
def hrun : Nat → H Q → Option (H Q)
  | 0, h => some h
  | k + 1, h =>
    match hs δ a h with
    | .ins h' => hrun k h'
    | _ => none

/-- The half line leaves in state `e`, leaving the tape `X`, after some steps inside. -/
def Leaves (h : H Q) (e : Q) (X : Tape) : Prop :=
  ∃ k h', hrun δ a k h = some h' ∧ hs δ a h' = .ex e X

variable {δ a}

theorem hrun_seq {j k : Nat} {h h' h'' : H Q} (h₁ : hrun δ a j h = some h') (h₂ : hrun δ a k h' = some h'') :
    hrun δ a (j + k) h = some h'' := by
  induction j generalizing h with
  | zero => simp [hrun] at h₁; subst h₁; simpa using h₂
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [hrun] at h₁ ⊢
    split at h₁
    · next h3 => exact ih h₁
    · cases h₁

/-- `n` copies of a word in front of a list. -/
def repL : Nat → List Bool → List Bool → List Bool
  | 0, _, s => s
  | n + 1, w, s => w ++ repL n w s

theorem repL_comm (n : Nat) (w s : List Bool) : repL n w (w ++ s) = repL (n + 1) w s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repL, ih]; rfl

/-- A repeat crossed away from the cut, with a word `u` travelling along. -/
theorem cross_away {k : Nat} {u w v : List Bool} {s : Q}
    (h : ∀ X Y, hrun δ a k ⟨app u (app w X), Y, s⟩ = some ⟨app u X, v ++ Y, s⟩) (n : Nat) (X : Tape) (Y : List Bool) :
    ∃ m, hrun δ a m ⟨app u (rep n w X), Y, s⟩ = some ⟨app u X, repL n v Y, s⟩ := by
  induction n generalizing Y with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (v ++ Y)
    rw [repL_comm] at hm
    exact ⟨k + m, hrun_seq (h _ _) hm⟩

/-- A repeat crossed towards the cut. -/
theorem cross_back {k : Nat} {u w v : List Bool} {s : Q}
    (h : ∀ X Y, hrun δ a k ⟨app u X, v ++ Y, s⟩ = some ⟨app u (app w X), Y, s⟩) (n : Nat) (X : Tape) (Y : List Bool) :
    ∃ m, hrun δ a m ⟨app u X, repL n v Y, s⟩ = some ⟨app u (rep n w X), Y, s⟩ := by
  induction n generalizing X with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (app w X)
    rw [rep_app_comm] at hm
    exact ⟨k + m, hrun_seq (h _ _) hm⟩

end half

/-! ## Languages and half lines -/

/-- Which crossings may come next, with the memory after them: `inn` into the half line, `out` out of it. -/
structure Lang (K Q : Type) where
  inn : K → List (Q × K)
  out : K → List (Q × K)

section inv
variable (δ : Q → Bool → Option (Bool × Dir × Q)) (a : Dir) {K K' : Type}

def Inside (A : Lang K Q) : Nat → K → H Q → Prop
  | 0, _, _ => True
  | n + 1, c, h =>
    match hs δ a h with
    | .halt => True
    | .ins h' => Inside A n c h'
    | .ex e R => ∃ c', (e, c') ∈ A.out c ∧ ∀ p ∈ A.inn c', Inside A n p.2 ⟨R, [], p.1⟩

def Outside (A : Lang K Q) (n : Nat) (c : K) (R : Tape) : Prop :=
  ∀ p ∈ A.inn c, Inside δ a A n p.2 ⟨R, [], p.1⟩

variable {δ a}

theorem Inside.mono {A : Lang K Q} {n : Nat} : ∀ {c : K} {h : H Q}, Inside δ a A (n + 1) c h → Inside δ a A n c h := by
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro c h H
    rw [Inside] at H ⊢
    split at H
    · trivial
    · exact ih H
    · obtain ⟨c', h1, h2⟩ := H
      exact ⟨c', h1, fun p hp => ih (h2 p hp)⟩

theorem Outside.mono {A : Lang K Q} {n : Nat} {c : K} {R : Tape} (h : Outside δ a A (n + 1) c R) : Outside δ a A n c R :=
  fun p hp => (h p hp).mono

variable (δ a)

/-- The head is on a block of cells: memory at the cut in front, cells between that cut and the head (nearest the head first),
cells from the head to the end of the block, memory at the cut behind, state. -/
abbrev Pos (K K' Q : Type) := K × List Bool × List Bool × K' × Q

/-- What the table must contain after a position, for every choice of the outside. -/
def Next (A : Lang K Q) (B : Lang K' Q) (T : Pos K K' Q → Prop) : Pos K K' Q → Prop
  | (_, _, [], _, _) => False
  | (c, l, x :: r, d, s) =>
    match δ s x with
    | none => True
    | some (w, dir, t) =>
      if dir = a then
        match r with
        | [] => ∃ p ∈ B.inn d, p.1 = t ∧ ∀ q ∈ B.out p.2, T (c, l, [w], q.2, q.1)
        | y :: r' => T (c, w :: l, y :: r', d, t)
      else
        match l with
        | [] => ∃ p ∈ A.out c, p.1 = t ∧ ∀ q ∈ A.inn p.2, T (q.2, [], w :: r, d, q.1)
        | b :: l' => T (c, l', b :: w :: r, d, t)

/-- The table is closed. -/
def Closed (A : Lang K Q) (B : Lang K' Q) (T : Pos K K' Q → Prop) : Prop := ∀ p, T p → Next δ a A B T p

variable {δ a}

/-- **A closed table carries the statement from the cut behind a block to the cut in front of it.** -/
theorem block_ok {A : Lang K Q} {B : Lang K' Q} {T : Pos K K' Q → Prop} (hT : Closed δ a A B T) (n : Nat) :
    (∀ c l x r d s R, T (c, l, x :: r, d, s) → Outside δ a B n d R → Inside δ a A (n + 1) c ⟨app (x :: r) R, l, s⟩) ∧
    (∀ c w l d (h : H Q), (∀ q ∈ B.out d, T (c, l, [w], q.2, q.1)) → Inside δ a B n d h →
      Inside δ a A n c ⟨h.far, h.near ++ w :: l, h.st⟩) := by
  induction n with
  | zero =>
    refine ⟨?_, fun _ _ _ _ _ _ _ => trivial⟩
    intro c l x r d s R h _
    have hn := hT _ h
    rw [Inside]
    simp only [Next, hs, app_cons, cons_zero, tail_cons] at hn ⊢
    cases hd : δ s x with
    | none => simp
    | some v =>
      obtain ⟨w, dir, t⟩ := v
      rw [hd] at hn
      by_cases e : dir = a
      · simp only [e, ite_true]; trivial
      · simp only [e, ite_false] at hn ⊢
        cases l with
        | nil =>
          obtain ⟨p, hp, e1, _⟩ := hn
          subst e1
          exact ⟨p.2, hp, fun _ _ => trivial⟩
        | cons b l => trivial
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : ∀ c l x r d s R, T (c, l, x :: r, d, s) → Outside δ a B (n + 1) d R →
        Inside δ a A (n + 1 + 1) c ⟨app (x :: r) R, l, s⟩ := by
      intro c l x r d s R h hO
      have hn := hT _ h
      rw [Inside]
      simp only [Next, hs, app_cons, cons_zero, tail_cons] at hn ⊢
      cases hd : δ s x with
      | none => simp
      | some v =>
        obtain ⟨w, dir, t⟩ := v
        rw [hd] at hn
        by_cases e : dir = a
        · simp only [e, ite_true] at hn ⊢
          cases r with
          | nil =>
            obtain ⟨p, hp, e1, h2⟩ := hn
            subst e1
            -- the head has just entered what lies behind the block
            have hI := hO p hp
            rw [Inside] at hI ⊢
            cases hh : hs δ a (⟨R, [], p.1⟩ : H Q) with
            | halt =>
              rw [show hs δ a (⟨app [] R, w :: l, p.1⟩ : H Q) = .halt from ?_]
              · trivial
              · revert hh; simp only [hs, app_nil]; split
                · intro _; rfl
                · split <;> intro hh <;> cases hh
            | ins h' =>
              rw [hh] at hI
              rw [show hs δ a (⟨app [] R, w :: l, p.1⟩ : H Q) = .ins ⟨h'.far, h'.near ++ w :: l, h'.st⟩ from ?_]
              · exact ih2 c w l p.2 h' h2 hI
              · revert hh; simp only [hs, app_nil]; split
                · simp
                · split
                  · intro hh; cases hh; rfl
                  · simp
            | ex e' R' =>
              rw [hh] at hI
              obtain ⟨c', h3, h4⟩ := hI
              rw [show hs δ a (⟨app [] R, w :: l, p.1⟩ : H Q) = .ins ⟨app [w] R', l, e'⟩ from ?_]
              · exact (ih1 c l w [] c' e' R' (h2 _ h3) h4).mono
              · revert hh; simp only [hs, app_nil]; split
                · simp
                · split
                  · simp
                  · intro hh; cases hh; rfl
          | cons y r => exact ih1 _ _ _ _ _ _ _ hn hO.mono
        · simp only [e, ite_false] at hn ⊢
          cases l with
          | nil =>
            obtain ⟨p, hp, e1, h2⟩ := hn
            subst e1
            exact ⟨p.2, hp, fun q hq => ih1 _ _ _ _ _ _ _ (h2 q hq) hO.mono⟩
          | cons b l => exact ih1 _ _ _ _ _ _ _ hn hO.mono
    refine ⟨h1, ?_⟩
    intro c w l d h h2 hI
    rw [Inside] at hI ⊢
    obtain ⟨far, near, s⟩ := h
    cases hh : hs δ a (⟨far, near, s⟩ : H Q) with
    | halt =>
      rw [show hs δ a (⟨far, near ++ w :: l, s⟩ : H Q) = .halt from ?_]
      · trivial
      · revert hh; simp only [hs]; split
        · intro _; rfl
        · split
          · intro hh; cases hh
          · cases near <;> intro hh <;> cases hh
    | ins h' =>
      rw [hh] at hI
      rw [show hs δ a (⟨far, near ++ w :: l, s⟩ : H Q) = .ins ⟨h'.far, h'.near ++ w :: l, h'.st⟩ from ?_]
      · exact ih2 c w l d h' h2 hI
      · revert hh; simp only [hs]; split
        · simp
        · split
          · intro hh; cases hh; rfl
          · cases near with
            | nil => simp
            | cons b near => intro hh; cases hh; rfl
    | ex e' R' =>
      rw [hh] at hI
      obtain ⟨c', h3, h4⟩ := hI
      rw [show hs δ a (⟨far, near ++ w :: l, s⟩ : H Q) = .ins ⟨app [w] R', l, e'⟩ from ?_]
      · exact (ih1 c l w [] c' e' R' (h2 _ h3) h4).mono
      · revert hh; simp only [hs]; split
        · simp
        · split
          · simp
          · cases near with
            | nil => intro hh; cases hh; rfl
            | cons b near => simp

/-- A cell with the head away may stand between cuts with these memories. -/
def Away (A : Lang K Q) (T : Pos K K Q → Prop) (c : K) (b : Bool) (d : K) : Prop :=
  ∀ p ∈ A.inn c, T (p.2, [], [b], d, p.1)

theorem cell_ok {A : Lang K Q} {T : Pos K K Q → Prop} (hT : Closed δ a A A T) {c d : K} {b : Bool} {n : Nat} {R : Tape}
    (h : Away A T c b d) (hO : Outside δ a A n d R) : Outside δ a A (n + 1) c (cons b R) :=
  fun p hp => (block_ok hT n).1 _ _ _ _ _ _ _ (h p hp) hO

theorem blank_ok {A : Lang K Q} {T : Pos K K Q → Prop} (hT : Closed δ a A A T) {c : K} (h : Away A T c false c) (n : Nat) :
    Outside δ a A n c blank := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih => rw [← cons_false_blank]; exact cell_ok hT h ih

/-- The memories written between the cells of a finite tape on blank ground, checked cell by cell. -/
def Path (A : Lang K Q) (T : Pos K K Q → Prop) (z : K) : K → List (Bool × K) → Prop
  | c, [] => c = z
  | c, (b, d) :: l => Away A T c b d ∧ Path A T z d l

theorem tape_ok {A : Lang K Q} {T : Pos K K Q → Prop} (hT : Closed δ a A A T) {z : K} (hz : Away A T z false z)
    (l : List (Bool × K)) (c : K) (h : Path A T z c l) (n : Nat) : Outside δ a A n c (app (l.map Prod.fst) blank) := by
  induction l generalizing c with
  | nil => cases (show c = z from h); exact blank_ok hT hz n
  | cons x l ih => exact (cell_ok hT h.1 (ih x.2 h.2)).mono

end inv

/-! ## The word of a cut -/

section word
variable (δ : Q → Bool → Option (Bool × Dir × Q)) (cut : Int)

/-- A run with the position of the head and the word of the cut between the cells `cut - 1` and `cut` so far. -/
structure Tr (Q : Type) where
  c : Cfg Q
  x : Int
  w : List (Dir × Q)

/-- One step, noting a crossing of the cut. -/
def tstep (t : Tr Q) : Option (Tr Q) :=
  match δ t.c.st (t.c.r 0) with
  | none => none
  | some (v, .R, s) => some ⟨⟨cons v t.c.l, tail t.c.r, s⟩, t.x + 1, if t.x = cut - 1 then t.w ++ [(.R, s)] else t.w⟩
  | some (v, .L, s) => some ⟨⟨tail t.c.l, cons (t.c.l 0) (cons v (tail t.c.r)), s⟩, t.x - 1, if t.x = cut then t.w ++ [(.L, s)] else t.w⟩

def trun : Nat → Tr Q → Option (Tr Q)
  | 0, t => some t
  | n + 1, t =>
    match tstep δ cut t with
    | none => none
    | some t' => trun n t'

/-- The run of the machine is the run with notes. -/
theorem trun_steps (n : Nat) (t : Tr Q) : steps δ n t.c = (trun δ cut n t).map Tr.c := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [steps, trun, step, tstep]
    cases δ t.c.st (t.c.r 0) with
    | none => rfl
    | some v => obtain ⟨v, d, s⟩ := v; cases d <;> exact ih ⟨⟨_, _, _⟩, _, _⟩

theorem trun_add (m n : Nat) (t : Tr Q) : trun δ cut (m + n) t = (trun δ cut m t).bind (trun δ cut n) := by
  induction m generalizing t with
  | zero => simp [trun]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [trun]
    cases tstep δ cut t with
    | none => rfl
    | some t' => exact ih t'

/-- A half line with the head inside, next to the tape `X` on the other side of the cut. -/
def em : Dir → H Q → Tape → Cfg Q
  | .R, h, X => ⟨app h.near X, h.far, h.st⟩
  | .L, h, X => ⟨tail h.far, cons (h.far 0) (app h.near X), h.st⟩

/-- Where the head is. -/
def pos : Dir → H Q → Int
  | .R, h => cut + h.near.length
  | .L, h => cut - 1 - h.near.length

theorem tstep_halt {a : Dir} {h : H Q} {X : Tape} {w : List (Dir × Q)} (e : hs δ a h = .halt) :
    tstep δ cut ⟨em a h X, pos cut a h, w⟩ = none := by
  obtain ⟨far, near, s⟩ := h
  revert e
  cases a <;> simp only [hs, tstep, em, cons_zero] <;> cases δ s (far 0) with
  | none => simp
  | some v => obtain ⟨v, d, t⟩ := v; cases d <;> cases near <;> simp

theorem tstep_ins {a : Dir} {h h' : H Q} {X : Tape} {w : List (Dir × Q)} (e : hs δ a h = .ins h') :
    tstep δ cut ⟨em a h X, pos cut a h, w⟩ = some ⟨em a h' X, pos cut a h', w⟩ := by
  obtain ⟨far, near, s⟩ := h
  revert e
  cases a <;> simp only [hs, tstep, em, cons_zero] <;> cases δ s (far 0) with
  | none => simp
  | some v =>
    obtain ⟨v, d, t⟩ := v
    cases d <;> cases near <;> simp <;> intro e <;> subst e <;> simp [em, pos] <;>
      first
        | omega
        | (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | omega)
        | (refine ⟨?_, ?_⟩ <;> first | rfl | omega)

theorem tstep_ex {a : Dir} {h : H Q} {e : Q} {R X : Tape} {w : List (Dir × Q)} (he : hs δ a h = .ex e R) :
    tstep δ cut ⟨em a h X, pos cut a h, w⟩ = some ⟨em (opp a) ⟨X, [], e⟩ R, pos cut (opp a) (⟨X, [], e⟩ : H Q), w ++ [(opp a, e)]⟩ := by
  obtain ⟨far, near, s⟩ := h
  revert he
  cases a <;> simp only [hs, tstep, em, cons_zero] <;> cases δ s (far 0) with
  | none => simp
  | some v =>
    obtain ⟨v, d, t⟩ := v
    cases d <;> cases near <;> simp <;> intro e1 e2 <;> subst e1 <;> subst e2 <;> simp [em, pos, opp] <;> rfl

variable {δ cut}

/-- The language of one fixed word: `σ i` is the state of its `i`-th crossing. -/
def only (σ : Nat → Q) : Lang Nat Q := ⟨fun i => [(σ i, i + 1)], fun i => [(σ i, i + 1)]⟩

/-- The first `n` crossings of the fixed word, when the crossings alternate and `dir i` is the direction of the `i`-th. -/
def pre (σ : Nat → Dir × Q) (n : Nat) : List (Dir × Q) := (List.range n).map σ

theorem pre_succ (σ : Nat → Dir × Q) (n : Nat) : pre σ (n + 1) = pre σ n ++ [σ n] := by
  simp [pre, List.range_succ]

/-- A stretch inside a half line does not change the word. -/
theorem through {a : Dir} {e : Q} {X Y : Tape} {w : List (Dir × Q)} {P : List (Dir × Q) → Prop} (hw : P w) :
    ∀ (k : Nat) (h h' : H Q), hrun δ a k h = some h' → hs δ a h' = .ex e X → ∀ n : Nat,
      (∀ m, m < n → ∀ T, trun δ cut m ⟨em (opp a) ⟨Y, [], e⟩ X, pos cut (opp a) (⟨Y, [], e⟩ : H Q), w ++ [(opp a, e)]⟩ = some T → P T.w) →
      ∀ T, trun δ cut n ⟨em a h Y, pos cut a h, w⟩ = some T → P T.w := by
  intro k
  induction k with
  | zero =>
    intro h h' h1 h2 n hn T hT
    simp [hrun] at h1; subst h1
    cases n with
    | zero => simp [trun] at hT; subst hT; exact hw
    | succ n =>
      simp only [trun, tstep_ex δ cut h2] at hT
      exact hn n (by omega) T hT
  | succ k ih =>
    intro h h' h1 h2 n hn T hT
    cases n with
    | zero => simp [trun] at hT; subst hT; exact hw
    | succ n =>
      simp only [hrun] at h1
      split at h1
      · next h3 e3 =>
        simp only [trun, tstep_ins δ cut e3] at hT
        exact ih h3 h' h1 h2 n (fun m hm => hn m (by omega)) T hT
      · cases h1

/-- **The word of the cut.**  The side in direction `a` answers by the word `σ` (`Inside`); the tapes `V i` of the other side
send by it, `V i X` being the tape there when crossing `i` is the next one into that side. -/
theorem word_ok {a : Dir} {σ : Nat → Dir × Q} {V : Nat → Tape → Prop}
    (hdir : ∀ i, (σ (i + 1)).1 = opp (σ i).1)
    (hV : ∀ i X, (σ i).1 = opp a → V i X → ∃ X', Leaves δ (opp a) ⟨X, [], (σ i).2⟩ (σ (i + 1)).2 X' ∧ V (i + 2) X') :
    ∀ (n i : Nat) (h : H Q) (X : Tape), (σ i).1 = opp a → V i X →
      (∀ m, Inside δ a (only fun j => (σ j).2) m i h) →
      ∀ T, trun δ cut n ⟨em a h X, pos cut a h, pre σ i⟩ = some T → T.w = pre σ T.w.length := by
  have oo : ∀ d : Dir, opp (opp d) = d := by intro d; cases d <;> rfl
  have hl : ∀ i, pre σ i = pre σ (pre σ i).length := by intro i; rw [show (pre σ i).length = i by simp [pre]]
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i h X hi hX hI T hT
  cases n with
  | zero => simp [trun] at hT; subst hT; exact hl i
  | succ n =>
    cases hh : hs δ a h with
    | halt => simp [trun, tstep_halt δ cut hh] at hT
    | ins h' =>
      simp only [trun, tstep_ins δ cut hh] at hT
      refine ih n (by omega) i h' X hi hX (fun m => ?_) T hT
      have := hI (m + 1)
      rwa [Inside, hh] at this
    | ex e R =>
      simp only [trun, tstep_ex δ cut hh] at hT
      have he : e = (σ i).2 := by
        have := hI 1
        rw [Inside, hh] at this
        obtain ⟨c', h1, _⟩ := this
        simp [only] at h1
        exact h1.1
      subst he
      obtain ⟨X', ⟨k, h', h1, h2⟩, hV'⟩ := hV i X hi hX
      have ew : pre σ i ++ [(opp a, (σ i).2)] = pre σ (i + 1) := by rw [pre_succ, ← hi]
      rw [ew] at hT
      refine through (P := fun w => w = pre σ w.length) (hl _) k _ h' h1 h2 n ?_ T hT
      intro m hm T' hT'
      rw [oo] at hT'
      have ew2 : pre σ (i + 1) ++ [(a, (σ (i + 1)).2)] = pre σ (i + 1 + 1) := by
        have := hdir i
        rw [hi, oo] at this
        rw [pre_succ σ (i + 1), ← this]
      rw [ew2] at hT'
      refine ih m (by omega) (i + 2) ⟨R, [], (σ (i + 1)).2⟩ X' ?_ hV' (fun m' => ?_) T' hT'
      · rw [hdir (i + 1), hdir i, hi, oo]
      · have := hI (m' + 1)
        rw [Inside, hh] at this
        obtain ⟨c', h3, h4⟩ := this
        simp [only] at h3
        subst h3
        exact h4 ((σ (i + 1)).2, i + 1 + 1) (List.Mem.head _)

theorem trun_prefix (n : Nat) (t T : Tr Q) (h : trun δ cut n t = some T) : t.w <+: T.w := by
  induction n generalizing t with
  | zero => simp [trun] at h; subst h; exact List.prefix_refl _
  | succ n ih =>
    simp only [trun, tstep] at h
    cases e : δ t.c.st (t.c.r 0) with
    | none => simp [e] at h
    | some v =>
      obtain ⟨v, d, s⟩ := v
      cases d <;> simp only [e] at h <;> refine List.IsPrefix.trans ?_ (ih _ h) <;> dsimp only <;> split <;> simp

theorem pre_of_prefix {σ : Nat → Dir × Q} {n : Nat} {w : List (Dir × Q)} (h : w <+: pre σ n) : w = pre σ w.length := by
  obtain ⟨v, hv⟩ := h
  have e := congrArg (List.take w.length) hv
  have hn : w.length ≤ n := by
    have := congrArg List.length hv
    simp [pre] at this
    omega
  simp only [List.take_left] at e
  refine e.trans ?_
  simp [pre, ← List.map_take, List.take_range, Nat.min_eq_left hn]

/-! ## Periodic words and tables of lists -/

/-- The language of a word of period `P`, with the place in the period as the memory. -/
def cyc (P : Nat) (st : Nat → Q) : Lang Nat Q := ⟨fun p => [(st p, (p + 1) % P)], fun p => [(st p, (p + 1) % P)]⟩

theorem only_of_cyc {a : Dir} {P N : Nat} {st σ : Nat → Q} (hσ : ∀ i, N ≤ i → σ i = st ((i - N) % P)) :
    ∀ (n i : Nat) (h : H Q), N ≤ i → Inside δ a (cyc P st) n ((i - N) % P) h → Inside δ a (only σ) n i h := by
  have hs1 : ∀ i, N ≤ i → ((i - N) % P + 1) % P = (i + 1 - N) % P := by
    intro i hi
    rw [show i + 1 - N = (i - N) + 1 by omega, Nat.add_mod (i - N) 1 P]
    simp [Nat.add_mod]
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro i h hi hI
    rw [Inside] at hI ⊢
    split at hI
    · trivial
    · exact ih _ _ hi hI
    · obtain ⟨c', h1, h2⟩ := hI
      simp only [cyc, List.mem_singleton, Prod.mk.injEq] at h1 h2
      obtain ⟨h1, rfl⟩ := h1
      refine ⟨i + 1, by simp [only, h1, hσ i hi], ?_⟩
      intro p hp
      simp only [only, List.mem_singleton] at hp
      subst hp
      have := h2 _ rfl
      rw [hs1 i hi, ← hσ (i + 1) (by omega), hs1 (i + 1) (by omega)] at this
      exact ih _ _ (by omega) this

variable [DecidableEq Q]

/-- A language given by lists. -/
def lang (inn out : List (List (Q × Nat))) : Lang Nat Q := ⟨fun c => inn.getD c [], fun c => out.getD c []⟩

/-- A table given by rows, one for each memory in front. -/
def tab (rows : List (List (List Bool × List Bool × Nat × Q))) : Pos Nat Nat Q → Prop :=
  fun p => p.2 ∈ rows.getD p.1 []

instance (rows : List (List (List Bool × List Bool × Nat × Q))) : DecidablePred (tab rows) :=
  fun p => inferInstanceAs (Decidable (p.2 ∈ rows.getD p.1 []))

instance {A B : Lang Nat Q} {T : Pos Nat Nat Q → Prop} [DecidablePred T] {a : Dir} : DecidablePred (Next δ a A B T)
  | (_, _, [], _, _) => isFalse id
  | (c, l, x :: r, d, s) => by
    simp only [Next]
    cases δ s x with
    | none => exact isTrue trivial
    | some v => cases r <;> cases l <;> dsimp only <;> infer_instance

theorem closed_of_check {A B : Lang Nat Q} {a : Dir} {rows : List (List (List Bool × List Bool × Nat × Q))}
    (h : (List.range rows.length).all (fun c => (rows.getD c []).all fun e => decide (Next δ a A B (tab rows) (c, e))) = true) :
    Closed δ a A B (tab rows) := by
  rintro ⟨c, e⟩ hp
  have hc : c < rows.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    simp [tab, List.getD, List.getElem?_eq_none hle] at hp
  rw [List.all_eq_true] at h
  have := h c (List.mem_range.2 hc)
  rw [List.all_eq_true] at this
  exact of_decide_eq_true (this e hp)

instance {A : Lang Nat Q} {T : Pos Nat Nat Q → Prop} [DecidablePred T] (c : Nat) (b : Bool) (d : Nat) :
    Decidable (Away A T c b d) := inferInstanceAs (Decidable (∀ p ∈ A.inn c, T (p.2, [], [b], d, p.1)))

instance decPath {A : Lang Nat Q} {T : Pos Nat Nat Q → Prop} [DecidablePred T] (z : Nat) :
    ∀ (c : Nat) (l : List (Bool × Nat)), Decidable (Path A T z c l)
  | c, [] => inferInstanceAs (Decidable (c = z))
  | c, (b, d) :: l => @instDecidableAnd _ _ inferInstance (decPath z d l)

end word

/-! ## Finite runs from blank tape -/

section fin
variable (δ : Q → Bool → Option (Bool × Dir × Q)) (cut : Int)

/-- A run on lists, with blank tape beyond them. -/
structure FT (Q : Type) where
  l : List Bool
  r : List Bool
  st : Q
  x : Int
  w : List (Dir × Q)  -- newest first

def FT.tr (f : FT Q) : Tr Q := ⟨⟨app f.l blank, app f.r blank, f.st⟩, f.x, f.w.reverse⟩

def hd : List Bool → Bool
  | [] => false
  | a :: _ => a

theorem hd_app (l : List Bool) : app l blank 0 = hd l := by cases l <;> rfl
theorem tl_app (l : List Bool) : tail (app l blank) = app l.tail blank := by cases l <;> rfl

def fstep (f : FT Q) : Option (FT Q) :=
  match δ f.st (hd f.r) with
  | none => none
  | some (v, .R, s) => some ⟨v :: f.l, f.r.tail, s, f.x + 1, if f.x = cut - 1 then (.R, s) :: f.w else f.w⟩
  | some (v, .L, s) => some ⟨f.l.tail, hd f.l :: v :: f.r.tail, s, f.x - 1, if f.x = cut then (.L, s) :: f.w else f.w⟩

def frun : Nat → FT Q → Option (FT Q)
  | 0, f => some f
  | n + 1, f =>
    match fstep δ cut f with
    | none => none
    | some f' => frun n f'

theorem fstep_tr (f : FT Q) : tstep δ cut f.tr = (fstep δ cut f).map FT.tr := by
  obtain ⟨l, r, st, x, w⟩ := f
  simp only [tstep, fstep, FT.tr, hd_app]
  cases δ st (hd r) with
  | none => rfl
  | some v =>
    obtain ⟨v, d, s⟩ := v
    cases d
    · by_cases h : x = cut <;> simp [h, FT.tr, tl_app, hd_app]
    · by_cases h : x = cut - 1 <;> simp [h, FT.tr, tl_app]

theorem frun_tr (n : Nat) (f : FT Q) : trun δ cut n f.tr = (frun δ cut n f).map FT.tr := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [trun, frun, fstep_tr]
    cases fstep δ cut f with
    | none => rfl
    | some f' => exact ih f'

/-- The run from blank tape, the head at cell 0. -/
def start (q : Q) : Tr Q := ⟨blankCfg q, 0, []⟩

end fin

end TM.Signal
