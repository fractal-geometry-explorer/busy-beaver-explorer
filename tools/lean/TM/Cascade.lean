import TM.Signal
import Std.Data.HashMap

/-!
# A half line that is driven by a long word, cut into short stretches

One side of a cut (`Signal.H`) gets the head again and again, in the states of a long word. This file computes what it does, for words of
`2^k` entries at a cost of about `k` steps for each stretch of tape, and every result carries its proof.

* `Resp g T w T'`: the head enters the half line `T` in each state of `w` in turn, comes out in the state that `g` names for the state it
  entered in, and leaves the tape `T'` at the end.
* The tape is a `Chain` of stretches of some 16 to 48 cells. For every stretch the chain has a table `g`: the state in which the part behind
  it returns the head. With such a table the stretch can be worked out alone (`run`): from its cells and a word it gets its new cells and
  the word for the part behind. That word goes to the next stretch (`pass`), which also checks the table of the stretch in front.
* Words are trees whose equal parts are shared (`W`), and what a stretch does with a part of a word is remembered (`Memo`). A counter
  repeats itself so much that few parts are different.
* When a table is wrong, the word is halved until one entry is left (`exec`), and that entry is followed step by step where the table fails
  (`feed`). The table is changed; a stretch whose table changes too often is joined to the next one.

Which stretches and tables are tried is unverified; a bad choice only costs time. `exec` returns the new chain with a proof of `Resp`.
-/

namespace TM.Cascade

open TM TM.Signal

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (a : Dir)

/-- What a half line returns: the state for the state of entry, if known. -/
abbrev Tab (Q : Type) := Q → Option Q

/-- The half line answers the entries `w` as `g` says and is `T'` afterwards. -/
def Resp (g : Tab Q) : Tape → List Q → Tape → Prop
  | T, [], T' => T = T'
  | T, q :: w, T' => ∃ e T1, g q = some e ∧ Leaves δ a ⟨T, [], q⟩ e T1 ∧ Resp g T1 w T'

variable {δ a}

theorem Resp.append {g : Tab Q} {u v : List Q} : ∀ {T T' T'' : Tape}, Resp δ a g T u T' → Resp δ a g T' v T'' → Resp δ a g T (u ++ v) T'' := by
  induction u with
  | nil => intro T T' T'' h h'; cases h; exact h'
  | cons q u ih => rintro T T' T'' ⟨e, T1, h1, h2, h3⟩ h'; exact ⟨e, T1, h1, h2, ih h3 h'⟩

theorem Resp.split {g : Tab Q} {u v : List Q} : ∀ {T T'' : Tape}, Resp δ a g T (u ++ v) T'' → ∃ T', Resp δ a g T u T' ∧ Resp δ a g T' v T'' := by
  induction u with
  | nil => intro T T'' h; exact ⟨T, rfl, h⟩
  | cons q u ih =>
    rintro T T'' ⟨e, T1, h1, h2, h3⟩
    obtain ⟨T', h4, h5⟩ := ih h3
    exact ⟨T', ⟨e, T1, h1, h2, h4⟩, h5⟩

/-! ## Steps of a half line -/

theorem Leaves.ins {h h' : H Q} {e : Q} {X : Tape} (h1 : hs δ a h = .ins h') (h2 : Leaves δ a h' e X) : Leaves δ a h e X := by
  obtain ⟨k, h'', h3, h4⟩ := h2
  exact ⟨k + 1, h'', by simp only [hrun, h1]; exact h3, h4⟩

/-- A run inside does not see cells that are added between the head and the cut. -/
theorem hrun_near {k : Nat} : ∀ {far : Tape} {near l : List Bool} {s : Q} {h' : H Q}, hrun δ a k ⟨far, near, s⟩ = some h' →
    hrun δ a k ⟨far, near ++ l, s⟩ = some ⟨h'.far, h'.near ++ l, h'.st⟩ := by
  induction k with
  | zero => intro far near l s h' h; simp only [hrun, Option.some.injEq] at h ⊢; subst h; rfl
  | succ k ih =>
    intro far near l s h' h
    simp only [hrun, hs] at h ⊢
    cases hd : δ s (far 0) with
    | none => simp [hd] at h
    | some v =>
      obtain ⟨w, d, t⟩ := v
      simp only [hd] at h ⊢
      by_cases e : d = a
      · simp only [e, ite_true] at h ⊢; exact ih h
      · simp only [e, ite_false] at h ⊢
        cases near with
        | nil => simp at h
        | cons b near => simp only [List.cons_append] at h ⊢; exact ih h

/-- The head leaves a half line and is on the cell in front of it. -/
theorem Leaves.behind {T T1 X : Tape} {b : Bool} {l : List Bool} {q p e : Q} (h1 : Leaves δ a ⟨T, [], q⟩ p T1)
    (h2 : Leaves δ a ⟨cons b T1, l, p⟩ e X) : Leaves δ a ⟨T, b :: l, q⟩ e X := by
  obtain ⟨k, ⟨f, n, s⟩, h3, h4⟩ := h1
  have h5 := hrun_near (l := b :: l) h3
  have h6 : hs δ a ⟨f, n ++ b :: l, s⟩ = .ins ⟨cons b T1, l, p⟩ := by
    simp only [hs] at h4 ⊢
    cases hd : δ s (f 0) with
    | none => simp [hd] at h4
    | some v =>
      obtain ⟨w, d, t⟩ := v
      simp only [hd] at h4 ⊢
      by_cases e : d = a
      · simp [e] at h4
      · simp only [e, ite_false] at h4 ⊢
        cases n with
        | nil => simp only [Out.ex.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4; rfl
        | cons c n => simp at h4
  obtain ⟨k', h'', h7, h8⟩ := h2
  refine ⟨k + (k' + 1), h'', hrun_seq (h' := ⟨f, n ++ b :: l, s⟩) h5 ?_, h8⟩
  simp only [hrun, h6]; exact h7

/-- One step on the cells of a stretch: into the half line, back over a cell, or out. -/
theorem step_away {x w : Bool} {t q e : Q} {f n : List Bool} {T X : Tape} (h : δ q x = some (w, a, t))
    (h2 : Leaves δ a ⟨app f T, w :: n, t⟩ e X) : Leaves δ a ⟨app (x :: f) T, n, q⟩ e X :=
  Leaves.ins (by simp [hs, h]) h2

theorem step_back {x w b : Bool} {d : Dir} {t q e : Q} {f n : List Bool} {T X : Tape} (h : δ q x = some (w, d, t)) (hd : d ≠ a)
    (h2 : Leaves δ a ⟨app (b :: w :: f) T, n, t⟩ e X) : Leaves δ a ⟨app (x :: f) T, b :: n, q⟩ e X :=
  Leaves.ins (by simp [hs, h, hd]) h2

theorem step_out {x w : Bool} {d : Dir} {t q : Q} {f : List Bool} {T : Tape} (h : δ q x = some (w, d, t)) (hd : d ≠ a) :
    Leaves δ a ⟨app (x :: f) T, [], q⟩ t (app (w :: f) T) :=
  ⟨0, _, rfl, by simp [hs, h, hd]⟩

/-! ## Cells as numbers -/

/-- The `w` lowest bits of `s`, lowest first. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, s => (s % 2 == 1) :: bits w (s / 2)

def enc : List Bool → Nat
  | [] => 0
  | b :: l => 2 * enc l + b.toNat

theorem bits_enc : ∀ l : List Bool, bits l.length (enc l) = l
  | [] => rfl
  | b :: l => by
    have h : (2 * enc l + b.toNat) / 2 = enc l := by cases b <;> simp <;> omega
    have h' : (((2 * enc l + b.toNat) % 2 == 1) : Bool) = b := by cases b <;> simp <;> omega
    simp only [List.length_cons, enc, bits, h, h', bits_enc l]

/-! ## Words as trees with shared parts -/

inductive W (Q : Type) where
  | leaf (id : Nat) (q : Q)
  | node (id : Nat) (l r : W Q)

namespace W

def id : W Q → Nat
  | leaf i _ => i
  | node i _ _ => i

def toList : W Q → List Q
  | leaf _ q => [q]
  | node _ l r => l.toList ++ r.toList

/-- Equality, by pointer whenever that decides it. -/
def decEq [DecidableEq Q] (a b : W Q) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ =>
    match a, b with
    | leaf i q, leaf i' q' =>
      if e : i = i' ∧ q = q' then isTrue (by rw [e.1, e.2]) else isFalse (fun x => by injection x; exact e ⟨‹_›, ‹_›⟩)
    | leaf .., node .. => isFalse (fun x => by injection x)
    | node .., leaf .. => isFalse (fun x => by injection x)
    | node i l r, node i' l' r' =>
      if e : i = i' then
        match decEq l l' with
        | isFalse x => isFalse (fun y => by injection y; exact x ‹_›)
        | isTrue x =>
          match decEq r r' with
          | isFalse x => isFalse (fun y => by injection y; exact x ‹_›)
          | isTrue y => isTrue (by rw [e, x, y])
      else isFalse (fun x => by injection x; exact e ‹_›)

instance [DecidableEq Q] : DecidableEq (W Q) := decEq

end W

/-- The word of an optional tree: `none` is the empty word. -/
def wl : Option (W Q) → List Q
  | none => []
  | some n => n.toList

/-- All nodes made so far, a counter for their numbers, the entries that `run` may still work out, and a number for random choices. -/
structure Pool (Q : Type) where
  tab : Std.HashMap UInt64 (W Q)
  next : Nat
  left : Nat
  rnd : Nat

def key (x y : Nat) : UInt64 := let p : UInt64 := x.toUInt64 * 0x9E3779B97F4A7C15 + y.toUInt64
  let p := (p ^^^ (p >>> 31)) * 0xBF58476D1CE4E5B9
  p ^^^ (p >>> 29)

section
variable [DecidableEq Q]

/-- One tree for `l` and `r` together, the one made before if there is one. -/
def mk (P : Pool Q) (l r : W Q) : Pool Q × {n : W Q // n.toList = l.toList ++ r.toList} :=
  let k := key l.id r.id
  let new : Unit → Pool Q × {n : W Q // n.toList = l.toList ++ r.toList} := fun _ =>
    let n := W.node P.next l r
    ({ P with tab := P.tab.insert k n, next := P.next + 1 }, ⟨n, rfl⟩)
  match P.tab[k]? with
  | some e => match he : e with
    | .node i l' r' => if h : l' = l ∧ r' = r then (P, ⟨e, by rw [he, h.1, h.2]; rfl⟩) else new ()
    | .leaf .. => new ()
  | none => new ()

def join (P : Pool Q) : (x y : Option (W Q)) → Pool Q × {o : Option (W Q) // wl o = wl x ++ wl y}
  | none, y => (P, ⟨y, rfl⟩)
  | some x, none => (P, ⟨some x, by simp [wl]⟩)
  | some x, some y => match mk P x y with
    | (P, ⟨n, h⟩) => (P, ⟨some n, h⟩)

/-- The tree of a short list, with `code` for the numbers of the leaves. -/
def tree (code : Q → Nat) (P : Pool Q) : (l : List Q) → Pool Q × {o : Option (W Q) // wl o = l}
  | [] => (P, ⟨none, rfl⟩)
  | q :: l => match tree code P l with
    | (P, ⟨o, h⟩) => match join P (some (.leaf (code q) q)) o with
      | (P, ⟨o', h'⟩) => (P, ⟨o', by rw [h', h]; rfl⟩)

end

/-! ## One stretch -/

section
variable (δ : Q → Bool → Option (Bool × Dir × Q)) (a : Dir)

/-- A stretch of `w` cells, `s` before and `s'` after, turns the word `n` into the word `o` for the part behind it. -/
def Turns (f g : Tab Q) (w s : Nat) (n : W Q) (s' : Nat) (o : Option (W Q)) : Prop :=
  ∀ T T', Resp δ a g T (wl o) T' → Resp δ a f (app (bits w s) T) n.toList (app (bits w s') T')

structure Entry (f g : Tab Q) (w : Nat) where
  s : Nat
  n : W Q
  s' : Nat
  o : Option (W Q)
  ok : Turns δ a f g w s n s' o

/-- What a stretch of `w` cells did before, when the part behind it answers by `g` and it answers by `f`. -/
abbrev Memo (f g : Tab Q) (w : Nat) := Std.HashMap UInt64 (Entry δ a f g w)

/-- Follows one entry inside a stretch: cells from the head on, cells between the head and the cut, state, the word so far (last first). -/
def walk (g : Tab Q) (f0 : List Bool) (q0 : Q) : Nat → (f n : List Bool) → (q : Q) → (o : List Q) →
    (∀ T U e X, Resp δ a g T o.reverse U → Leaves δ a ⟨app f U, n, q⟩ e X → Leaves δ a ⟨app f0 T, [], q0⟩ e X) →
    Option {r : List Bool × List Q × Q // ∀ T T', Resp δ a g T r.2.1 T' → Leaves δ a ⟨app f0 T, [], q0⟩ r.2.2 (app r.1 T')}
  | 0, _, _, _, _, _ => none
  | m + 1, x :: f, n, q, o, k =>
    match hd : δ q x with
    | none => none
    | some (w, d, t) =>
      if e : d = a then
        walk g f0 q0 m f (w :: n) t o (fun T U e' X h h2 => k T U e' X h (step_away (by rw [hd, e]) h2))
      else match n, k with
        | [], k => some ⟨(w :: f, o.reverse, t), fun T T' h => k T T' t _ h (step_out hd e)⟩
        | b :: n, k => walk g f0 q0 m (b :: w :: f) n t o (fun T U e' X h h2 => k T U e' X h (step_back hd e h2))
  | m + 1, [], n, q, o, k =>
    match hg : g q, n, k with
    | some p, b :: n, k => walk g f0 q0 m [b] n p (q :: o) (fun T U e X h h2 => by
        rw [List.reverse_cons] at h
        obtain ⟨V, h3, h4⟩ := h.split
        obtain ⟨e1, V1, h5, h6, h7⟩ := h4
        cases h7
        rw [hg] at h5; cases h5
        exact k T V e X h3 (Leaves.behind h6 h2))
    | _, _, _ => none

variable [DecidableEq Q]

/-- What a stretch does with a word. -/
def run (code : Q → Nat) (f g : Tab Q) (w : Nat) : (n : W Q) → (s : Nat) → Pool Q → Memo δ a f g w →
    Pool Q × Memo δ a f g w × Option {r : Nat × Option (W Q) // Turns δ a f g w s n r.1 r.2}
  | n, s, P, M =>
    let k := key s n.id
    let work : Unit → Pool Q × Memo δ a f g w × Option {r : Nat × Option (W Q) // Turns δ a f g w s n r.1 r.2} := fun _ =>
      if P.left = 0 then (P, M, none) else
      let P := { P with left := P.left - 1 }
      match n with
      | .leaf i q =>
        match walk δ a g (bits w s) q 200000 (bits w s) [] q [] (fun T U e X h h2 => by cases h; exact h2) with
        | none => (P, M, none)
        | some ⟨(l, o, e), h⟩ =>
          if h1 : l.length = w ∧ f q = some e then
            match tree code P o with
            | (P, ⟨o', h2⟩) =>
              have ok : Turns δ a f g w s (.leaf i q) (enc l) o' := by
                intro T T' h3
                rw [h2] at h3
                refine ⟨e, _, h1.2, h T T' h3, ?_⟩
                show app l T' = app (bits w (enc l)) T'
                rw [← h1.1, bits_enc]
              (P, M.insert k ⟨s, _, enc l, o', ok⟩, some ⟨(enc l, o'), ok⟩)
          else (P, M, none)
      | .node i l r =>
        match run code f g w l s P M with
        | (P, M, none) => (P, M, none)
        | (P, M, some ⟨(s1, o1), h1⟩) =>
          match run code f g w r s1 P M with
          | (P, M, none) => (P, M, none)
          | (P, M, some ⟨(s2, o2), h2⟩) =>
            match join P o1 o2 with
            | (P, ⟨o, h3⟩) =>
              have ok : Turns δ a f g w s (.node i l r) s2 o := by
                intro T T' h4
                rw [h3] at h4
                obtain ⟨U, h5, h6⟩ := h4.split
                exact (h1 T U h5).append (h2 U T' h6)
              (P, M.insert k ⟨s, _, s2, o, ok⟩, some ⟨(s2, o), ok⟩)
    match M[k]? with
    | some e => if h : e.s = s ∧ e.n = n then (P, M, some ⟨(e.s', e.o), by have := e.ok; rw [h.1, h.2] at this; exact this⟩) else work ()
    | none => work ()

/-! ## The chain -/

/-- The half line as stretches, up to blank tape; `f` is how the half line answers. Every stretch has its cells (`w` of them, as the number
`s`), the table `g` of what is behind it, how often that table was changed, and its memory. -/
inductive Chain : Tab Q → Type where
  | nil {f} : Chain f
  | cons {f} (w s : Nat) (g : Tab Q) (ch : Nat) (M : Memo δ a f g w) (rest : Chain g) : Chain f

variable {δ a}

def Chain.tape {f : Tab Q} : Chain δ a f → Tape
  | .nil => blank
  | .cons w s _ _ _ rest => app (bits w s) rest.tape

/-- The same tape for another table in front: the first memory is lost. -/
def Chain.recast {f : Tab Q} (f' : Tab Q) : (c : Chain δ a f) → {c' : Chain δ a f' // c'.tape = c.tape}
  | .nil => ⟨.nil, rfl⟩
  | .cons w s g ch _ rest => ⟨.cons w s g ch ∅ rest, rfl⟩

inductive Res {f : Tab Q} (c : Chain δ a f) (l : List Q) where
  | fail (c' : Chain δ a f) (h : c'.tape = c.tape)
  | ok (c' : Chain δ a f) (h : Resp δ a f c.tape l c'.tape)

/-- The whole chain takes a word, stretch by stretch. -/
def pass (code : Q → Nat) : {f : Tab Q} → (c : Chain δ a f) → (n : W Q) → Pool Q → Pool Q × Res c n.toList
  | _, .nil, _, P => (P, .fail .nil rfl)
  | f, .cons w s g ch M rest, n, P =>
    match run δ a code f g w n s P M with
    | (P, M, none) => (P, .fail (.cons w s g ch M rest) rfl)
    | (P, M, some ⟨(s', none), h⟩) => (P, .ok (.cons w s' g ch M rest) (h _ _ rfl))
    | (P, M, some ⟨(s', some o), h⟩) =>
      match pass code rest o P with
      | (P, .fail r' e) => (P, .fail (.cons w s g ch M r') (by simp only [Chain.tape, e]))
      | (P, .ok r' e) => (P, .ok (.cons w s' g ch M r') (h _ _ e))

/-- The head is out again in state `p`, and what is left has the property `G p`. (A property and not the tape at the start: a tape would
be a value of the program and keep the old chain in memory.) -/
structure Fed (f : Tab Q) (G : Q → Tape → Prop) where
  p : Q
  c : Chain δ a f
  h : G p c.tape

/-- `g` with one entry changed. -/
def upd (g : Tab Q) (q p : Q) : Tab Q := fun x => if x = q then some p else g x

structure Opts (Q : Type) where
  code : Q → Nat
  /-- the entries that one try of `pass` may work out -/
  budget : Nat
  /-- a new stretch gets this many cells, and a long one is cut into parts of at least this many -/
  short : Nat
  /-- a table that was changed more often is dropped -/
  bad : Nat

mutual
/-- One entry, followed step by step where the tables fail. -/
def feed (O : Opts Q) : Nat → {f : Tab Q} → (c : Chain δ a f) → (q : Q) → Pool Q → Pool Q × Option (Fed (δ := δ) (a := a) f (Leaves δ a ⟨c.tape, [], q⟩))
  | 0, _, _, _, P => (P, none)
  | m + 1, f, c, q, P =>
    match pass O.code c (.leaf (O.code q) q) { P with left := O.budget } with
    | (P, .ok c' h) => match hf : f q with
      | some p => (P, some ⟨p, c', by
          obtain ⟨e, T1, h1, h2, h3⟩ := h
          cases h3; rw [hf] at h1; cases h1; exact h2⟩)
      | none => (P, none)
    | (P, .fail c' e) => match c', e with
      | .nil, e => step O m _ O.short (List.replicate O.short false) [] (fun _ => none) 0 ∅ .nil q
          (fun p X h => by
            rw [← e]
            have hb : ∀ n, app (List.replicate n false) blank = blank := by
              intro n; induction n with
              | zero => rfl
              | succ n ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]
            simpa [Chain.tape, hb] using h) P
      | .cons w s g ch M rest, e => step O m _ w (bits w s) [] g ch M rest q (fun p X h => by rw [← e]; exact h) P

/-- The head in the first stretch: cells from the head on, cells between the head and the cut. -/
def step (O : Opts Q) : Nat → {f : Tab Q} → (G : Q → Tape → Prop) → (w : Nat) → (x n : List Bool) → (g : Tab Q) → (ch : Nat) →
    (M : Memo δ a f g w) → (rest : Chain δ a g) → (q : Q) →
    (∀ p X, Leaves δ a ⟨app x rest.tape, n, q⟩ p X → G p X) → Pool Q → Pool Q × Option (Fed (δ := δ) (a := a) f G)
  | 0, _, _, _, _, _, _, _, _, _, _, _, P => (P, none)
  | m + 1, f, G, w, x :: r, n, g, ch, M, rest, q, k, P =>
    match hd : δ q x with
    | none => (P, none)
    | some (y, d, t) =>
      if e : d = a then
        step O m G w r (y :: n) g ch M rest t (fun p X h => k p X (step_away (by rw [hd, e]) h)) P
      else match n, k with
        | b :: n, k => step O m G w (b :: y :: r) n g ch M rest t (fun p X h => k p X (step_back hd e h)) P
        | [], k =>
          if h1 : (y :: r).length = w then
            (P, some ⟨t, .cons w (enc (y :: r)) g ch M rest, by
              have := k t _ (step_out hd e)
              simp only [Chain.tape]; rw [← h1, bits_enc]; exact this⟩)
          else (P, none)
  | m + 1, f, G, w, [], n, g, ch, M, rest, q, k, P =>
    match n, k with
    | [], _ => (P, none)
    | b :: n, k =>
      match feed O m rest q P with
      | (P, none) => (P, none)
      | (P, some ⟨p, rest', h⟩) =>
        have k' : ∀ p' X, Leaves δ a ⟨app [b] rest'.tape, n, p⟩ p' X → G p' X :=
          fun p' X h' => k p' X (Leaves.behind h h')
        if g q = some p then step O m G w [b] n g ch M rest' p k' P
        else
          let ch := if (g q).isSome then ch + 1 else ch
          if ch ≤ O.bad then
            let g' := upd g q p
            match rest'.recast g' with
            | ⟨r2, e⟩ => step O m G w [b] n g' ch ∅ r2 p (fun p' X h' => k' p' X (by rw [← e]; exact h')) P
          else
            match rest', k' with
            | .nil, k' => step O m G w [b] n (upd g q p) 0 ∅ .nil p k' P
            | .cons w2 s2 g2 ch2 _ r2, k' => step O m G (w + w2) (b :: bits w2 s2) n g2 ch2 ∅ r2 p k' P
end

theorem bits_split (k : Nat) : ∀ (w s : Nat), bits (k + w) s = bits k s ++ bits w (s / 2 ^ k) := by
  induction k with
  | zero => intro w s; simp [bits]
  | succ k ih =>
    intro w s
    rw [show k + 1 + w = (k + w) + 1 by omega, bits, bits, ih, List.cons_append, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

theorem bits_mod (k : Nat) : ∀ s, bits k (s % 2 ^ k) = bits k s := by
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    have h1 : s % 2 ^ (k + 1) % 2 = s % 2 := Nat.mod_mod_of_dvd _ ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h2 : s % 2 ^ (k + 1) / 2 = s / 2 % 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    simp only [bits, h1, h2, ih]

/-- Long stretches are cut at a random place. -/
def cutLong (short : Nat) : {f : Tab Q} → (c : Chain δ a f) → Pool Q → Pool Q × {c' : Chain δ a f // c'.tape = c.tape}
  | _, .nil, P => (P, ⟨.nil, rfl⟩)
  | _, .cons w s g ch M rest, P =>
    match cutLong short rest P with
    | (P, ⟨r, h⟩) =>
      if hw : 3 * short ≤ w then
        let rnd := (P.rnd * 1103515245 + 12345) % 2147483648
        let k := short + rnd / 1024 % (w - 2 * short + 1)
        if hk : k ≤ w then
          ({ P with rnd := rnd }, ⟨.cons k (s % 2 ^ k) (fun _ => none) 0 ∅ (.cons (w - k) (s / 2 ^ k) g ch ∅ r), by
            simp only [Chain.tape, h, bits_mod]
            rw [app_app, ← bits_split, Nat.add_sub_cancel' hk]⟩)
        else (P, ⟨.cons w s g ch M r, by simp only [Chain.tape, h]⟩)
      else (P, ⟨.cons w s g ch M r, by simp only [Chain.tape, h]⟩)

/-- **A whole word**, halved where the tables fail. -/
def exec (O : Opts Q) {f : Tab Q} : (n : W Q) → (c : Chain δ a f) → Pool Q → Pool Q × Option {c' : Chain δ a f // Resp δ a f c.tape n.toList c'.tape}
  | n, c, P =>
    match pass O.code c n { P with left := O.budget } with
    | (P, .ok c' h) => (P, some ⟨c', h⟩)
    | (P, .fail c' e) =>
      match n with
      | .leaf _ q =>
        match feed O 1000000000 c' q P with
        | (P, none) => (P, none)
        | (P, some ⟨p, c2, h⟩) =>
          if h1 : f q = some p then
            match cutLong O.short c2 P with
            | (P, ⟨c3, h2⟩) => (P, some ⟨c3, p, c2.tape, h1, by rw [← e]; exact h, h2.symm⟩)
          else (P, none)
      | .node _ l r =>
        match exec O l c' P with
        | (P, none) => (P, none)
        | (P, some ⟨c1, h1⟩) =>
          match exec O r c1 P with
          | (P, none) => (P, none)
          | (P, some ⟨c2, h2⟩) => (P, some ⟨c2, by rw [← e]; exact h1.append h2⟩)

/-- The tree of `2^k` copies of `u`. -/
def dbl (u : W Q) : Nat → W Q
  | 0 => u
  | k + 1 => let n := dbl u k; .node (1000 + k) n n

end

/-! ## Steps of the machine -/

section
variable {δ : Q → Bool → Option (Bool × Dir × Q)} {a : Dir}

/-- `Leaves` after at least `m` steps. -/
def LeavesIn (δ : Q → Bool → Option (Bool × Dir × Q)) (a : Dir) (m : Nat) (h : H Q) (e : Q) (X : Tape) : Prop :=
  ∃ k h', m ≤ k ∧ hrun δ a k h = some h' ∧ hs δ a h' = .ex e X

theorem LeavesIn.of {h : H Q} {e : Q} {X : Tape} (h1 : Leaves δ a h e X) : LeavesIn δ a 0 h e X := by
  obtain ⟨k, h', h2, h3⟩ := h1
  exact ⟨k, h', by omega, h2, h3⟩

theorem step_em_ins {h h' : H Q} {X : Tape} (e : hs δ a h = .ins h') : TM.step δ (em a h X) = some (em a h' X) := by
  have h1 := trun_steps δ 0 1 ⟨em a h X, pos 0 a h, []⟩
  simp only [trun, tstep_ins δ 0 e] at h1
  simp only [steps] at h1
  cases hs' : TM.step δ (em a h X) with
  | none => simp [hs'] at h1
  | some c => simpa [hs'] using h1

theorem step_em_ex {h : H Q} {e : Q} {R X : Tape} (he : hs δ a h = .ex e R) :
    TM.step δ (em a h X) = some (em (opp a) ⟨X, [], e⟩ R) := by
  have h1 := trun_steps δ 0 1 ⟨em a h X, pos 0 a h, []⟩
  simp only [trun, tstep_ex δ 0 he] at h1
  simp only [steps] at h1
  cases hs' : TM.step δ (em a h X) with
  | none => simp [hs'] at h1
  | some c => simpa [hs'] using h1

/-- The machine leaves one side of the cut and is on the other. -/
theorem LeavesIn.steps {m : Nat} {h : H Q} {e : Q} {R X : Tape} (h1 : LeavesIn δ a m h e R) :
    ∃ k, m ≤ k ∧ TM.steps δ k (em a h X) = some (em (opp a) ⟨X, [], e⟩ R) := by
  obtain ⟨k, h', h2, h3, h4⟩ := h1
  refine ⟨k + 1, by omega, ?_⟩
  clear h2
  induction k generalizing h with
  | zero => simp only [hrun, Option.some.injEq] at h3; subst h3; simp [TM.steps, step_em_ex h4]
  | succ k ih =>
    simp only [hrun] at h3
    split at h3
    · next h5 h6 => rw [TM.steps, step_em_ins h6]; exact ih h3
    · cases h3

/-- `N` copies of a word. -/
def copies (u : List Q) : Nat → List Q
  | 0 => []
  | n + 1 => u ++ copies u n

theorem copies_add (u : List Q) (m n : Nat) : copies u (m + n) = copies u m ++ copies u n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; simp [copies, ih]

theorem dbl_toList (u : W Q) (k : Nat) : (dbl u k).toList = copies u.toList (2 ^ k) := by
  induction k with
  | zero => simp [dbl, copies]
  | succ k ih => simp only [dbl, W.toList, ih]; rw [← copies_add, Nat.pow_succ, Nat.mul_two]

/-- **The two sides together.** The other side `V n` sends the head in state `p`, gets it back in state `x`, sends it in state `q`, gets it
back in state `y` and is `V (n + 1)`, after at least `c * n` steps of its own. Then a word of `N` such rounds is a run of the machine of
at least `c * (N * (N - 1) / 2)` steps. -/
theorem rounds {f : Tab Q} {p q x y : Q} (hp : f p = some x) (hq : f q = some y) {V : Nat → Tape} {c : Nat}
    (hV : ∀ n, ∃ Y m1 m2, c * n ≤ m1 + m2 ∧ LeavesIn δ (opp a) m1 ⟨V n, [], x⟩ q Y ∧ LeavesIn δ (opp a) m2 ⟨Y, [], y⟩ p (V (n + 1))) (N : Nat) :
    ∀ (T T' : Tape), Resp δ a f T (copies [p, q] N) T' →
      ∃ k, c * (N * (N - 1) / 2) ≤ k ∧ TM.steps δ k (em a ⟨T, [], p⟩ (V 0)) = some (em a ⟨T', [], p⟩ (V N)) := by
  have ho : opp (opp a) = a := by cases a <;> rfl
  induction N with
  | zero => intro T T' h; cases h; exact ⟨0, by simp, rfl⟩
  | succ N ih =>
    intro T T' h
    rw [copies_add [p, q] N 1] at h
    obtain ⟨U, h1, h2⟩ := h.split
    obtain ⟨k, hk, hs⟩ := ih T U h1
    obtain ⟨e1, U1, e2, h3, e3, U2, e4, h4, h5⟩ := h2
    rw [hp] at e2; cases e2
    rw [hq] at e4; cases e4
    cases h5
    obtain ⟨Y, m1, m2, hm, h6, h7⟩ := hV N
    obtain ⟨k1, _, s1⟩ := (LeavesIn.of h3).steps (X := V N)
    obtain ⟨k2, l2, s2⟩ := h6.steps (X := U1)
    obtain ⟨k3, _, s3⟩ := (LeavesIn.of h4).steps (X := Y)
    obtain ⟨k4, l4, s4⟩ := h7.steps (X := T')
    rw [ho] at s2 s4
    refine ⟨k + (k1 + (k2 + (k3 + k4))), ?_, steps_seq δ hs (steps_seq δ s1 (steps_seq δ s2 (steps_seq δ s3 s4)))⟩
    have h8 : (N + 1) * (N + 1 - 1) / 2 = N * (N - 1) / 2 + N := by
      cases N with
      | zero => rfl
      | succ M =>
        rw [show (M + 1 + 1) * (M + 1 + 1 - 1) = (M + 1) * (M + 1 - 1) + (M + 1) * 2 by
          simp only [Nat.add_sub_cancel]; rw [← Nat.mul_add, Nat.mul_comm]]
        exact Nat.add_mul_div_right _ _ (by decide)
    rw [h8, Nat.mul_add]
    omega

/-- A repeat crossed away from the cut, with its number of steps. -/
theorem cross_away_in {k : Nat} {u w v : List Bool} {s : Q}
    (h : ∀ X Y, hrun δ a k ⟨app u (app w X), Y, s⟩ = some ⟨app u X, v ++ Y, s⟩) (n : Nat) (X : Tape) (Y : List Bool) :
    hrun δ a (k * n) ⟨app u (rep n w X), Y, s⟩ = some ⟨app u X, repL n v Y, s⟩ := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    have hm := ih (v ++ Y)
    rw [repL_comm] at hm
    rw [Nat.mul_succ, Nat.add_comm]
    exact hrun_seq (h _ _) hm

/-- A repeat crossed towards the cut, with its number of steps. -/
theorem cross_back_in {k : Nat} {u w v : List Bool} {s : Q}
    (h : ∀ X Y, hrun δ a k ⟨app u X, v ++ Y, s⟩ = some ⟨app u (app w X), Y, s⟩) (n : Nat) (X : Tape) (Y : List Bool) :
    hrun δ a (k * n) ⟨app u X, repL n v Y, s⟩ = some ⟨app u (rep n w X), Y, s⟩ := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    have hm := ih (app w X)
    rw [rep_app_comm] at hm
    rw [Nat.mul_succ, Nat.add_comm]
    exact hrun_seq (h _ _) hm

end

end TM.Cascade
