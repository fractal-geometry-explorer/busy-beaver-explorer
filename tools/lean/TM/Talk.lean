import TM.SharedWord

/-!
# Two sides of a cut in conversation

The machine's tape is cut in two at a place where the head crosses again and again. If the states of the crossings repeat with a short
period, each side can be followed alone for a long time: it is entered in known states and has to give the head back in known states. This
file computes what a side does with such a word of `2^300` or more exchanges, and puts the two sides together to a run of the machine.

* `Conv T w T'`: the half line `T` gives the head back in state `p` when it is entered in `q`, for all pairs `(q, p)` of `w` in turn, and is
  `T'` afterwards. The answers are part of the word, so nothing has to be known about how they come about (in `TM/Cascade.lean` they
  must be a function of the state of entry).
* The half line is a `Chain` of short stretches. For every stretch the chain guesses how the part behind it will answer, from the state of
  entry and the last few exchanges with it. With the guesses the stretch can be worked out alone (`run`), from its cells and a word; the word it
  passes on, guesses included, goes to the next stretch (`pass`), which confirms them or not.
* Where a guess is wrong the word is halved until one exchange is left (`exec`), which is followed step by step (`feed`), and the guess is changed.
* Words are trees with shared parts (`TM/SharedWord.lean`); what a stretch does with a part is remembered, and a repeated part is followed only
  until it comes into a cycle (`repeats`).
* `run_of_conv`: the two sides together. `round`: some plain steps up to an entry into the right side, then a number of exchanges of a periodic
  conversation. `round_ok`: this is a run of the machine with at least two steps for every pair of exchanges.

Which stretches, guesses and words are tried is unverified; a bad choice only costs time or gives no result. The left side may have any tape
`Z` beyond its known cells, as long as the head does not get there. `tools/signal/duo.cpp` finds the rounds of a machine.
-/

namespace TM.Talk

open TM TM.Signal TM.Cascade

section


variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (a : Dir)

/-- The half line `T` takes the head in state `q` and gives it back in state `p`, for the pairs `(q, p)` of the word in turn; `T'` is left. -/
def Conv : Tape → List (Q × Q) → Tape → Prop
  | T, [], T' => T = T'
  | T, (q, p) :: w, T' => ∃ T1, Leaves δ a ⟨T, [], q⟩ p T1 ∧ Conv T1 w T'

variable {δ a}

theorem Conv.append {u v : List (Q × Q)} : ∀ {T T' T'' : Tape}, Conv δ a T u T' → Conv δ a T' v T'' → Conv δ a T (u ++ v) T'' := by
  induction u with
  | nil => intro T T' T'' h h'; cases h; exact h'
  | cons e u ih => rintro T T' T'' ⟨T1, h1, h2⟩ h'; exact ⟨T1, h1, ih h2 h'⟩

theorem Conv.split {u v : List (Q × Q)} : ∀ {T T'' : Tape}, Conv δ a T (u ++ v) T'' → ∃ T', Conv δ a T u T' ∧ Conv δ a T' v T'' := by
  induction u with
  | nil => intro T T'' h; exact ⟨T, rfl, h⟩
  | cons e u ih =>
    rintro T T'' ⟨T1, h1, h2⟩
    obtain ⟨T', h3, h4⟩ := ih h2
    exact ⟨T', ⟨T1, h1, h3⟩, h4⟩

/-! ## One stretch -/

section
variable (δ a)

/-- A stretch of `w` cells, `s` before and `s'` after, turns the word `l` into the word `o` for the part behind it. -/
def Turns (w s : Nat) (l : List (Q × Q)) (s' : Nat) (o : List (Q × Q)) : Prop :=
  ∀ T T', Conv δ a T o T' → Conv δ a (app (bits w s) T) l (app (bits w s') T')

variable {δ a}

theorem Turns.nil (w s : Nat) : Turns δ a w s [] s [] := fun T T' h => by cases h; exact rfl

theorem Turns.append {w s s1 s2 : Nat} {l l' o o' : List (Q × Q)} (h1 : Turns δ a w s l s1 o) (h2 : Turns δ a w s1 l' s2 o') :
    Turns δ a w s (l ++ l') s2 (o ++ o') := fun T T' h => by
  obtain ⟨U, h3, h4⟩ := h.split
  exact (h1 T U h3).append (h2 U T' h4)

theorem Turns.power {w s : Nat} {l o : List (Q × Q)} (h : Turns δ a w s l s o) : ∀ n, Turns δ a w s (copies l n) s (copies o n)
  | 0 => Turns.nil w s
  | n + 1 => h.append (h.power n)

variable (δ a)

/-- What a stretch does with a word: `s` cells and `h` the last exchanges with the part behind, before; the same after, and the word for
the part behind. -/
structure Res (Q : Type) where
  s : Nat
  h : Nat
  o : Frag (Q × Q)

/-- The word of an optional tree: `none` is the empty word. -/
def wl : Option (W (Q × Q)) → List (Q × Q)
  | none => []
  | some n => n.toList

/-- One result; `t` is the word `r.o` as a tree, if it was needed before. -/
structure Entry (w : Nat) where
  s : Nat
  h : Nat
  n : W (Q × Q)
  r : Res Q
  ok : Turns δ a w s n.toList r.s r.o.word
  t : Option {o : Option (W (Q × Q)) // wl o = r.o.word}

abbrev Memo (w : Nat) := Std.HashMap UInt64 (Entry δ a w)

structure Opts (Q : Type) where
  code : Q → Nat
  /-- 36 to the number of exchanges that an answer may depend on -/
  hist : Nat
  /-- the results that one try of `pass` may work out -/
  budget : Nat
  /-- a new stretch gets this many cells, and a long one is cut into parts of at least this many -/
  short : Nat
  /-- a table that was changed more often is dropped -/
  bad : Nat

/-- The guessed answers of the part behind a stretch: by its last exchanges and the state in which the head comes. -/
abbrev Tab (Q : Type) := Std.HashMap Nat Q

variable (O : Opts Q)

def Opts.leaf (q p : Q) : W (Q × Q) := .leaf (6 * O.code q + O.code p) (q, p)

def Opts.push (h : Nat) (q p : Q) : Nat := (36 * h + 6 * O.code q + O.code p) % O.hist

def Opts.look (g : Tab Q) (h : Nat) (q : Q) : Option Q := g[6 * h + O.code q]?

def Opts.set (g : Tab Q) (h : Nat) (q p : Q) : Tab Q := g.insert (6 * h + O.code q) p

/-- Follows one entry inside a stretch: cells from the head on, cells between the head and the cut, state, the last exchanges, the word so
far (last first). -/
def walk (g : Tab Q) (f0 : List Bool) (q0 : Q) : Nat → (f n : List Bool) → (q : Q) → (h : Nat) → (o : List (Q × Q)) →
    (∀ T U e X, Conv δ a T o.reverse U → Leaves δ a ⟨app f U, n, q⟩ e X → Leaves δ a ⟨app f0 T, [], q0⟩ e X) →
    Option {r : List Bool × List (Q × Q) × Q × Nat // ∀ T T', Conv δ a T r.2.1 T' → Leaves δ a ⟨app f0 T, [], q0⟩ r.2.2.1 (app r.1 T')}
  | 0, _, _, _, _, _, _ => none
  | m + 1, x :: f, n, q, h, o, k =>
    match hd : δ q x with
    | none => none
    | some (w, d, t) =>
      if e : d = a then
        walk g f0 q0 m f (w :: n) t h o (fun T U e' X h h2 => k T U e' X h (step_away (by rw [hd, e]) h2))
      else match n, k with
        | [], k => some ⟨(w :: f, o.reverse, t, h), fun T T' h => k T T' t _ h (step_out hd e)⟩
        | b :: n, k => walk g f0 q0 m (b :: w :: f) n t h o (fun T U e' X h h2 => k T U e' X h (step_back hd e h2))
  | m + 1, [], n, q, h, o, k =>
    match O.look g h q, n, k with
    | some p, b :: n, k => walk g f0 q0 m [b] n p (O.push h q p) ((q, p) :: o) (fun T U e X h h2 => by
        rw [List.reverse_cons] at h
        obtain ⟨V, h3, V1, h5, h6⟩ := h.split
        cases h6
        exact k T V e X h3 (Leaves.behind h5 h2))
    | _, _, _ => none

variable [DecidableEq Q]

abbrev P (Q : Type) := Pool (Q × Q)

/-- The word of a list of exchanges. -/
def ofList : (l : List (Q × Q)) → P Q → P Q × {f : Frag (Q × Q) // f.word = l}
  | [], P => (P, ⟨Frag.nil, rfl⟩)
  | (q, p) :: l, P => match ofList l P with
    | (P, ⟨f, h⟩) => match join ⟨[], [(O.leaf q p, 1)]⟩ f P with
      | (P, ⟨r, h'⟩) => (P, ⟨r, by rw [h', h]; rfl⟩)

/-- The state of a computation in one stretch: the pool, the memory, and a result or none. -/
abbrev Rs (w s : Nat) (l : List (Q × Q)) := P Q × Memo δ a w × Option {r : Res Q // Turns δ a w s l r.s r.o.word}

variable {δ a}

/-- A word `n` times. -/
def iter {w : Nat} {l : List (Q × Q)} (f : (s h : Nat) → P Q → Memo δ a w → Rs δ a w s l) :
    (n : Nat) → (s h : Nat) → P Q → Memo δ a w → Rs δ a w s (copies l n)
  | 0, s, h, P, M => (P, M, some ⟨⟨s, h, Frag.nil⟩, Turns.nil w s⟩)
  | n + 1, s, h, P, M =>
    match iter f n s h P M with
    | (P, M, none) => (P, M, none)
    | (P, M, some ⟨r, e⟩) => match f r.s r.h P M with
      | (P, M, none) => (P, M, none)
      | (P, M, some ⟨r', e'⟩) => match join r.o r'.o P with
        | (P, ⟨o, h1⟩) => (P, M, some ⟨⟨r'.s, r'.h, o⟩, by rw [copies_add, copies_one, h1]; exact e.append e'⟩)

/-- Where a repeated word leads into a cycle: how many times before it and how long it is, or `(k, 0)` if `k` times are over before. -/
def cycle {w : Nat} {l : List (Q × Q)} (f : (s h : Nat) → P Q → Memo δ a w → Rs δ a w s l) (k : Nat) :
    Nat → (i s h : Nat) → Std.HashMap (Nat × Nat) Nat → P Q → Memo δ a w → P Q × Memo δ a w × Option (Nat × Nat)
  | 0, _, _, _, _, P, M => (P, M, none)
  | n + 1, i, s, h, seen, P, M =>
    if i = k then (P, M, some (k, 0)) else
    match seen[(s, h)]? with
    | some j => (P, M, some (j, i - j))
    | none => match f s h P M with
      | (P, M, none) => (P, M, none)
      | (P, M, some ⟨r, _⟩) => cycle f k n (i + 1) r.s r.h (seen.insert (s, h) i) P M

/-- `iter`, looked up in the memory first and kept there. -/
def iterM {w : Nat} (x : W (Q × Q)) (f : (s h : Nat) → P Q → Memo δ a w → Rs δ a w s x.toList) (n s h : Nat) (P : P Q) (M : Memo δ a w) :
    Rs δ a w s (copies x.toList n) :=
  if n ≤ 2 then iter f n s h P M else
  match mkRun P x n with
  | (P, ⟨t, ht⟩) =>
    let k := key (key s h).toNat t.id
    let work : Unit → Rs δ a w s (copies x.toList n) := fun _ =>
      match iter f n s h P M with
      | (P, M, none) => (P, M, none)
      | (P, M, some ⟨r, ok⟩) => (P, M.insert k ⟨s, h, t, r, by rw [ht]; exact ok, none⟩, some ⟨r, ok⟩)
    match M[k]? with
    | some e => if h : e.s = s ∧ e.h = h ∧ e.n = t then (P, M, some ⟨e.r, by have := e.ok; rw [h.1, h.2.2, ht] at this; exact this⟩) else work ()
    | none => work ()

/-- A word `k` times, through its cycle. -/
def repeats {w : Nat} (x : W (Q × Q)) (f : (s h : Nat) → P Q → Memo δ a w → Rs δ a w s x.toList) (k s h : Nat) (P : P Q) (M : Memo δ a w) :
    Rs δ a w s (copies x.toList k) :=
  if k = 2 then iter f k s h P M else
  match cycle f k 100000 0 s h ∅ P M with
  | (P, M, none) => (P, M, none)
  | (P, M, some (c, 0)) => iter f k s h P M
  | (P, M, some (c, j)) =>
    match iterM x f c s h P M with
    | (P, M, none) => (P, M, none)
    | (P, M, some ⟨r1, e1⟩) => match iterM x f j r1.s r1.h P M with
      | (P, M, none) => (P, M, none)
      | (P, M, some ⟨r2, e2⟩) => match iterM x f ((k - c) % j) r1.s r1.h P M with
        | (P, M, none) => (P, M, none)
        | (P, M, some ⟨r3, e3⟩) =>
          if hk : r2.s = r1.s ∧ c + (j * ((k - c) / j) + (k - c) % j) = k then
            match power r2.o ((k - c) / j) P with
            | (P, ⟨g, h1⟩) => match join r1.o g P with
              | (P, ⟨o1, h2⟩) => match join o1 r3.o P with
                | (P, ⟨o, h3⟩) => (P, M, some ⟨⟨r3.s, r3.h, o⟩, by
                    rw [hk.1] at e2
                    have e4 := (e1.append (e2.power ((k - c) / j))).append e3
                    rw [copies_mul, ← copies_add, ← copies_add, Nat.add_assoc, hk.2] at e4
                    rw [h3, h2, h1]; exact e4⟩)
          else (P, M, none)

/-- What a stretch does with a word. -/
def run (g : Tab Q) (w : Nat) : (n : W (Q × Q)) → (s h : Nat) → P Q → Memo δ a w → Rs δ a w s n.toList
  | n, s, h, P, M =>
    let k := key (key s h).toNat n.id
    let work : Unit → Rs δ a w s n.toList := fun _ =>
      if P.left = 0 then (P, M, none) else
      let P := { P with left := P.left - 1 }
      match n with
      | .leaf i (q, p) =>
        match walk δ a O g (bits w s) q 2000000 (bits w s) [] q h [] (fun T U e X h h2 => by cases h; exact h2) with
        | none => (P, M, none)
        | some ⟨(l, o, e, h'), h0⟩ =>
          if h1 : l.length = w ∧ e = p then
            match ofList O o P with
            | (P, ⟨o', h2⟩) =>
              have ok : Turns δ a w s [(q, p)] (enc l) o'.word := by
                intro T T' h3
                rw [h2] at h3
                refine ⟨_, by rw [← h1.2]; exact h0 T T' h3, ?_⟩
                show app l T' = app (bits w (enc l)) T'
                rw [← h1.1, bits_enc]
              (P, M.insert k ⟨s, h, .leaf i (q, p), ⟨enc l, h', o'⟩, ok, none⟩, some ⟨⟨enc l, h', o'⟩, ok⟩)
          else (P, M, none)
      | .pair i l r =>
        match run g w l s h P M with
        | (P, M, none) => (P, M, none)
        | (P, M, some ⟨r1, h1⟩) =>
          match run g w r r1.s r1.h P M with
          | (P, M, none) => (P, M, none)
          | (P, M, some ⟨r2, h2⟩) =>
            match join r1.o r2.o P with
            | (P, ⟨o, h3⟩) =>
              have ok : Turns δ a w s (W.pair i l r).toList r2.s o.word := by rw [h3]; exact h1.append h2
              (P, M.insert k ⟨s, h, .pair i l r, ⟨r2.s, r2.h, o⟩, ok, none⟩, some ⟨⟨r2.s, r2.h, o⟩, ok⟩)
      | .run i x c =>
        match repeats x (fun s h P M => run g w x s h P M) c s h P M with
        | (P, M, none) => (P, M, none)
        | (P, M, some ⟨r, ok⟩) => (P, M.insert k ⟨s, h, .run i x c, r, ok, none⟩, some ⟨r, ok⟩)
    match M[k]? with
    | some e => if h : e.s = s ∧ e.h = h ∧ e.n = n then (P, M, some ⟨e.r, by have := e.ok; rw [h.1, h.2.2] at this; exact this⟩) else work ()
    | none => work ()

end

end

section


variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (a : Dir)

/-! ## The chain -/

/-- The half line as stretches. Every stretch has its cells (`w` of them, as the number `s`), the last exchanges `h` with what is behind it,
the guessed answers `g`, how often one of them was changed, and its memory. -/
inductive Chain : Type where
  | nil
  | cons (w s h : Nat) (g : Tab Q) (ch : Nat) (M : Memo δ a w) (rest : Chain)

variable {δ a}

/-- The tape of a chain, with `Z` behind it. -/
def Chain.tape (Z : Tape) : Chain δ a → Tape
  | .nil => Z
  | .cons w s _ _ _ _ rest => app (bits w s) (rest.tape Z)

inductive Out (Z : Tape) (c : Chain δ a) (l : List (Q × Q)) where
  | fail (c' : Chain δ a) (h : c'.tape Z = c.tape Z)
  | ok (c' : Chain δ a) (h : Conv δ a (c.tape Z) l (c'.tape Z))

variable [DecidableEq Q] (O : Opts Q)

/-- A list of items as one tree, from step `h` on. -/
def parse : Nat → Nat → (s : Items (Q × Q)) → P Q → P Q × Option {o : Option (W (Q × Q)) // wl o = il s}
  | 0, _, _, P => (P, none)
  | n + 1, h, s, P =>
    match hs : (if h % 2 = 0 then norm s else s) with
    | [] => (P, some ⟨none, by
        have : il (if h % 2 = 0 then norm s else s) = il s := by split <;> simp only [il_norm]
        rw [← this, hs]; rfl⟩)
    | [(w, c)] =>
      if h1 : c = 1 then (P, some ⟨some w, by
        have : il (if h % 2 = 0 then norm s else s) = il s := by split <;> simp only [il_norm]
        rw [← this, hs, h1]; simp [il, copies_one, wl]⟩)
      else match mkRun P w c with
        | (P, ⟨n, e⟩) => (P, some ⟨some n, by
          have : il (if h % 2 = 0 then norm s else s) = il s := by split <;> simp only [il_norm]
          rw [← this, hs]; simp [il, e, wl]⟩)
    | _ => match mid h s P with
      | (P, ⟨o, e⟩) => match parse n (h + 1) o P with
        | (P, none) => (P, none)
        | (P, some ⟨r, e'⟩) => (P, some ⟨r, by rw [e', e]⟩)

/-- The tree of a word whose ends are open. -/
def closeGo : (h : Nat) → (x : Items (Q × Q)) → (s : List (Items (Q × Q) × Items (Q × Q))) → (t y : Items (Q × Q)) → P Q →
    P Q × Option {o : Option (W (Q × Q)) // wl o = il x ++ (den s (il t) ++ il y)}
  | h, x, [], t, y, P => match parse 300 h (x ++ (t ++ y)) P with
    | (P, none) => (P, none)
    | (P, some ⟨o, e⟩) => (P, some ⟨o, by rw [e]; simp only [il_append, den]⟩)
  | h, x, (l, r) :: s, t, y, P =>
    match mid h (x ++ l) P with
    | (P, ⟨x', e1⟩) => match mid h (r ++ y) P with
      | (P, ⟨y', e2⟩) => match closeGo (h + 1) x' s t y' P with
        | (P, none) => (P, none)
        | (P, some ⟨o, e⟩) => (P, some ⟨o, by rw [e, e1, e2]; simp only [il_append, den, List.append_assoc]⟩)

def close (f : Frag (Q × Q)) (P : P Q) : Talk.P Q × Option {o : Option (W (Q × Q)) // wl o = f.word} :=
  match closeGo 0 [] f.steps f.top [] P with
  | (P, none) => (P, none)
  | (P, some ⟨o, e⟩) => (P, some ⟨o, by rw [e]; simp [il, Frag.word]⟩)

/-- The next cells and exchanges of a stretch, and the word for the part behind as a tree. -/
abbrev Next (w s : Nat) (l : List (Q × Q)) :=
  {x : Nat × Nat × Option (W (Q × Q)) // Turns δ a w s l x.1 (wl x.2.2)}

/-- `run` with the word for the part behind as a tree, which is kept in the memory. -/
def next (g : Tab Q) (w : Nat) (n : W (Q × Q)) (s h : Nat) (P : P Q) (M : Memo δ a w) : Talk.P Q × Memo δ a w × Option (Next (δ := δ) (a := a) w s n.toList) :=
  let k := key (key s h).toNat n.id
  let work : Unit → Talk.P Q × Memo δ a w × Option (Next (δ := δ) (a := a) w s n.toList) := fun _ =>
    match run O g w n s h P M with
    | (P, M, none) => (P, M, none)
    | (P, M, some ⟨r, e⟩) => match close r.o P with
      | (P, none) => (P, M, none)
      | (P, some ⟨o, e1⟩) => (P, M.insert k ⟨s, h, n, r, e, some ⟨o, e1⟩⟩, some ⟨(r.s, r.h, o), by rw [← e1] at e; exact e⟩)
  match M[k]? with
  | some e =>
    if h1 : e.s = s ∧ e.h = h ∧ e.n = n then
      match e.t with
      | some ⟨o, e1⟩ => (P, M, some ⟨(e.r.s, e.r.h, o), by have := e.ok; rw [h1.1, h1.2.2, ← e1] at this; exact this⟩)
      | none => work ()
    else work ()
  | none => work ()

/-- The whole chain takes a word, stretch by stretch. -/
def pass (Z : Tape) : (c : Chain δ a) → (n : W (Q × Q)) → P Q → P Q × Out Z c n.toList
  | .nil, _, P => (P, .fail .nil rfl)
  | .cons w s h g ch M rest, n, P =>
    match next O g w n s h P M with
    | (P, M, none) => (P, .fail (.cons w s h g ch M rest) rfl)
    | (P, M, some ⟨(s', h', none), e⟩) => (P, .ok (.cons w s' h' g ch M rest) (e _ _ rfl))
    | (P, M, some ⟨(s', h', some o), e⟩) => match pass Z rest o P with
        | (P, .fail r' e2) => (P, .fail (.cons w s h g ch M r') (by simp only [Chain.tape, e2]))
        | (P, .ok r' e2) => (P, .ok (.cons w s' h' g ch M r') (e _ _ e2))

/-- The head is out again in state `p`, and what is left has the property `G p`. -/
structure Fed (Z : Tape) (G : Q → Tape → Prop) where
  p : Q
  c : Chain δ a
  h : G p (c.tape Z)

/-- `true` for a half line that ends in blank tape. -/
abbrev End (Z : Tape) := {b : Bool // b = true → Z = blank}

theorem falses_blank : ∀ n, app (List.replicate n false) blank = blank
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, app_cons, falses_blank n, cons_false_blank]

mutual
/-- One entry, followed step by step where the guesses fail. -/
def feed {Z : Tape} (z : End Z) : Nat → (c : Chain δ a) → (q : Q) → Option Q → P Q → P Q × Option (Fed (δ := δ) (a := a) Z (Leaves δ a ⟨c.tape Z, [], q⟩))
  | 0, _, _, _, P => (P, none)
  | m + 1, c, q, some p, P =>
    match pass O Z c (O.leaf q p) { P with left := O.budget } with
    | (P, .ok c' h) => (P, some ⟨p, c', by
          obtain ⟨T1, h2, h3⟩ := h
          cases h3; exact h2⟩)
    | (P, .fail c' e) => match feed z m c' q none P with
      | (P, none) => (P, none)
      | (P, some ⟨p, c2, h⟩) => (P, some ⟨p, c2, by rw [← e]; exact h⟩)
  | m + 1, .nil, q, none, P =>
    if hz : z.1 = true then
      step z m _ O.short (List.replicate O.short false) [] 0 ∅ 0 ∅ .nil q
          (fun p X h => by
            simp only [Chain.tape, z.2 hz, falses_blank] at h ⊢
            exact h) P
    else (P, none)
  | m + 1, .cons w s h g ch M rest, q, none, P => step z m _ w (bits w s) [] h g ch M rest q (fun p X h => h) P

/-- The head in the first stretch: cells from the head on, cells between the head and the cut. -/
def step {Z : Tape} (z : End Z) : Nat → (G : Q → Tape → Prop) → (w : Nat) → (x n : List Bool) → (h : Nat) → (g : Tab Q) → (ch : Nat) →
    (M : Memo δ a w) → (rest : Chain δ a) → (q : Q) →
    (∀ p X, Leaves δ a ⟨app x (rest.tape Z), n, q⟩ p X → G p X) → P Q → P Q × Option (Fed (δ := δ) (a := a) Z G)
  | 0, _, _, _, _, _, _, _, _, _, _, _, P => (P, none)
  | m + 1, G, w, x :: r, n, hh, g, ch, M, rest, q, k, P =>
    match hd : δ q x with
    | none => (P, none)
    | some (y, d, t) =>
      if e : d = a then
        step z m G w r (y :: n) hh g ch M rest t (fun p X h => k p X (step_away (by rw [hd, e]) h)) P
      else match n, k with
        | b :: n, k => step z m G w (b :: y :: r) n hh g ch M rest t (fun p X h => k p X (step_back hd e h)) P
        | [], k =>
          if h1 : (y :: r).length = w then
            (P, some ⟨t, .cons w (enc (y :: r)) hh g ch M rest, by
              have := k t _ (step_out hd e)
              simp only [Chain.tape]; rw [← h1, bits_enc]; exact this⟩)
          else (P, none)
  | m + 1, G, w, [], n, hh, g, ch, M, rest, q, k, P =>
    match n, k with
    | [], _ => (P, none)
    | b :: n, k =>
      let gu := O.look g hh q
      match feed z m rest q gu P with
      | (P, none) => (P, none)
      | (P, some ⟨p, rest', h⟩) =>
        have k' : ∀ p' X, Leaves δ a ⟨app [b] (rest'.tape Z), n, p⟩ p' X → G p' X :=
          fun p' X h' => k p' X (Leaves.behind h h')
        let hh' := O.push hh q p
        if gu = some p then step z m G w [b] n hh' g ch M rest' p k' P
        else
          let ch := if gu.isSome then ch + 1 else ch
          if ch ≤ O.bad then step z m G w [b] n hh' (O.set g hh q p) ch ∅ rest' p k' P
          else
            match rest', k' with
            | .nil, k' => step z m G w [b] n hh' (O.set g hh q p) 0 ∅ .nil p k' P
            | .cons w2 s2 h2 g2 ch2 _ r2, k' => step z m G (w + w2) (b :: bits w2 s2) n h2 g2 ch2 ∅ r2 p k' P
end

/-- Long stretches are cut at a random place. -/
def cutLong (Z : Tape) (short : Nat) : (c : Chain δ a) → P Q → P Q × {c' : Chain δ a // c'.tape Z = c.tape Z}
  | .nil, P => (P, ⟨.nil, rfl⟩)
  | .cons w s hh g ch M rest, P =>
    match cutLong Z short rest P with
    | (P, ⟨r, h⟩) =>
      if hw : 3 * short ≤ w then
        let rnd := (P.rnd * 1103515245 + 12345) % 2147483648
        let k := short + rnd / 1024 % (w - 2 * short + 1)
        if hk : k ≤ w then
          ({ P with rnd := rnd }, ⟨.cons k (s % 2 ^ k) 0 ∅ 0 ∅ (.cons (w - k) (s / 2 ^ k) hh g ch ∅ r), by
            simp only [Chain.tape, h, bits_mod]
            rw [app_app, ← bits_split, Nat.add_sub_cancel' hk]⟩)
        else (P, ⟨.cons w s hh g ch M r, by simp only [Chain.tape, h]⟩)
      else (P, ⟨.cons w s hh g ch M r, by simp only [Chain.tape, h]⟩)

def cutAll (Z : Tape) (short : Nat) : Nat → (c : Chain δ a) → P Q → P Q × {c' : Chain δ a // c'.tape Z = c.tape Z}
  | 0, c, P => (P, ⟨c, rfl⟩)
  | n + 1, c, P => match cutLong Z short c P with
    | (P, ⟨c1, h1⟩) => match cutAll Z short n c1 P with
      | (P, ⟨c2, h2⟩) => (P, ⟨c2, h2.trans h1⟩)

/-- **A whole word**, halved where the guesses fail. -/
def exec {Z : Tape} (z : End Z) : Nat → (n : W (Q × Q)) → (c : Chain δ a) → P Q →
    P Q × Option {c' : Chain δ a // Conv δ a (c.tape Z) n.toList (c'.tape Z)}
  | 0, _, _, P => (P, none)
  | m + 1, n, c, P =>
    match pass O Z c n { P with left := O.budget } with
    | (P, .ok c' h) => (P, some ⟨c', h⟩)
    | (P, .fail c' e) =>
      match n with
      | .leaf _ (q, p) =>
        match feed O z 1000000000 c' q none P with
        | (P, none) => (P, none)
        | (P, some ⟨p', c2, h⟩) =>
          if h1 : p' = p then
            match cutLong Z O.short c2 P with
            | (P, ⟨c3, h2⟩) => (P, some ⟨c3, _, by rw [← e, ← h1]; exact h, h2.symm⟩)
          else (P, none)
      | .pair _ l r =>
        match exec z m l c' P with
        | (P, none) => (P, none)
        | (P, some ⟨c1, h1⟩) =>
          match exec z m r c1 P with
          | (P, none) => (P, none)
          | (P, some ⟨c2, h2⟩) => (P, some ⟨c2, by rw [← e]; exact h1.append h2⟩)
      | .run _ x k =>
        -- the largest power of two goes last, so that small repeats teach the guesses first
        let p := 2 ^ Nat.log2 (k - 1)
        match mkRun P x (k - p) with
        | (P, ⟨l, e1⟩) => match mkRun P x (k - (k - p)) with
          | (P, ⟨r, e2⟩) =>
            match exec z m l c' P with
            | (P, none) => (P, none)
            | (P, some ⟨c1, h1⟩) =>
              match exec z m r c1 P with
              | (P, none) => (P, none)
              | (P, some ⟨c2, h2⟩) => (P, some ⟨c2, by
                  rw [← e]
                  have h3 := h1.append h2
                  rw [e1, e2, ← copies_add, show (k - p) + (k - (k - p)) = k from Nat.add_sub_cancel' (Nat.sub_le k p)] at h3
                  exact h3⟩)

/-- `n` copies of the word `u` and then the word `r`, on the cells `cs` with `Z` behind them. -/
def talk {Z : Tape} (z : End Z) (cs : Nat × Nat) (u : List (Q × Q)) (n : Nat) (r : List (Q × Q)) :
    Option {c' : Nat × Nat // Conv δ a (app (bits cs.1 cs.2) Z) (copies u n ++ r) (app (bits c'.1 c'.2) Z)} :=
  match cutAll Z O.short 40 (.cons cs.1 cs.2 0 ∅ 0 ∅ .nil) ⟨∅, 1000, 0, 1⟩ with
  | (P, ⟨c, h0⟩) => match ofList O u P with
    | (P, ⟨f, h1⟩) => match power f n P with
      | (P, ⟨fn, h2⟩) => match close fn P with
        | (P, some ⟨some t, h3⟩) => match exec O z 3000 t c P with
          | (P, some ⟨c1, h4⟩) => match ofList O r P with
            | (P, ⟨fr, h5⟩) => match close fr P with
              | (_, some ⟨none, h6⟩) => match flatC Z c1 with
                | ⟨d, h7⟩ => some ⟨d, by
                    have hr : r = [] := by rw [← h5, ← h6]; rfl
                    have h3' : t.toList = fn.word := h3
                    rw [h3', h2, h1, h0] at h4
                    rw [hr, List.append_nil, h7]; exact h4⟩
              | (P, some ⟨some t2, h6⟩) => match exec O z 3000 t2 c1 P with
                | (_, some ⟨c2, h8⟩) => match flatC Z c2 with
                  | ⟨d, h7⟩ => some ⟨d, by
                      have h3' : t.toList = fn.word := h3
                      have h6' : t2.toList = fr.word := h6
                      rw [h3', h2, h1, h0] at h4
                      rw [h6', h5] at h8
                      rw [h7]; exact h4.append h8⟩
                | _ => none
              | _ => none
          | _ => none
        | _ => none
where
  /-- The cells of a chain in one number. -/
  flatC (Z : Tape) : (c : Chain δ a) → {d : Nat × Nat // app (bits d.1 d.2) Z = c.tape Z}
    | .nil => ⟨(0, 0), rfl⟩
    | .cons w s _ _ _ _ rest => match flatC Z rest with
      | ⟨(w', s'), h⟩ => ⟨(w + w', s % 2 ^ w + 2 ^ w * s'), by
          simp only [Chain.tape] at h ⊢
          rw [← h, app_app, bits_split]
          have h1 : (s % 2 ^ w + 2 ^ w * s') / 2 ^ w = s' := by
            rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w)), Nat.zero_add]
          have h2 : bits w (s % 2 ^ w + 2 ^ w * s') = bits w s := by
            rw [← bits_mod w (s % 2 ^ w + 2 ^ w * s'), Nat.add_mul_mod_self_left, Nat.mod_mod, bits_mod]
          rw [h1, h2]⟩

end

section


variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)}

/-! ## Two sides in conversation -/

/-- The machine leaves one side of the cut and is on the other, after at least one step. -/
theorem steps_of_leaves {a : Dir} {h : H Q} {e : Q} {R X : Tape} (h1 : Leaves δ a h e R) :
    ∃ k, TM.steps δ (k + 1) (em a h X) = some (em (opp a) ⟨X, [], e⟩ R) := by
  obtain ⟨k, h', h3, h4⟩ := h1
  refine ⟨k, ?_⟩
  induction k generalizing h with
  | zero => simp only [hrun, Option.some.injEq] at h3; subst h3; simp [TM.steps, step_em_ex h4]
  | succ k ih =>
    simp only [hrun] at h3
    split at h3
    · next h5 h6 => rw [TM.steps, step_em_ins h6]; exact ih h3
    · cases h3

variable [DecidableEq Q]

/-- The words of the two sides fit together: the right side is entered in `q`, what it gives back enters the left side, and so on. The state
of the next entry into the right side. -/
def fit : Q → List (Q × Q) → List (Q × Q) → Option Q
  | q, [], [] => some q
  | q, (q1, p1) :: r, (p2, q2) :: l => if q = q1 ∧ p1 = p2 then fit q2 r l else none
  | _, _, _ => none

theorem fit_append : ∀ {r l r' l' : List (Q × Q)} {q q1 : Q}, fit q r l = some q1 → fit q (r ++ r') (l ++ l') = fit q1 r' l'
  | [], [], _, _, _, _, h => by simp only [fit, Option.some.injEq] at h; subst h; rfl
  | (_, _) :: r, (_, _) :: l, _, _, _, _, h => by
    simp only [fit, List.cons_append] at h ⊢
    split at h
    · next e => rw [ite_eq_left e]; exact fit_append h
    · cases h
  | [], _ :: _, _, _, _, _, h => by simp [fit] at h
  | _ :: _, [], _, _, _, _, h => by simp [fit] at h

theorem fit_copies {u v : List (Q × Q)} {q : Q} (h : fit q u v = some q) : ∀ n, fit q (copies u n) (copies v n) = some q
  | 0 => rfl
  | n + 1 => by rw [copies, copies, fit_append h]; exact fit_copies h n

/-- **A conversation is a run of the machine**, with at least two steps for every pair of exchanges. -/
theorem run_of_conv : ∀ {r l : List (Q × Q)} {q q' : Q} {R R' L L' : Tape}, fit q r l = some q' → Conv δ .R R r R' → Conv δ .L L l L' →
    ∃ k, 2 * r.length ≤ k ∧ TM.steps δ k ⟨L, R, q⟩ = some ⟨L', R', q'⟩
  | [], [], _, _, _, _, _, _, h, h1, h2 => by
    simp only [fit, Option.some.injEq] at h; cases h; cases h1; cases h2; exact ⟨0, by simp, rfl⟩
  | (q1, p1) :: r, (p2, q2) :: l, q, q', R, R', L, L', h, h1, h2 => by
    simp only [fit] at h
    split at h
    · next e =>
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨R1, h3, h4⟩ := h1
      obtain ⟨L1, h5, h6⟩ := h2
      obtain ⟨k1, s1⟩ := steps_of_leaves h3 (X := L)
      obtain ⟨k2, s2⟩ := steps_of_leaves h5 (X := R1)
      obtain ⟨k3, hk, s3⟩ := run_of_conv h h4 h6
      refine ⟨(k1 + 1) + ((k2 + 1) + k3), by simp only [List.length_cons]; omega, ?_⟩
      exact steps_seq δ s1 (steps_seq δ s2 s3)
    · cases h
  | [], _ :: _, _, _, _, _, _, _, h, _, _ => by simp [fit] at h
  | _ :: _, [], _, _, _, _, _, _, h, _, _ => by simp [fit] at h

/-! ## Rounds -/

/-- Cells as a number and their count, left of the head (nearest first) and from the head on, and the state. -/
structure St (Q : Type) where
  l : Nat × Nat
  r : Nat × Nat
  q : Q
  deriving DecidableEq

/-- `Z` is the tape beyond the cells on the left; on the right the tape is blank. -/
def St.cfg (Z : Tape) (c : St Q) : Cfg Q := ⟨app (bits c.l.1 c.l.2) Z, app (bits c.r.1 c.r.2) blank, c.q⟩

variable (δ)

/-- Steps of the machine that stay on the known cells on the left. -/
def plain : Nat → List Bool → List Bool → Q → Option (List Bool × List Bool × Q)
  | 0, l, r, q => some (l, r, q)
  | n + 1, l, x :: r, q =>
    match δ q x with
    | none => none
    | some (y, .R, s) => plain n (y :: l) r s
    | some (y, .L, s) => match l with
      | [] => none
      | b :: l => plain n l (b :: y :: r) s
  | n + 1, l, [], q =>
    match δ q false with
    | none => none
    | some (y, .R, s) => plain n (y :: l) [] s
    | some (y, .L, s) => match l with
      | [] => none
      | b :: l => plain n l [b, y] s

variable {δ}

omit [DecidableEq Q] in
theorem plain_ok (Z : Tape) : ∀ (n : Nat) (l r : List Bool) (q : Q) (l' r' : List Bool) (q' : Q), plain δ n l r q = some (l', r', q') →
    TM.steps δ n ⟨app l Z, app r blank, q⟩ = some ⟨app l' Z, app r' blank, q'⟩ := by
  intro n
  induction n with
  | zero => intro l r q l' r' q' h; simp only [plain, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | succ n ih =>
    intro l r q l' r' q' h
    cases r with
    | cons x r =>
      simp only [plain] at h
      cases hd : δ q x with
      | none => simp [hd] at h
      | some v =>
        obtain ⟨y, d, s⟩ := v
        cases d with
        | R => simp only [hd] at h; simp only [TM.steps, TM.step, app_cons, cons_zero, hd, tail_cons]; exact ih _ _ _ _ _ _ h
        | L =>
          cases l with
          | nil => simp [hd] at h
          | cons b l => simp only [hd] at h; simp only [TM.steps, TM.step, app_cons, cons_zero, hd, tail_cons]; exact ih _ _ _ _ _ _ h
    | nil =>
      simp only [plain] at h
      cases hd : δ q false with
      | none => simp [hd] at h
      | some v =>
        obtain ⟨y, d, s⟩ := v
        have e0 : app [] blank 0 = false := rfl
        have e1 : tail (app [] blank) = blank := rfl
        cases d with
        | R => simp only [hd] at h; simp only [TM.steps, TM.step, e0, e1, hd]; exact ih _ _ _ _ _ _ h
        | L =>
          cases l with
          | nil => simp [hd] at h
          | cons b l => simp only [hd] at h; simp only [TM.steps, TM.step, app_cons, cons_zero, tail_cons, e0, e1, hd]; exact ih _ _ _ _ _ _ h

/-- What a round needs: plain steps up to an entry into the right side, the states of the conversation from there on, which has period
`u.length`, and the number of its exchanges. -/
structure Round (Q : Type) where
  plain : Nat
  /-- the pairs (into the right side, out of it) of one period -/
  u : List (Q × Q)
  n : Nat

/-- The pairs (into the left side, out of it) that go with them; `q` is the state in which the period begins. -/
def turn (q : Q) : List (Q × Q) → List (Q × Q)
  | [] => []
  | [(_, p)] => [(p, q)]
  | (_, p) :: (q2, p2) :: u => (p, q2) :: turn q ((q2, p2) :: u)

/-- One round, with `Z` beyond the known cells on the left. -/
def round (Z : Tape) (O O' : Opts Q) (c : St Q) (d : Round Q) : Option (St Q) :=
  match plain δ d.plain (bits c.l.1 c.l.2) (bits c.r.1 c.r.2) c.q with
  | none => none
  | some (l, r, q) =>
    let k := d.n / d.u.length
    let t := d.n % d.u.length
    let v := turn q d.u
    match fit q d.u v, fit q (d.u.take t) (v.take t) with
    | some q1, some q2 =>
      if q1 = q ∧ d.u ≠ [] then
        match talk (δ := δ) (a := .R) O (Z := blank) ⟨true, fun _ => rfl⟩ (r.length, enc r) d.u k (d.u.take t),
          talk (δ := δ) (a := .L) O' (Z := Z) ⟨false, fun h => by cases h⟩ (l.length, enc l) v k (v.take t) with
        | some ⟨r', _⟩, some ⟨l', _⟩ => some ⟨l', r', q2⟩
        | _, _ => none
      else none
    | _, _ => none

omit [DecidableEq Q] in
theorem copies_length {α : Type} (u : List α) : ∀ n, (copies u n).length = n * u.length
  | 0 => by simp [copies]
  | n + 1 => by rw [copies, List.length_append, copies_length u n, Nat.succ_mul, Nat.add_comm]

/-- **A round is a run of the machine**, with two steps for every pair of exchanges. -/
theorem round_ok {Z : Tape} {O O' : Opts Q} {c c' : St Q} {d : Round Q} (h : round (δ := δ) Z O O' c d = some c') :
    ∃ k, 2 * d.n ≤ k ∧ TM.steps δ k (c.cfg Z) = some (c'.cfg Z) := by
  unfold round at h
  split at h
  · cases h
  · next l r q hp =>
    simp only [] at h
    split at h
    · next q1 q2 h1 h2 =>
      split at h
      · next hq =>
        split at h
        · next r' hr l' hl _ _ =>
          obtain ⟨rfl, hu⟩ := hq
          cases h
          obtain ⟨k, hk, hs⟩ := run_of_conv ((fit_append (fit_copies h1 _)).trans h2) hr hl
          rw [bits_enc, bits_enc] at hs
          refine ⟨d.plain + k, ?_, steps_seq δ (plain_ok Z _ _ _ _ _ _ _ hp) hs⟩
          rw [List.length_append, copies_length, List.length_take] at hk
          have h3 := Nat.div_add_mod d.n d.u.length
          rcases Nat.eq_zero_or_pos d.u.length with h0 | h0
          · exact absurd (List.length_eq_zero_iff.mp h0) hu
          · have h4 := Nat.mod_lt d.n h0
            rw [Nat.min_eq_left (Nat.le_of_lt h4), Nat.mul_comm (d.n / d.u.length)] at hk
            omega
        · cases h
      · cases h
    · cases h

end

end TM.Talk
