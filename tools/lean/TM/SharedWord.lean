import TM.Cascade

/-!
# Long words as trees with shared parts

A word in which the same pieces return again and again is stored once per piece. How it is cut up depends on its content alone, so that equal
pieces are cut alike wherever they stand: in even steps every run `x x … x` of equal items becomes one item, in odd steps neighbours `x y` with
the bits 0, 1 (pseudo-random, from the number of the item and of the step) become one item, until one item is left.

* `W`: a leaf, a pair, or a run of `n` equal parts. Equal trees get equal numbers (`Pool`).
* `Frag`: a word whose neighbours are not known yet. For each step it has the items at both ends whose cutting may still change (`steps`), and
  the items in the middle (`top`). `join` puts two of them together in one pass over the steps, `power` repeats one, `close` makes a tree.

Every operation returns its result with a proof of the word it stands for. Which pairs are formed does not matter for the proofs. The users
are in `TM/Talk.lean`.
-/

namespace TM.Talk

open TM.Cascade (copies copies_add key)

variable {α : Type}

inductive W (α : Type) where
  | leaf (id : Nat) (e : α)
  | pair (id : Nat) (l r : W α)
  | run (id : Nat) (x : W α) (n : Nat)

namespace W

def id : W α → Nat
  | leaf i _ => i
  | pair i _ _ => i
  | run i _ _ => i

def toList : W α → List α
  | leaf _ e => [e]
  | pair _ l r => l.toList ++ r.toList
  | run _ x n => copies x.toList n

/-- Equality, by pointer whenever that decides it. -/
def decEq [DecidableEq α] (a b : W α) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ =>
    match a, b with
    | leaf i q, leaf i' q' =>
      if e : i = i' ∧ q = q' then isTrue (by rw [e.1, e.2]) else isFalse (fun x => by injection x; exact e ⟨‹_›, ‹_›⟩)
    | pair i l r, pair i' l' r' =>
      if e : i = i' then
        match decEq l l' with
        | isFalse x => isFalse (fun y => by injection y; exact x ‹_›)
        | isTrue x =>
          match decEq r r' with
          | isFalse x => isFalse (fun y => by injection y; exact x ‹_›)
          | isTrue y => isTrue (by rw [e, x, y])
      else isFalse (fun x => by injection x; exact e ‹_›)
    | run i x n, run i' x' n' =>
      if e : i = i' ∧ n = n' then
        match decEq x x' with
        | isFalse x => isFalse (fun y => by injection y; exact x ‹_›)
        | isTrue x => isTrue (by rw [e.1, e.2, x])
      else isFalse (fun x => by injection x; exact e ⟨‹_›, ‹_›⟩)
    | leaf .., pair .. => isFalse (fun x => by injection x)
    | leaf .., run .. => isFalse (fun x => by injection x)
    | pair .., leaf .. => isFalse (fun x => by injection x)
    | pair .., run .. => isFalse (fun x => by injection x)
    | run .., leaf .. => isFalse (fun x => by injection x)
    | run .., pair .. => isFalse (fun x => by injection x)

instance [DecidableEq α] : DecidableEq (W α) := decEq

end W

/-- All trees made so far, a counter for their numbers, the results that may still be worked out, and a number for random choices. -/
structure Pool (α : Type) where
  tab : Std.HashMap UInt64 (W α)
  next : Nat
  left : Nat
  rnd : Nat

/-- Items with the number of times each is repeated. -/
abbrev Items (α : Type) := List (W α × Nat)

/-- The word of a row of items. -/
def il : Items α → List α
  | [] => []
  | (w, c) :: s => copies w.toList c ++ il s

theorem il_append (s t : Items α) : il (s ++ t) = il s ++ il t := by
  induction s with
  | nil => rfl
  | cons i s ih => obtain ⟨w, c⟩ := i; simp [il, ih]

theorem copies_mul (u : List α) (m : Nat) : ∀ n, copies (copies u m) n = copies u (m * n)
  | 0 => rfl
  | n + 1 => by rw [copies, copies_mul u m n, ← copies_add, Nat.mul_succ, Nat.add_comm]

theorem copies_one (u : List α) : copies u 1 = u := by simp [copies]

section
variable [DecidableEq α]

def mkPair (P : Pool α) (l r : W α) : Pool α × {n : W α // n.toList = l.toList ++ r.toList} :=
  let k := key (2 * l.id + 1) r.id
  let new : Unit → Pool α × {n : W α // n.toList = l.toList ++ r.toList} := fun _ =>
    let n := W.pair P.next l r
    ({ P with tab := P.tab.insert k n, next := P.next + 1 }, ⟨n, rfl⟩)
  match P.tab[k]? with
  | some e => match he : e with
    | .pair _ l' r' => if h : l' = l ∧ r' = r then (P, ⟨e, by rw [he, h.1, h.2]; rfl⟩) else new ()
    | _ => new ()
  | none => new ()

/-- `n` copies of a tree as one tree. -/
def mkRun (P : Pool α) (x : W α) (c : Nat) : Pool α × {n : W α // n.toList = copies x.toList c} :=
  if h1 : c = 1 then (P, ⟨x, by rw [h1, copies_one]⟩) else
  let k := key (2 * x.id) (if c < 4611686018427387904 then c else c % 2305843009213693951 + 4611686018427387904)
  let new : Unit → Pool α × {n : W α // n.toList = copies x.toList c} := fun _ =>
    let n := W.run P.next x c
    ({ P with tab := P.tab.insert k n, next := P.next + 1 }, ⟨n, rfl⟩)
  match P.tab[k]? with
  | some e => match he : e with
    | .run _ x' c' => if h : x' = x ∧ c' = c then (P, ⟨e, by rw [he, h.1, h.2]; rfl⟩) else new ()
    | _ => new ()
  | none => new ()

/-! ## One step of the cutting -/

def bit (id h : Nat) : Bool := key id (h + 77) >>> 63 == 1

/-- An item in front of others, joined to an equal first one. -/
def cons1 (i : W α × Nat) : Items α → Items α
  | [] => [i]
  | (w, c) :: s => if i.1.id = w.id ∧ i.1 = w then (w, i.2 + c) :: s else i :: (w, c) :: s

theorem il_cons1 (i : W α × Nat) (s : Items α) : il (cons1 i s) = copies i.1.toList i.2 ++ il s := by
  cases s with
  | nil => simp [cons1, il]
  | cons j s =>
    obtain ⟨w, c⟩ := j
    simp only [cons1]
    split
    · next h => simp only [il]; rw [h.2, copies_add, List.append_assoc]
    · simp [il]

def norm : Items α → Items α
  | [] => []
  | i :: s => cons1 i (norm s)

theorem il_norm : ∀ s : Items α, il (norm s) = il s
  | [] => rfl
  | (w, c) :: s => by rw [norm, il_cons1, il_norm s]; rfl

/-- Every run becomes one item. -/
def runs : (s : Items α) → Pool α → Pool α × {o : Items α // il o = il s}
  | [], P => (P, ⟨[], rfl⟩)
  | (w, c) :: s, P =>
    match mkRun P w c with
    | (P, ⟨n, h⟩) => match runs s P with
      | (P, ⟨o, h'⟩) => (P, ⟨(n, 1) :: o, by simp only [il, h, h', copies_one]⟩)

/-- Neighbours with the bits 0, 1 become one item. -/
def pairs (h : Nat) : (s : Items α) → Pool α → Pool α × {o : Items α // il o = il s}
  | [], P => (P, ⟨[], rfl⟩)
  | [i], P => (P, ⟨[i], rfl⟩)
  | (x, c) :: (y, d) :: s, P =>
    if hc : (c = 1 ∧ d = 1) ∧ bit x.id h = false ∧ bit y.id h = true then
      match mkPair P x y with
      | (P, ⟨n, h1⟩) => match pairs h s P with
        | (P, ⟨o, h2⟩) => (P, ⟨(n, 1) :: o, by simp only [il, h1, h2, hc.1.1, hc.1.2, copies_one, List.append_assoc]⟩)
    else match pairs h ((y, d) :: s) P with
      | (P, ⟨o, h2⟩) => (P, ⟨(x, c) :: o, by simp only [il] at h2 ⊢; rw [h2]⟩)

/-- Step `h` for items whose neighbours are known. -/
def mid (h : Nat) (s : Items α) (P : Pool α) : Pool α × {o : Items α // il o = il s} :=
  if h % 2 = 0 then
    match runs (norm s) P with
    | (P, ⟨o, e⟩) => (P, ⟨o, e.trans (il_norm s)⟩)
  else pairs h s P

/-- The item at the left end stays open if its neighbour could change its cutting. -/
def openL (h : Nat) : (s : Items α) → {p : Items α × Items α // il p.1 ++ il p.2 = il s}
  | [] => ⟨([], []), rfl⟩
  | i :: s => if h % 2 = 0 ∨ bit i.1.id h = true then ⟨([i], s), by simp [il]⟩ else ⟨([], i :: s), rfl⟩

/-- The same at the right end: first what is decided, then the open item. -/
def openR (h : Nat) : (s : Items α) → {p : Items α × Items α // il p.1 ++ il p.2 = il s}
  | [] => ⟨([], []), rfl⟩
  | [i] => if h % 2 = 0 ∨ bit i.1.id h = false then ⟨([], [i]), rfl⟩ else ⟨([i], []), by simp [il]⟩
  | i :: j :: s => match openR h (j :: s) with
    | ⟨(m, r), e⟩ => ⟨(i :: m, r), by simp only [il] at e ⊢; rw [List.append_assoc, e]⟩

/-! ## Words with open ends -/

structure Frag (α : Type) where
  steps : List (Items α × Items α)
  top : Items α

def den : List (Items α × Items α) → List α → List α
  | [], m => m
  | (l, r) :: s, m => il l ++ (den s m ++ il r)

def Frag.word (f : Frag α) : List α := den f.steps (il f.top)

def Frag.nil : Frag α := ⟨[], []⟩

omit [DecidableEq α] in
theorem word_nil : (Frag.nil : Frag α).word = [] := rfl

def fw : Option (Frag α) → List α
  | none => []
  | some f => f.word

/-- What the left word gives to step `h`: its open items on the left, the rest of it, and the items that meet the right word. -/
def giveL : (A : Option (Frag α)) → {p : Items α × Option (Frag α) × Items α // il p.1 ++ (fw p.2.1 ++ il p.2.2) = fw A}
  | none => ⟨([], none, []), rfl⟩
  | some ⟨[], t⟩ => ⟨([], none, t), rfl⟩
  | some ⟨(l, r) :: s, t⟩ => ⟨(l, some ⟨s, t⟩, r), rfl⟩

def giveR : (A : Option (Frag α)) → {p : Items α × Option (Frag α) × Items α // il p.1 ++ (fw p.2.1 ++ il p.2.2) = fw A}
  | none => ⟨([], none, []), rfl⟩
  | some ⟨[], t⟩ => ⟨(t, none, []), by simp [fw, Frag.word, den, il]⟩
  | some ⟨(l, r) :: s, t⟩ => ⟨(l, some ⟨s, t⟩, r), rfl⟩

/-- All items in a row, without the cutting. -/
def flat : List (Items α × Items α) → Items α → Items α
  | [], t => t
  | (l, r) :: s, t => l ++ (flat s t ++ r)

def flatO : Option (Frag α) → Items α
  | none => []
  | some f => flat f.steps f.top

omit [DecidableEq α] in
theorem il_flatO (A : Option (Frag α)) : il (flatO A) = fw A := by
  cases A with
  | none => rfl
  | some f =>
    obtain ⟨s, t⟩ := f
    simp only [flatO, fw, Frag.word]
    induction s with
    | nil => rfl
    | cons p s ih => simp only [flat, den, il_append, ih]

def single (s : Items α) : Bool := match s with
  | [] => true
  | [_] => true
  | _ => false

omit [DecidableEq α] in
theorem fw_none : fw (none : Option (Frag α)) = [] := rfl

omit [DecidableEq α] in
theorem glue1 {l l1 r1 r' s s1 s2 r m l' : Items α} (e1 : il l1 ++ il s1 = il s) (e2 : il s2 ++ il r1 = il s1)
    (hs : il s = il r ++ (il m ++ il l')) : il (l ++ l1) ++ ((fw none ++ (il s2 ++ fw none)) ++ il (r1 ++ r')) =
      (il l ++ (fw none ++ il r)) ++ (il m ++ (il l' ++ (fw none ++ il r'))) := by
  have h : il l1 ++ (il s2 ++ il r1) = il r ++ (il m ++ il l') := by rw [e2, e1, hs]
  have h' := congrArg (fun x => il l ++ (x ++ il r')) h
  simpa only [fw_none, il_append, List.nil_append, List.append_nil, List.append_assoc] using h'

omit [DecidableEq α] in
theorem glue2 {l l1 r' s s1 r m l' : Items α} {b : List α} (e1 : il l1 ++ il s1 = il s)
    (hs : il s = il r ++ (il m ++ il l')) : il (l ++ l1) ++ ((fw none ++ (il s1 ++ b)) ++ il r') =
      (il l ++ (fw none ++ il r)) ++ (il m ++ (il l' ++ (b ++ il r'))) := by
  have h' := congrArg (fun x => il l ++ (x ++ (b ++ il r'))) (e1.trans hs)
  simpa only [fw_none, il_append, List.nil_append, List.append_nil, List.append_assoc] using h'

omit [DecidableEq α] in
theorem glue3 {l r1 r' s s2 r m l' : Items α} {a : List α} (e2 : il s2 ++ il r1 = il s)
    (hs : il s = il r ++ (il m ++ il l')) : il l ++ ((a ++ (il s2 ++ fw none)) ++ il (r1 ++ r')) =
      (il l ++ (a ++ il r)) ++ (il m ++ (il l' ++ (fw none ++ il r'))) := by
  have h' := congrArg (fun x => il l ++ (a ++ (x ++ il r'))) (e2.trans hs)
  simpa only [fw_none, il_append, List.nil_append, List.append_nil, List.append_assoc] using h'

/-- From step `h` on: what is left of the left word, the items between, what is left of the right word. -/
def joinGo : Nat → (h : Nat) → (A : Option (Frag α)) → (m : Items α) → (B : Option (Frag α)) → Pool α →
    Pool α × {r : Frag α // r.word = fw A ++ (il m ++ fw B)}
  | 0, _, A, m, B, P => (P, ⟨⟨[], flatO A ++ (m ++ flatO B)⟩, by simp only [Frag.word, den, il_append, il_flatO]⟩)
  | n + 1, h, A, m, B, P =>
    match giveL A, giveR B with
    | ⟨(l, A', r), h1⟩, ⟨(l', B', r'), h2⟩ =>
      let s := if h % 2 = 0 then norm (r ++ (m ++ l')) else r ++ (m ++ l')
      have hs : il s = il r ++ (il m ++ il l') := by
        show il (if h % 2 = 0 then norm (r ++ (m ++ l')) else r ++ (m ++ l')) = _
        split <;> simp only [il_norm, il_append]
      match A', B', h1, h2 with
      | none, none, h1, h2 =>
        if single s then (P, ⟨⟨[], l ++ (s ++ r')⟩, by
          show il (l ++ (s ++ r')) = _
          rw [← h1, ← h2]
          simp only [fw_none, List.nil_append, il_append, hs, List.append_assoc]⟩)
        else
          match openL h s with
          | ⟨(l1, s1), e1⟩ => match openR h s1 with
            | ⟨(s2, r1), e2⟩ => match mid h s2 P with
              | (P, ⟨o, e3⟩) => match joinGo n (h + 1) none o none P with
                | (P, ⟨f, e4⟩) => (P, ⟨⟨(l ++ l1, r1 ++ r') :: f.steps, f.top⟩, by
                    show il (l ++ l1) ++ (f.word ++ il (r1 ++ r')) = _
                    rw [← h1, ← h2, e4, e3]
                    exact glue1 e1 e2 hs⟩)
      | none, some B', h1, h2 =>
        match openL h s with
        | ⟨(l1, s1), e1⟩ => match mid h s1 P with
          | (P, ⟨o, e3⟩) => match joinGo n (h + 1) none o (some B') P with
            | (P, ⟨f, e4⟩) => (P, ⟨⟨(l ++ l1, r') :: f.steps, f.top⟩, by
                show il (l ++ l1) ++ (f.word ++ il r') = _
                rw [← h1, ← h2, e4, e3]
                exact glue2 e1 hs⟩)
      | some A', none, h1, h2 =>
        match openR h s with
        | ⟨(s2, r1), e2⟩ => match mid h s2 P with
          | (P, ⟨o, e3⟩) => match joinGo n (h + 1) (some A') o none P with
            | (P, ⟨f, e4⟩) => (P, ⟨⟨(l, r1 ++ r') :: f.steps, f.top⟩, by
                show il l ++ (f.word ++ il (r1 ++ r')) = _
                rw [← h1, ← h2, e4, e3]
                exact glue3 e2 hs⟩)
      | some A', some B', h1, h2 =>
        match mid h s P with
        | (P, ⟨o, e3⟩) => match joinGo n (h + 1) (some A') o (some B') P with
          | (P, ⟨f, e4⟩) => (P, ⟨⟨(l, r') :: f.steps, f.top⟩, by
              show il l ++ (f.word ++ il r') = _
              rw [← h1, ← h2, e4, e3, hs]
              simp only [List.append_assoc]⟩)

/-- Two words one after the other. -/
def join (A B : Frag α) (P : Pool α) : Pool α × {r : Frag α // r.word = A.word ++ B.word} :=
  match A, B with
  | ⟨[], []⟩, B => (P, ⟨B, rfl⟩)
  | A, ⟨[], []⟩ => (P, ⟨A, (List.append_nil _).symm⟩)
  | A, B => match joinGo 300 0 (some A) [] (some B) P with
    | (P, ⟨r, h⟩) => (P, ⟨r, h⟩)

/-! ## Powers -/

def power0 (f : Frag α) (k : Nat) (P : Pool α) : Pool α × {r : Frag α // r.word = copies f.word k} :=
  if h0 : k = 0 then (P, ⟨Frag.nil, by rw [h0]; rfl⟩)
  else if h1 : k = 1 then (P, ⟨f, by rw [h1, copies_one]⟩)
  else
    match power0 f (k / 2) P with
    | (P, ⟨g, e⟩) => match join g g P with
      | (P, ⟨d, e'⟩) =>
        if h2 : k % 2 = 0 then (P, ⟨d, by rw [e', e, ← copies_add]; congr 1; omega⟩)
        else match join d f P with
          | (P, ⟨r, e2⟩) => (P, ⟨r, by rw [e2, e', e, ← copies_add]; conv => lhs; rhs; rw [← copies_one f.word]
                                       rw [← copies_add]; congr 1; omega⟩)
termination_by k
decreasing_by omega

omit [DecidableEq α] in
/-- If `d` more `U` in the middle of `F^b` give `F^(b + j)`, then `d m` more give `F^(b + j m)`. -/
theorem insert_run {F U X Y : List α} {b j c d : Nat} (h1 : copies F b = X ++ (copies U c ++ Y))
    (h2 : copies F (b + j) = X ++ (copies U (c + d) ++ Y)) (m : Nat) : copies F (b + j * m) = X ++ (copies U (c + d * m) ++ Y) := by
  have h3 : (copies F j ++ X) ++ (copies U c ++ Y) = (X ++ copies U d) ++ (copies U c ++ Y) := by
    rw [List.append_assoc, ← h1, ← copies_add, Nat.add_comm j b, h2, Nat.add_comm c d, copies_add]
    simp only [List.append_assoc]
  have h4 : copies F j ++ X = X ++ copies U d := List.append_cancel_right h3
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [show b + j * (m + 1) = j + (b + j * m) by rw [Nat.mul_succ]; omega, copies_add, ih, ← List.append_assoc, h4,
      show c + d * (m + 1) = d + (c + d * m) by rw [Nat.mul_succ]; omega, copies_add U d]
    simp only [List.append_assoc]

omit [DecidableEq α] in
theorem den_run (s : List (Items α × Items α)) (u : List α) : ∃ X Y, ∀ c, den s (copies u c) = X ++ (copies u c ++ Y) := by
  induction s with
  | nil => exact ⟨[], [], fun c => by simp [den]⟩
  | cons p s ih =>
    obtain ⟨X, Y, h⟩ := ih
    exact ⟨il p.1 ++ X, Y ++ il p.2, fun c => by simp only [den, h, List.append_assoc]⟩

/-- `k` copies, from `b` copies on. A long power has one run in the middle, and more copies only make that run longer. -/
def powerFrom (f : Frag α) (k : Nat) : Nat → (b : Nat) → Pool α → Pool α × {r : Frag α // r.word = copies f.word k}
  | 0, _, P => power0 f k P
  | n + 1, b, P =>
    if k < 4 * b then power0 f k P else
    match power0 f b P with
    | (P, ⟨g, hg⟩) => match join g g P with
      | (P, ⟨g2, hg2⟩) =>
        match g, g2, hg, hg2 with
        | ⟨s, [(u, c)]⟩, ⟨s', [(u', c')]⟩, hg, hg2 =>
          if h : s' = s ∧ u' = u ∧ c' = c + (c' - c) ∧ b + b * ((k - b) / b) + (k - b) % b = k then
            match power0 f ((k - b) % b) P with
            | (P, ⟨e, he⟩) => match join ⟨s, [(u, c + (c' - c) * ((k - b) / b))]⟩ e P with
              | (P, ⟨r, hr⟩) => (P, ⟨r, by
                  obtain ⟨X, Y, hx⟩ := den_run s u.toList
                  have e1 := hx c
                  have e2 := hx (c + (c' - c))
                  rw [hg, ← copies_add] at hg2
                  simp only [Frag.word, il, List.append_nil] at hg hg2 hr he ⊢
                  rw [h.1, h.2.1, h.2.2.1] at hg2
                  rw [hr, he, hx, ← insert_run (hg.symm.trans e1) (hg2.symm.trans e2), ← copies_add, h.2.2.2]⟩)
          else powerFrom f k n (4 * b) P
        | _, _, _, _ => powerFrom f k n (4 * b) P

/-- `k` copies. -/
def power (f : Frag α) (k : Nat) (P : Pool α) : Pool α × {r : Frag α // r.word = copies f.word k} :=
  match f with
  | ⟨[], [(u, c)]⟩ => (P, ⟨⟨[], [(u, c * k)]⟩, by
      show copies u.toList (c * k) ++ [] = copies (copies u.toList c ++ []) k
      rw [List.append_nil, List.append_nil, copies_mul]⟩)
  | f => powerFrom f k 4 16 P

end
end TM.Talk
