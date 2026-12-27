import TM.Basic
import Std.Data.HashMap

/-!
# A checked memoized simulator (counters nested in counters), for any machine

The tape is a binary tree whose leaves are short words.  `run t d q` follows the head from an edge of the word `t`
(moving right onto its first cell when `d = false`, moving left onto its last cell when `d = true`) until it leaves the
word again, and is memoized; a word met before is crossed in one lookup.  Inside a node the head goes back and forth
between the two children, so a counter whose digits sit at different depths of the tree is crossed one digit per level,
and nested counters cost time logarithmic in their steps.  This is the method of `tools/c/treememo.cpp`.

Every result carries its proof (`Valid`): for all surroundings `L`, `R` of the word, so many steps lead from the one
edge to the other.  A memo entry stores its own key and that proof, and a lookup compares the key, so nothing has
to be proved about the hash tables or the hashes.  The comparison is fast because equal trees are shared (`intern`) and
equal pointers are equal.  The shape of the tree is chosen by unverified code: borders between blocks that the head
crosses often (counted during the run) are put deep in the tree.  A bad shape only makes the run slow.
The run goes in rounds of a bounded number of moves; a round may stop with the head anywhere, and the tree is then built
anew with the counts of that round (as in `tools/tapememo`, whose results it repeats with proofs).

`run_ok`: when `reach` reports at least `N`, the machine makes `N` steps from blank tape without halting.
-/

namespace TM
namespace Memo

variable {Q : Type} [DecidableEq Q] [Hashable Q]

/-! ## Trees -/

/-- A word as a tree, with cached hash and number of leaves (`h`, `n` are data, nothing is claimed about them). -/
inductive T
  | leaf (h : UInt64) (w : List Bool)
  | node (h : UInt64) (n : Nat) (l r : T)
  deriving Inhabited

namespace T

/-- The word. -/
def cells : T → List Bool
  | leaf _ w => w
  | node _ _ l r => l.cells ++ r.cells

/-- The same without appending. -/
def cellsA : T → List Bool → List Bool
  | leaf _ w, a => w ++ a
  | node _ _ l r, a => l.cellsA (r.cellsA a)

theorem cellsA_eq : ∀ (t : T) (a : List Bool), t.cellsA a = t.cells ++ a
  | leaf _ _, _ => rfl
  | node _ _ l r, a => by simp [cellsA, cells, cellsA_eq l, cellsA_eq r]

def cellsF (t : T) : List Bool := t.cellsA []

@[csimp] theorem cells_eq : @cells = @cellsF := by
  funext t; simp [cellsF, cellsA_eq]

def hash : T → UInt64
  | leaf h _ => h
  | node h _ _ _ => h

/-- The number of leaves, as recorded. -/
def size : T → Nat
  | leaf _ _ => 1
  | node _ n _ _ => n

/-- Equality, by pointer or hash whenever that decides it. -/
def decEq (a b : T) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ =>
    match a, b with
    | leaf h w, leaf h' w' =>
      if e : h = h' ∧ w = w' then isTrue (by rw [e.1, e.2]) else isFalse (fun x => by injection x; exact e ⟨‹_›, ‹_›⟩)
    | leaf .., node .. => isFalse (fun x => by injection x)
    | node .., leaf .. => isFalse (fun x => by injection x)
    | node h n l r, node h' n' l' r' =>
      if e : h = h' ∧ n = n' then
        match decEq l l' with
        | isFalse x => isFalse (fun y => by injection y; exact x ‹_›)
        | isTrue x =>
          match decEq r r' with
          | isFalse x => isFalse (fun y => by injection y; exact x ‹_›)
          | isTrue y => isTrue (by rw [e.1, e.2, x, y])
      else isFalse (fun x => by injection x; exact e ⟨‹_›, ‹_›⟩)

instance : DecidableEq T := decEq

/-- The words left and right of the border in front of leaf `i`. -/
def split : T → Nat → List Bool × List Bool
  | leaf _ w, _ => ([], w)
  | node _ _ l r, i =>
    if i = l.size then (l.cells, r.cells)
    else if i < l.size then ((l.split i).1, (l.split i).2 ++ r.cells)
    else (l.cells ++ (r.split (i - l.size)).1, (r.split (i - l.size)).2)

/-- The same without appending. -/
def splitA : T → Nat → List Bool → List Bool × List Bool
  | leaf _ w, _, a => ([], w ++ a)
  | node _ _ l r, i, a =>
    if i = l.size then (l.cells, r.cellsA a)
    else if i < l.size then l.splitA i (r.cellsA a)
    else let p := r.splitA (i - l.size) a; (l.cellsA p.1, p.2)

theorem splitA_eq : ∀ (t : T) (i : Nat) (a : List Bool), t.splitA i a = ((t.split i).1, (t.split i).2 ++ a)
  | leaf _ _, _, _ => rfl
  | node _ _ l r, i, a => by
    simp only [splitA, split, splitA_eq l, splitA_eq r, cellsA_eq]
    split
    · rfl
    · split <;> simp

def splitF (t : T) (i : Nat) : List Bool × List Bool := t.splitA i []

@[csimp] theorem split_eq : @split = @splitF := by
  funext t i; simp [splitF, splitA_eq]

end T

def mix (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 31)) * 0x7fb5d329728ea185
  let x := (x ^^^ (x >>> 27)) * 0x81dadef4bc2dd44d
  x ^^^ (x >>> 33)

def mkLeaf (w : List Bool) : T := .leaf (mix (w.foldl (fun h b => 2 * h + if b then 1 else 0) 1)) w

def mkNode (l r : T) : T := .node (mix (l.hash * 3 + mix (r.hash + 0x9e3779b97f4a7c15))) (l.size + r.size) l r

/-! ## What a run of the head through a word means -/

variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The head has just crossed the border between `l` and `r`, to the left (`d = true`) or to the right. -/
def edge (d : Bool) (l r : Tape) (q : Q) : Cfg Q := if d then ⟨tail l, cons (l 0) r, q⟩ else ⟨l, r, q⟩

/-- The head enters the word `w` between `L` and `R`: at its right end if `d`, else at its left end. -/
def ent (w : List Bool) (d : Bool) (q : Q) (L R : Tape) : Cfg Q :=
  if d then edge true (app w.reverse L) R q else edge false L (app w R) q

/-- The head leaves the word `w` between `L` and `R`: to the left if `d`, else to the right. -/
def exi (w : List Bool) (d : Bool) (q : Q) (L R : Tape) : Cfg Q :=
  if d then edge true L (app w R) q else edge false (app w.reverse L) R q

/-- `n` steps from the family `S` to leaving the word `w`. -/
def To (S : Tape → Tape → Cfg Q) (w : List Bool) (d : Bool) (q : Q) (n : Nat) : Prop :=
  ∀ L R, steps δ n (S L R) = some (exi w d q L R)

/-- The head inside the word `l ++ r`, entering the child `r` (if `c`) or `l`. -/
def ins (l r : List Bool) (c d : Bool) (q : Q) (L R : Tape) : Cfg Q :=
  if c then ent r d q (app l.reverse L) R else ent l d q L (app r R)

omit [DecidableEq Q] [Hashable Q] in
/-- Leaving a child: either into the other child, or out of the whole word. -/
theorem exi_l_true (l r : List Bool) (q : Q) (L R : Tape) : exi l true q L (app r R) = exi (l ++ r) true q L R := by
  simp [exi, app_app]

omit [DecidableEq Q] [Hashable Q] in
theorem exi_l_false (l r : List Bool) (q : Q) (L R : Tape) : exi l false q L (app r R) = ins l r true false q L R := rfl

omit [DecidableEq Q] [Hashable Q] in
theorem exi_r_true (l r : List Bool) (q : Q) (L R : Tape) :
    exi r true q (app l.reverse L) R = ins l r false true q L R := rfl

omit [DecidableEq Q] [Hashable Q] in
theorem exi_r_false (l r : List Bool) (q : Q) (L R : Tape) :
    exi r false q (app l.reverse L) R = exi (l ++ r) false q L R := by
  simp [exi, app_app]

/-! ## Leaves -/

/-- The record of a run in a node (unverified): a number of its own, how often the border between the children was
crossed, and the records of the runs in the left and in the right child.  Remembered runs are shared, so this is a graph. -/
inductive Rec
  | leaf
  | node (id k : Nat) (ls rs : List Rec)
  deriving Inhabited

/-- The result of a run that leaves the word: the new word, the side, the state, the number of steps, and (unverified)
its record. -/
structure Res (S : Tape → Tape → Cfg Q) where
  t : T
  d : Bool
  q : Q
  n : Nat
  c : Rec
  ok : To δ S t.cells d q n

/-- The result of any run: it leaves the word, or it is stopped with the head just past the border of `l` and `r`. -/
inductive Out (S : Tape → Tape → Cfg Q)
  | exit (r : Res δ S)
  | pause (l r : T) (d : Bool) (q : Q) (n : Nat) (c : Rec)
      (ok : ∀ L R, steps δ n (S L R) = some (edge d (app l.cells.reverse L) (app r.cells R) q))
  | fail

/-- Plain steps inside a leaf. -/
def leafRun (S : Tape → Tape → Cfg Q) : Nat → (l r : List Bool) → (q : Q) → (n : Nat) →
    (∀ L R, steps δ n (S L R) = some ⟨app l L, app r R, q⟩) → Option (Res δ S)
  | 0, _, _, _, _, _ => none
  | _ + 1, l, [], q, n, h => some ⟨mkLeaf l.reverse, false, q, n, .leaf, fun L R => by
      rw [h L R]; simp [mkLeaf, T.cells, exi, edge]⟩
  | f + 1, l, a :: r, q, n, h =>
    match e : δ q a with
    | none => none
    | some (b, .R, q') => leafRun S f (b :: l) r q' (n + 1) fun L R =>
        steps_seq δ (h L R) (by simp [steps, step, e])
    | some (b, .L, q') =>
      match l with
      | [] => some ⟨mkLeaf (b :: r), true, q', n + 1, .leaf, fun L R =>
          steps_seq δ (h L R) (by simp [steps, step, e, mkLeaf, T.cells, exi, edge])⟩
      | x :: l => leafRun S f l (x :: b :: r) q' (n + 1) fun L R =>
          steps_seq δ (h L R) (by simp [steps, step, e])

def runLeaf (w : List Bool) (d : Bool) (q : Q) : Option (Res δ (ent w d q)) :=
  match d with
  | false => leafRun δ _ 100000 [] w q 0 fun L R => by simp [ent, edge]
  | true =>
    match e : w.reverse with
    | [] => none
    | x :: l => leafRun δ _ 100000 l [x] q 0 fun L R => by simp [ent, edge, e]

/-! ## The memo and the run -/

/-- A memo entry, with its key. -/
structure Ent where
  t : T
  d : Bool
  q : Q
  r : Res δ (ent t.cells d q)

/-- The tables; `it` the number of moves between children, `id` the number of records so far, `mem` the size of the memo in words, about; the tables are
emptied when it passes `lim`. -/
structure St where
  memo : Std.HashMap UInt64 (Ent δ) := {}
  nodes : Std.HashMap UInt64 T := {}
  it : Nat := 0
  id : Nat := 0
  mem : Nat := 0
  lim : Nat

/-- The shared copy of `t`. -/
def intern (s : St δ) (t : T) : St δ × {t' : T // t' = t} :=
  match s.nodes[t.hash]? with
  | some t' => if h : t' = t then (s, ⟨t', h⟩) else (s, ⟨t, rfl⟩)
  | none =>
    let ⟨m, ns, it, id, z, lm⟩ := s
    (⟨m, ns.insert t.hash t, it, id, z, lm⟩, ⟨t, rfl⟩)

/-- The number of crossings in a record. -/
def Rec.count : Rec → Nat
  | .leaf => 0
  | .node _ k _ _ => k

/-- A new record. -/
def record (s : St δ) (k : Nat) (ls rs : List Rec) : St δ × Rec :=
  let ⟨m, ns, it, id, z, lm⟩ := s
  (⟨m, ns, it, id + 1, z, lm⟩, .node id k ls rs)

abbrev RunFn := (s : St δ) → (t : T) → (d : Bool) → (q : Q) → St δ × Out δ (ent t.cells d q)

variable {S : Tape → Tape → Cfg Q}

/-- The two ways out of a node after a run in its left child. -/
def outL (s : St δ) (l' r : T) (q : Q) (n : Nat) (c : Rec)
    (h : ∀ L R, steps δ n (S L R) = some (exi l'.cells true q L (app r.cells R))) : St δ × Out δ S :=
  let (s, t) := intern δ s (mkNode l' r)
  (s, .exit ⟨t.1, true, q, n, c, fun L R => by
    rw [t.2]; exact (h L R).trans (congrArg some (exi_l_true ..))⟩)

def outR (s : St δ) (l r' : T) (q : Q) (n : Nat) (c : Rec)
    (h : ∀ L R, steps δ n (S L R) = some (exi r'.cells false q (app l.cells.reverse L) R)) : St δ × Out δ S :=
  let (s, t) := intern δ s (mkNode l r')
  (s, .exit ⟨t.1, false, q, n, c, fun L R => by
    rw [t.2]; exact (h L R).trans (congrArg some (exi_r_false ..))⟩)

/-- Stopped in the left child, or in the right one. -/
def pauseL (a b r : T) (d : Bool) (q : Q) (n : Nat) (c : Rec)
    (h : ∀ L R, steps δ n (S L R) = some (edge d (app a.cells.reverse L) (app b.cells (app r.cells R)) q)) : Out δ S :=
  .pause a (mkNode b r) d q n c fun L R => by simpa [mkNode, T.cells, app_app] using h L R

def pauseR (l a b : T) (d : Bool) (q : Q) (n : Nat) (c : Rec)
    (h : ∀ L R, steps δ n (S L R) = some (edge d (app a.cells.reverse (app l.cells.reverse L)) (app b.cells R) q)) : Out δ S :=
  .pause (mkNode l a) b d q n c fun L R => by simpa [mkNode, T.cells, app_app] using h L R

/-- The head inside a node, about to enter the child `c`; the run stops after `cap` moves between children. -/
def loop (rec : RunFn δ) (cap : Nat) : Nat → St δ → (l r : T) → (c d : Bool) → (q : Q) →
    (k : Nat) → (ls rs : List Rec) → (n : Nat) → (∀ L R, steps δ n (S L R) = some (ins l.cells r.cells c d q L R)) →
    St δ × Out δ S
  | 0, s, _, _, _, _, _, _, _, _, _, _ => (s, .fail)
  | f + 1, ⟨m, ns, it, id, z, lm⟩, l, r, c, d, q, x, ls, rs, n, h =>
    if hc : cap ≤ it ∧ c = !d then
      (⟨m, ns, it, id + 1, z, lm⟩, .pause l r d q n (.node id x ls rs) fun L R => by
        rw [h L R, hc.2]; cases d <;> simp [ins, ent])
    else
    let s : St δ := ⟨m, ns, it + 1, id, z, lm⟩
    match c with
    | false =>
      match rec s l d q with
      | (s, .fail) => (s, .fail)
      | (s, .pause a b d' q' k c' ok) =>
        let (s, c) := record δ s x (c' :: ls) rs
        (s, pauseL δ a b r d' q' (n + k) c fun L R => steps_seq δ (h L R) (ok L (app r.cells R)))
      | (s, .exit ⟨l', d', q', k, c', ok⟩) =>
        match d' with
        | true =>
          let (s, c) := record δ s x (c' :: ls) rs
          outL δ s l' r q' (n + k) c fun L R => steps_seq δ (h L R) (ok L (app r.cells R))
        | false =>
          loop rec cap f s l' r true false q' (x + 1) (c' :: ls) rs (n + k) fun L R =>
            steps_seq δ (h L R) (ok L (app r.cells R))
    | true =>
      match rec s r d q with
      | (s, .fail) => (s, .fail)
      | (s, .pause a b d' q' k c' ok) =>
        let (s, c) := record δ s x ls (c' :: rs)
        (s, pauseR δ l a b d' q' (n + k) c fun L R =>
          steps_seq δ (h L R) (ok (app l.cells.reverse L) R))
      | (s, .exit ⟨r', d', q', k, c', ok⟩) =>
        match d' with
        | false =>
          let (s, c) := record δ s x ls (c' :: rs)
          outR δ s l r' q' (n + k) c fun L R => steps_seq δ (h L R) (ok (app l.cells.reverse L) R)
        | true =>
          loop rec cap f s l r' false true q' (x + 1) ls (c' :: rs) (n + k) fun L R =>
            steps_seq δ (h L R) (ok (app l.cells.reverse L) R)

def FUEL : Nat := 1000000000000

/-- The head enters the word `t`, which is not in the memo. -/
def miss (rec : RunFn δ) (cap : Nat) : RunFn δ := fun s t d q =>
  match t with
  | .leaf _ w =>
    match runLeaf δ w d q with
    | none => (s, .fail)
    | some ⟨t', d', q', n, c, ok⟩ =>
      let (s, t'') := intern δ s t'
      (s, .exit ⟨t''.1, d', q', n, c, by rw [t''.2]; exact ok⟩)
  | .node _ _ l r =>
    loop δ rec cap FUEL s l r d d q 0 [] [] 0 fun L R => by
      cases d <;> simp [ent, ins, T.cells, app_app]

/-- The head enters the word `t`: look it up, or run it in the children. -/
def run (cap : Nat) : Nat → RunFn δ
  | 0, s, _, _, _ => (s, .fail)
  | f + 1, s, t, d, q =>
    let key := mix (t.hash + (Hashable.hash q) * 2 + if d then 1 else 0)
    let hit : Option (Res δ (ent t.cells d q)) :=
      match s.memo[key]? with
      | none => none
      | some ⟨t', d', q', r⟩ => if h : t' = t ∧ d' = d ∧ q' = q then some (h.1 ▸ h.2.1 ▸ h.2.2 ▸ r) else none
    match hit with
    | some r => (s, .exit r)
    | none =>
      match miss δ (run cap f) cap s t d q with
      | (⟨m, ns, it, id, z, lm⟩, .exit r) =>
        if lm ≤ z then (⟨{}, {}, it, id, 0, lm⟩, .exit r)
        else (⟨m.insert key ⟨t, d, q, r⟩, ns, it, id, z + 60 + 6 * r.c.count, lm⟩, .exit r)
      | x => x

/-- The head has just crossed the border in front of leaf `i` of `t`, not at an end of `t`; follow it. -/
def runFrom (rec : RunFn δ) (cap : Nat) : (t : T) → (s : St δ) → (i : Nat) → (d : Bool) → (q : Q) →
    St δ × Out δ (fun L R => edge d (app (t.split i).1.reverse L) (app (t.split i).2 R) q)
  | .leaf _ _, s, _, _, _ => (s, .fail)
  | .node _ _ l r, s, i, d, q =>
    if e : i = l.size then
      loop δ rec cap FUEL s l r (!d) d q 1 [] [] 0 fun L R => by
        cases d <;> simp [T.split, e, ins, ent]
    else if e' : i < l.size then
      match runFrom rec cap l s i d q with
      | (s, .fail) => (s, .fail)
      | (s, .pause a b d' q' k c' ok) =>
        let (s, c) := record δ s 0 [c'] []
        (s, pauseL δ a b r d' q' k c fun L R => by
          simpa [T.split, e, e', app_app] using ok L (app r.cells R))
      | (s, .exit ⟨l', d', q', k, c', ok⟩) =>
        match d' with
        | true =>
          let (s, c) := record δ s 0 [c'] []
          outL δ s l' r q' k c fun L R => by simpa [T.split, e, e', app_app] using ok L (app r.cells R)
        | false =>
          loop δ rec cap FUEL s l' r true false q' 1 [c'] [] k fun L R => by
            have := (ok L (app r.cells R)).trans (congrArg some (exi_l_false ..))
            simpa [T.split, e, e', app_app] using this
    else
      match runFrom rec cap r s (i - l.size) d q with
      | (s, .fail) => (s, .fail)
      | (s, .pause a b d' q' k c' ok) =>
        let (s, c) := record δ s 0 [] [c']
        (s, pauseR δ l a b d' q' k c fun L R => by
          simpa [T.split, e, e', app_app] using ok (app l.cells.reverse L) R)
      | (s, .exit ⟨r', d', q', k, c', ok⟩) =>
        match d' with
        | false =>
          let (s, c) := record δ s 0 [] [c']
          outR δ s l r' q' k c fun L R => by
            simpa [T.split, e, e', app_app] using ok (app l.cells.reverse L) R
        | true =>
          loop δ rec cap FUEL s l r' false true q' 1 [] [c'] k fun L R => by
            have := (ok (app l.cells.reverse L) R).trans (congrArg some (exi_r_true ..))
            simpa [T.split, e, e', app_app] using this

/-! ## The whole tape -/

/-- The tape as two words with the head just past their border; `i` (unverified) leaves are in the left one. -/
structure Top (q0 : Q) where
  l : List Bool
  r : List Bool
  d : Bool
  q : Q
  n : Nat
  i : Nat
  ok : steps δ n (blankCfg q0) = some (edge d (app l.reverse blank) (app r blank) q)

/-- A blank block of `n` cells. -/
def zs (n : Nat) : List Bool := List.replicate n false

theorem app_zs (n : Nat) : app (zs n) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zs, List.replicate_succ, app_cons, ← zs, ih, cons_false_blank]

theorem rev_zs (n : Nat) : (zs n).reverse = zs n := List.reverse_replicate ..

/-- The word cut into leaves of the lengths `lens`. -/
def blocks (w : List Bool) (lens : Array Nat) : Array T :=
  (lens.foldl (fun (a, w) k => (a.push (mkLeaf (w.take k)), w.drop k)) (#[], w)).1

/-! Weights of borders can differ by factors far beyond the range of a `Float`, so they are kept as logarithms (base 2),
and sums are taken of numbers `m * 2 ^ (512 * e)`. Nothing is proved about any of this. -/

def f0 : Float := 0
def never : Float := -1e18
def step512 : Float := 512
def big : Float := Float.scaleB 1 512
def small : Float := Float.scaleB 1 (-512)
def one : Float := 1
def logFifth : Float := Float.log2 0.2

/-- The number `m * 2 ^ (512 * e)`. -/
structure W where
  m : Float
  e : Float
  deriving Inhabited

namespace W
def norm (m e : Float) : W := if m < big then ⟨m, e⟩ else ⟨m * small, e + one⟩
def add (a b : W) : W :=
  if a.e == b.e then norm (a.m + b.m) a.e
  else if a.e < b.e then (if a.e + one == b.e then norm (b.m + a.m * small) b.e else b)
  else (if b.e + one == a.e then norm (a.m + b.m * small) a.e else a)
def mul (a : W) (k : Nat) : W := norm (a.m * k.toUInt64.toFloat) a.e
def log (a : W) : Float := if a.m ≤ f0 then never else a.m.log2 + step512 * a.e
end W

/-- `log2 (2 ^ a + 2 ^ b)` -/
def logAdd (a b : Float) : Float :=
  let (a, b) := if a < b then (b, a) else (a, b)
  a + (one + (b - a).exp2).log2

/-- The border crossed least often among those after `best`, up to the end `j`; the one next to the middle of those. -/
def scan (w : FloatArray) (mid : Float) : Nat → Nat → Nat → Float → Float → Nat
  | 0, _, best, _, _ => best
  | f + 1, k, best, bv, bd =>
    let v := w.get! k
    if bv < v then scan w mid f (k + 1) best bv bd else
    let d := (k.toUInt64.toFloat - mid).abs
    if v < bv || d < bd then scan w mid f (k + 1) k v d else scan w mid f (k + 1) best bv bd

/-- The tree on leaves `i ≤ · < j`, cut at the border crossed least often. -/
partial def build (bl : Array T) (w : FloatArray) (i j : Nat) (s : St δ) : St δ × T :=
  if j ≤ i + 1 then
    let (s, t) := intern δ s (bl[i]!)
    (s, t.1)
  else
    let mid := (i + j - 2).toUInt64.toFloat / 2
    let best := scan w mid (j - 2 - i) (i + 1) i (w.get! i) (mid - i.toUInt64.toFloat)
    let (s, l) := build bl w i (best + 1) s
    let (s, r) := build bl w (best + 1) j s
    let (s, t) := intern δ s (mkNode l r)
    (s, t.1)

/-- Records with the number of times each is used. -/
abbrev Used := Std.HashMap Nat (W × Rec)

def Used.add (u : Used) (w : W) (l : List Rec) : Used :=
  l.foldl (init := u) fun u r =>
    match r with
    | .leaf => u
    | .node id .. => u.alter id fun | none => some (w, r) | some (x, _) => some (x.add w, r)

/-- The logarithm of how often each border of `t` is crossed in the runs `u` (`o` is the number of the first border). -/
def crossings : T → Nat → Used → FloatArray → FloatArray
  | .leaf .., _, _, a => a
  | .node _ _ l r, o, u, a =>
    let (x, ul, ur) := u.fold (init := (W.mk f0 f0, ({} : Used), ({} : Used))) fun (x, ul, ur) _ (w, c) =>
      match c with
      | .leaf => (x, ul, ur)
      | .node _ k ls rs => (x.add (w.mul k), ul.add w ls, ur.add w rs)
    crossings r (o + l.size) ur (crossings l o ul (a.set! (o + l.size - 1) x.log))

def fmax (a : FloatArray) : Float := a.foldl (fun m x => if m < x then x else m) never

/-- New weights of the borders (logarithms): the crossings of this round, and a fifth of the old weights. -/
def renew (G : FloatArray) (t : T) (r : Rec) : FloatArray := Id.run do
  let c := crossings t 0 (Used.add {} ⟨one, f0⟩ [r]) ⟨Array.replicate G.size never⟩
  let m := fmax c
  if m ≤ never then return G
  let mG := fmax G
  let mut a := G
  for i in [0 : G.size] do
    a := a.set! i (if mG ≤ never then c.get! i - m else logAdd (c.get! i - m) (G.get! i - mG + logFifth))
  return a

omit [DecidableEq Q] [Hashable Q] in
/-- A blank block of `B` cells is added where the head has left the visited tape. -/
def grow {q0 : Q} (B : Nat) (top : Top δ q0) (lens : Array Nat) (G : FloatArray) : Top δ q0 × Array Nat × FloatArray :=
  match top with
  | ⟨l, [], false, q, n, i, h⟩ =>
    (⟨l, zs B, false, q, n, i, by rw [h, app_zs]; rfl⟩, lens.push B, G.push never)
  | ⟨[], r, true, q, n, _, h⟩ =>
    (⟨zs B, r, true, q, n, 1, by rw [h, rev_zs, app_zs]; rfl⟩, #[B] ++ lens, ⟨#[never] ++ G.data⟩)
  | top => (top, lens, G)

/-- One round: a tree is built on the tape, and the head is followed for `cap` moves or until it leaves the tape. -/
def round {q0 : Q} (cap : Nat) (top : Top δ q0) (lens : Array Nat) (G : FloatArray) (s : St δ) :
    St δ × FloatArray × Option (Top δ q0) :=
  let bl := blocks (top.l ++ top.r) lens
  let ws : FloatArray := ⟨G.data.map fun x => (x + x).floor⟩
  let (⟨m, ns, _, id, z, lm⟩, t) := build δ bl ws 0 bl.size s
  let s : St δ := ⟨m, ns, 0, id, z, lm⟩
  if h : t.split top.i = (top.l, top.r) then
    match runFrom δ (run δ cap 100000) cap t s top.i top.d top.q with
    | (s, .fail) => (s, G, none)
    | (s, .pause a b d q n c ok) =>
      (s, renew G t c, some ⟨a.cells, b.cells, d, q, top.n + n, a.size, steps_seq δ top.ok (by
        have := ok blank blank; rw [h] at this; exact this)⟩)
    | (s, .exit ⟨t', true, q, n, c, ok⟩) =>
      (s, renew G t c, some ⟨[], t'.cells, true, q, top.n + n, 0, steps_seq δ top.ok (by
        have := ok blank blank; rw [h] at this; exact this)⟩)
    | (s, .exit ⟨t', false, q, n, c, ok⟩) =>
      (s, renew G t c, some ⟨t'.cells, [], false, q, top.n + n, t'.size, steps_seq δ top.ok (by
        have := ok blank blank; rw [h] at this; exact this)⟩)
  else (s, G, none)

/-- Rounds until `N` steps are reached. -/
def go {q0 : Q} (B N cap : Nat) : Nat → St δ → Array Nat → FloatArray → Top δ q0 → Top δ q0
  | 0, _, _, _, top => top
  | f + 1, s, lens, G, top =>
    if N ≤ top.n then top else
    let (top, lens, G) := grow δ B top lens G
    match round δ (cap * (100 + lens.size) / 100) top lens G s with
    | (_, _, none) => top
    | (s, G, some top) => go B N cap f s lens G top

/-- Blank tape: one blank block, the head just right of it. -/
def start (q0 : Q) (B : Nat) : Top δ q0 := ⟨zs B, [], false, q0, 0, 1, by
  show some _ = some _
  simp [edge, blankCfg, rev_zs, app_zs]⟩

/-- The number of steps from blank tape in state `q0` that the simulator accounts for, run towards `N`, with leaves of
`B` cells, about `cap` moves in a round, and about `lim` words of 8 bytes for the memo. -/
def reach (q0 : Q) (B N cap lim : Nat) : Nat := (go δ B N cap FUEL { lim := lim } #[B] .empty (start δ q0 B)).n

/-- **Bounded run.** -/
theorem run_ok (q0 : Q) (B N cap lim : Nat) (h : N ≤ reach δ q0 B N cap lim) : ∃ c, steps δ N (blankCfg q0) = some c := by
  have hh := (go δ B N cap FUEL { lim := lim } #[B] .empty (start δ q0 B)).ok
  rw [show (go δ B N cap FUEL { lim := lim } #[B] .empty (start δ q0 B)).n = N + (reach δ q0 B N cap lim - N) from by
    unfold reach at *; omega] at hh
  exact steps_le δ hh

end Memo
end TM
