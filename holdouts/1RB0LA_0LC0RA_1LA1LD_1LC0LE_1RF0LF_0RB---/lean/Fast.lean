import Cascade
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---: running the cascade fast, with proofs

`run fuel k` computes what a block of cells does with `2 ^ j` copies of a token, by splitting the block in halves and the
word in runs, and remembers every answer.  Every remembered answer carries its proof (`Sound`), so nothing about the
search has to be trusted: not the guesses `E0`/`E1`, not the order of the pieces, not the hashes.
`check` is the entry point; `check_sound` is what it proves.
-/

namespace H69753.Cascade

open TM

/-! ## Trees with fast equality -/

def T.hash : T → UInt64
  | .leaf c => if c then 0x9e3779b97f4a7c15 else 0x1234567
  | .node h _ _ => h

def T.decEq : (a b : T) → Decidable (a = b)
  | .leaf c, .leaf d => if h : c = d then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .leaf _, .node .. => isFalse (by intro e; cases e)
  | .node .., .leaf _ => isFalse (by intro e; cases e)
  | .node h r l, .node h' r' l' =>
    if e : h = h' then
      match withPtrEqDecEq r r' (fun _ => T.decEq r r') with
      | isFalse n => isFalse (by intro e; cases e; exact n rfl)
      | isTrue e₁ =>
        match withPtrEqDecEq l l' (fun _ => T.decEq l l') with
        | isFalse n => isFalse (by intro e; cases e; exact n rfl)
        | isTrue e₂ => isTrue (by rw [e, e₁, e₂])
    else isFalse (by intro e'; cases e'; exact e rfl)

instance : DecidableEq T := fun a b => withPtrEqDecEq a b (fun _ => T.decEq a b)
instance : Hashable T := ⟨T.hash⟩

/-! ## Words as runs -/

/-- A letter, or `X` for the word C A C E0, or `Y` for E0 C A C. -/
inductive Tok where
  | A | C | D | F | E0 | E1 | X | Y
  deriving DecidableEq, Repr

def Tok.num : Tok → UInt64
  | .A => 0 | .C => 1 | .D => 2 | .F => 3 | .E0 => 4 | .E1 => 5 | .X => 6 | .Y => 7

def Tok.lts : Tok → List Lt
  | .A => [.A] | .C => [.C] | .D => [.D] | .F => [.F] | .E0 => [.E0] | .E1 => [.E1] | .X => [.C, .A, .C, .E0]
  | .Y => [.E0, .C, .A, .C]

/-- `n` copies of a word. -/
def times : Nat → List Lt → List Lt
  | 0, _ => []
  | n + 1, w => w ++ times n w

theorem times_add (m n : Nat) (w : List Lt) : times (m + n) w = times m w ++ times n w := by
  induction m with
  | zero => simp [times]
  | succ m ih => rw [Nat.succ_add, times, times, ih, List.append_assoc]

theorem times_one (w : List Lt) : times 1 w = w := by simp [times]

/-- A word as a list of runs. -/
abbrev Wd := List (Tok × Nat)

def den : Wd → List Lt
  | [] => []
  | (t, n) :: w => times n t.lts ++ den w

/-- The same list read backwards (last run first), as words are built. -/
def denR : Wd → List Lt
  | [] => []
  | (t, n) :: w => denR w ++ times n t.lts

theorem den_append (u v : Wd) : den (u ++ v) = den u ++ den v := by
  induction u with
  | nil => rfl
  | cons p u ih => obtain ⟨t, n⟩ := p; simp [den, ih]

theorem den_reverse (w : Wd) : den w.reverse = denR w := by
  induction w with
  | nil => rfl
  | cons p w ih => obtain ⟨t, n⟩ := p; simp [den_append, denR, ih, den]

def push₁ (o : Wd) (t : Tok) (n : Nat) : Wd :=
  match o with
  | (t', m) :: r => if t' = t then (t, m + n) :: r else (t, n) :: o
  | [] => [(t, n)]

theorem push₁_den (o : Wd) (t : Tok) (n : Nat) : denR (push₁ o t n) = denR o ++ times n t.lts := by
  unfold push₁
  split
  · split
    · next h => subst h; simp [denR, times_add]
    · rfl
  · rfl

/-- Add a run at the end; C A C E0 is packed into X, E0 C A C into Y. -/
def push (o : Wd) (t : Tok) (n : Nat) : Wd :=
  match t, n, o with
  | .E0, 1, (.C, 1) :: (.A, 1) :: (.C, m + 1) :: r => push₁ (if m = 0 then r else (.C, m) :: r) .X 1
  | .C, 1, (.A, 1) :: (.C, 1) :: (.E0, m + 1) :: r => push₁ (if m = 0 then r else (.E0, m) :: r) .Y 1
  | _, _, _ => push₁ o t n

theorem push_den (o : Wd) (t : Tok) (n : Nat) : denR (push o t n) = denR o ++ times n t.lts := by
  unfold push
  split
  · next m r =>
    rw [push₁_den]
    split
    · next h => subst h; simp [denR, times, Tok.lts]
    · have e : times (m + 1) [Lt.C] = times m [Lt.C] ++ [Lt.C] := by rw [times_add, times_one]
      simp only [denR, Tok.lts, e, times_one, List.append_assoc, List.cons_append, List.nil_append]
  · next m r =>
    rw [push₁_den]
    split
    · next h => subst h; simp [denR, times, Tok.lts]
    · have e : times (m + 1) [Lt.E0] = times m [Lt.E0] ++ [Lt.E0] := by rw [times_add, times_one]
      simp only [denR, Tok.lts, e, times_one, List.append_assoc, List.cons_append, List.nil_append]
  · exact push₁_den _ _ _

def pushAll (o : Wd) : Wd → Wd
  | [] => o
  | (t, n) :: w => pushAll (push o t n) w

theorem pushAll_den (o w : Wd) : denR (pushAll o w) = denR o ++ den w := by
  induction w generalizing o with
  | nil => simp [pushAll, den]
  | cons p w ih => obtain ⟨t, n⟩ := p; rw [pushAll, ih, push_den, List.append_assoc]; rfl

/-- How many letters E a word holds. -/
def numE : Wd → Nat
  | [] => 0
  | (t, n) :: w => (match t with | .E0 | .E1 | .X | .Y => n | _ => 0) + numE w

/-! ## Questions and answers -/

/-- What does the block `t` do with `2 ^ j` copies of `k`?  `g`: which of the letters E it passes on are E1. -/
structure Key where
  t : T
  k : Tok
  j : Nat
  g : List Nat
  deriving DecidableEq

@[inline] def mix (a b : UInt64) : UInt64 :=
  let x : UInt64 := (a ^^^ (b + 0x9e3779b97f4a7c15 + (a <<< (6 : UInt64)) + (a >>> (2 : UInt64)))) * 0x7fb5d329728ea185
  x ^^^ (x >>> (29 : UInt64))

instance : Hashable Key :=
  ⟨fun k => k.g.foldl (fun h (x : Nat) => mix h x.toUInt64) (mix k.t.hash (k.k.num + 8 * k.j.toUInt64))⟩

inductive Val where
  | ok (t : T) (w : Wd)
  | bad
  | hlt (w : Wd)

/-- What the answers claim; `bad` claims nothing. -/
def Sound (k : Key) : Val → Prop
  | .ok t' w => Rel k.t (times (2 ^ k.j) k.k.lts) t' (den w)
  | .hlt w => HRel k.t (times (2 ^ k.j) k.k.lts) (den w)
  | .bad => True

structure S where
  tbl : Std.HashMap Key Val
  nodes : Std.HashSet T
  sound : ∀ k v, tbl[k]? = some v → Sound k v

def S.empty : S := ⟨{}, {}, by intro k v h; simp at h⟩

abbrev Ans (k : Key) := { v : Val // Sound k v }
abbrev Ask := (k : Key) → StateM S (Ans k)

/-- Look an answer up, or compute and store it. -/
def memo (f : Ask) : Ask := fun k s =>
  match h : s.tbl[k]? with
  | some v => (⟨v, s.sound k v h⟩, s)
  | none =>
    let (v, s') := f k s
    (v, { tbl := s'.tbl.insert k v.1, nodes := s'.nodes, sound := by
            intro k' v' h'
            rw [Std.HashMap.getElem?_insert] at h'
            split at h'
            · next e => simp only [beq_iff_eq] at e; subst e; cases h'; exact v.2
            · exact s'.sound k' v' h' })

/-- A node, shared with an equal one made before. -/
def mkNode (r l : T) : StateM S { t : T // ∃ h, t = .node h r l } := fun s =>
  let n := T.node (mix r.hash l.hash) r l
  match s.nodes.get? n with
  | some n' => if e : n' = n then (⟨n', _, e⟩, s) else (⟨n, _, rfl⟩, s)
  | none => (⟨n, _, rfl⟩, { s with nodes := s.nodes.insert n })

/-! ## Feeding a word to a block -/

inductive Status where
  | ok | bad | hlt
  deriving DecidableEq

/-- After feeding (part of) the word `w` to `b`: the block `b'`, everything sent out `o` (last run first), the number `e`
of letters E of the input used so far, and the guesses still to come. -/
structure Fed (b : T) (w : List Lt) (o₀ : Wd) where
  st : Status
  b' : T
  o : Wd
  e : Nat
  g : List Nat
  h : st = .ok → ∃ v, Rel b w b' v ∧ denR o = denR o₀ ++ v
  hh : st = .hlt → ∃ v, HRel b w v ∧ denR o = denR o₀ ++ v

def Fed.done (b : T) (o : Wd) (e : Nat) (g : List Nat) : Fed b [] o :=
  ⟨.ok, b, o, e, g, fun _ => ⟨[], .nil b, by simp⟩, nofun⟩

/-- A contradiction (or the search gave up). -/
def Fed.fail (b : T) (w : List Lt) (o₀ o : Wd) (e : Nat) : Fed b w o₀ :=
  ⟨.bad, b, o, e, [], nofun, nofun⟩

/-- The machine halts in the first piece `w₁`. -/
def Fed.halt {b : T} {w₁ w₂ w : List Lt} {o₀ : Wd} (o : Wd) (e : Nat) {v : List Lt} (h : HRel b w₁ v)
    (ho : denR o = denR o₀ ++ v) (hw : w = w₁ ++ w₂) : Fed b w o₀ :=
  ⟨.hlt, b, o, e, [], nofun, fun _ => ⟨v, hw ▸ h.more w₂, ho⟩⟩

/-- Put a first piece in front. -/
def Fed.cons {b b₁ : T} {w₁ w₂ w : List Lt} {o₀ o₁ : Wd} (h₁ : ∃ v₁, Rel b w₁ b₁ v₁ ∧ denR o₁ = denR o₀ ++ v₁)
    (hw : w = w₁ ++ w₂) (f : Fed b₁ w₂ o₁) : Fed b w o₀ :=
  ⟨f.st, f.b', f.o, f.e, f.g,
    fun hs => by
      obtain ⟨v₁, h₁, ho⟩ := h₁
      obtain ⟨v, hv, he⟩ := f.h hs
      exact ⟨v₁ ++ v, hw ▸ h₁.append hv, by rw [he, ho, List.append_assoc]⟩,
    fun hs => by
      obtain ⟨v₁, h₁, ho⟩ := h₁
      obtain ⟨v, hv, he⟩ := f.hh hs
      exact ⟨v₁ ++ v, hw ▸ h₁.appendH hv, by rw [he, ho, List.append_assoc]⟩⟩

/-- The first piece of the word has been dealt with: go on, or stop there. -/
@[inline] def Fed.andThen {b : T} {w₁ w₂ w : List Lt} {o₀ : Wd} (f₁ : Fed b w₁ o₀) (hw : w = w₁ ++ w₂)
    (next : (b₁ : T) → (o₁ : Wd) → Nat → List Nat → StateM S (Fed b₁ w₂ o₁)) : StateM S (Fed b w o₀) :=
  match f₁ with
  | ⟨.ok, b₁, o₁, e₁, g₁, h, _⟩ => do return (← next b₁ o₁ e₁ g₁).cons (h rfl) hw
  | ⟨.bad, _, o₁, e₁, _, _, _⟩ => return .fail b _ o₀ o₁ e₁
  | ⟨.hlt, _, o₁, e₁, _, _, hh⟩ => return ⟨.hlt, b, o₁, e₁, [], nofun, fun _ => by
      obtain ⟨v, hv, ho⟩ := hh rfl; exact ⟨v, hw ▸ hv.more w₂, ho⟩⟩

def shift (g : List Nat) (n : Nat) : List Nat := g.filterMap fun x => if n ≤ x then some (x - n) else none

@[inline] def Tok.cntE : Tok → Nat
  | .E0 | .E1 | .X | .Y => 1
  | _ => 0

def ltsDen : List Tok → List Lt
  | [] => []
  | t :: l => t.lts ++ ltsDen l

/-- Feed single tokens, one by one, with guesses. -/
def feedLts (ask : Ask) (b : T) (ys : List Tok) (g : List Nat) (o : Wd) (e : Nat) : StateM S (Fed b (ltsDen ys) o) :=
  match ys with
  | [] => pure (.done b o e g)
  | y :: ys => do
    let r ← ask ⟨b, y, 0, g⟩
    match r with
    | ⟨.ok b₁ w, h⟩ =>
      let g' := if g.isEmpty then g else shift g (numE w)
      let f ← feedLts ask b₁ ys g' (pushAll o w) (e + y.cntE)
      pure (f.cons ⟨_, by simpa [Sound, times_one] using h, pushAll_den o w⟩ rfl)
    | ⟨.bad, _⟩ => pure (.fail b _ o o e)
    | ⟨.hlt w, h⟩ => pure (.halt (pushAll o w) e (by simpa [Sound, times_one] using h) (pushAll_den o w) rfl)

/-- The letters of X and Y one by one. -/
def Tok.split : Tok → List Tok
  | .X => [.C, .A, .C, .E0]
  | .Y => [.E0, .C, .A, .C]
  | t => [t]

theorem Tok.split_den (t : Tok) : ltsDen t.split = t.lts := by cases t <;> rfl

def Tok.packed : Tok → Bool
  | .X | .Y => true
  | _ => false

/-- How to cut a run in pieces: `up s` tries pieces of growing size, `down j` looks for the place where something
happens. -/
inductive Mode where
  | up (s : Nat)
  | down (j : Nat)

def Mode.start (t : Tok) : Mode := if t = .D then .up 2 else .up 0

theorem times_piece {p rem : Nat} (h : p ≤ rem) (w : List Lt) : times rem w = times p w ++ times (rem - p) w := by
  rw [← times_add]; congr 1; omega

def feedRun (ask : Ask) : (fuel : Nat) → (b : T) → (t : Tok) → (rem : Nat) → Mode → (g : List Nat) → (o : Wd) →
    (e : Nat) → StateM S (Fed b (times rem t.lts) o)
  | 0, b, _, _, _, _, o, e => pure (.fail b _ o o e)
  | fuel + 1, b, t, rem, m, g, o, e =>
    if hr : rem = 0 then pure (hr ▸ .done b o e g)
    else do
      let (j, m₁) : Nat × Mode := match m with
        | .up s =>
          if 3 * 2 ^ s ≤ rem ∨ rem = 2 ^ s then (s, .up (s + 1))
          else let j := min s rem.log2; (j, .up j)
        | .down j => (min j rem.log2, .down j)
      let p := 2 ^ j
      if hp : p ≤ rem then
        let r ← ask ⟨b, t, j, []⟩
        match r with
        | ⟨.ok b₁ w, h⟩ =>
          let n := if g.isEmpty then 0 else numE w
          if g.isEmpty || n ≤ g.headD 0 then
            let g' := if g.isEmpty then g else shift g n
            let m₂ := match m₁ with
              | .up s => .up s
              | .down j => if g'.isEmpty && !g.isEmpty then .start t else .down j
            let f ← feedRun ask fuel b₁ t (rem - p) m₂ g' (pushAll o w) (e + p * t.cntE)
            pure (f.cons ⟨_, h, pushAll_den o w⟩ (times_piece hp _))
          else if j = 0 then single fuel b t rem hr g o e
          else feedRun ask fuel b t rem (.down (j - 1)) g o e
        | ⟨.bad, _⟩ =>
          if j = 0 then (if t.packed || !g.isEmpty then single fuel b t rem hr g o e else pure (.fail b _ o o e))
          else feedRun ask fuel b t rem (.down (j - 1)) g o e
        | ⟨.hlt w, h⟩ =>
          if j = 0 then (if t.packed || !g.isEmpty then single fuel b t rem hr g o e
            else pure (.halt (pushAll o w) e h (pushAll_den o w) (times_piece hp _)))
          else feedRun ask fuel b t rem (.down (j - 1)) g o e
      else pure (.fail b _ o o e)
where
  /-- One token of the run, letter by letter. -/
  single (fuel : Nat) (b : T) (t : Tok) (rem : Nat) (hr : rem ≠ 0) (g : List Nat) (o : Wd) (e : Nat) :
      StateM S (Fed b (times rem t.lts) o) := do
    let f₁ ← feedLts ask b t.split g o e
    f₁.andThen (w₂ := times (rem - 1) t.lts)
      (by rw [Tok.split_den]; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr; rfl)
      fun b₁ o₁ e₁ g₁ => feedRun ask fuel b₁ t (rem - 1) (if g₁.isEmpty then .start t else .down (rem - 1).log2) g₁ o₁ e₁

/-- Feed a word, run by run. -/
def feed (ask : Ask) (b : T) (u : Wd) (g : List Nat) (o : Wd) (e : Nat) : StateM S (Fed b (den u) o) :=
  match u with
  | [] => pure (.done b o e g)
  | (t, n) :: u => do
    let f₁ ← feedRun ask 100000 b t n (if g.isEmpty then .start t else .down n.log2) g o e
    f₁.andThen rfl fun b₁ o₁ e₁ g₁ => feed ask b₁ u g₁ o₁ e₁

/-! ## One question -/

/-- The first contradiction at position `e` (among the letters E sent out): that E finds a 1 after all. -/
def flip (g : List Nat) (e : Nat) : List Nat := (g.filter (· < e)) ++ [e]

theorem fed_ok {b b' : T} {u : List Lt} {o : Wd} (h : ∃ v, Rel b u b' v ∧ denR o = denR [] ++ v) :
    Rel b u b' (den o.reverse) := by
  obtain ⟨v, hv, ho⟩ := h
  simp only [denR, List.nil_append] at ho
  rw [den_reverse, ho]; exact hv

theorem fed_hlt {b : T} {u : List Lt} {o : Wd} (h : ∃ v, HRel b u v ∧ denR o = denR [] ++ v) :
    HRel b u (den o.reverse) := by
  obtain ⟨v, hv, ho⟩ := h
  simp only [denR, List.nil_append] at ho
  rw [den_reverse, ho]; exact hv

/-- One letter for a node: guess the letters E that the right half passes on, and correct the guesses. -/
def guess (ask : Ask) (h : UInt64) (a b : T) (t : Tok) (g : List Nat) : (fuel : Nat) → List Nat →
    StateM S (Ans ⟨.node h a b, t, 0, g⟩)
  | 0, _ => pure ⟨.bad, trivial⟩
  | fuel + 1, ig => do
    let x ← ask ⟨a, t, 0, ig⟩
    match x with
    | ⟨.bad, _⟩ => pure ⟨.bad, trivial⟩
    | ⟨.ok a' w, ha⟩ =>
      let f ← feed ask b w g [] 0
      match f with
      | ⟨.bad, _, _, e, _, _, _⟩ => if ig.contains e then pure ⟨.bad, trivial⟩ else guess ask h a b t g fuel (flip ig e)
      | ⟨.hlt, _, o, _, _, _, hb⟩ => pure ⟨.hlt o.reverse, Rel.nodeH h ha (fed_hlt (hb rfl))⟩
      | ⟨.ok, b', o, _, _, hb, _⟩ =>
        let ⟨n, hn⟩ ← mkNode a' b'
        pure ⟨.ok n o.reverse, by obtain ⟨h', rfl⟩ := hn; exact Rel.node h h' ha (fed_ok (hb rfl))⟩
    | ⟨.hlt w, ha⟩ =>
      let f ← feed ask b w g [] 0
      match f with
      | ⟨.bad, _, _, e, _, _, _⟩ => if ig.contains e then pure ⟨.bad, trivial⟩ else guess ask h a b t g fuel (flip ig e)
      | ⟨.hlt, _, o, _, _, _, hb⟩ => pure ⟨.hlt o.reverse, HRel.nodeH h ha (fed_hlt (hb rfl))⟩
      | ⟨.ok, _, o, _, _, hb, _⟩ => pure ⟨.hlt o.reverse, HRel.node h ha (fed_ok (hb rfl))⟩

/-- `X` or `Y` as four letters. -/
def asLetters (ask : Ask) (b : T) (t : Tok) (g : List Nat) : StateM S (Ans ⟨b, t, 0, g⟩) := do
  let f ← feedLts ask b t.split g [] 0
  have e : ltsDen t.split = times (2 ^ 0) t.lts := by rw [Tok.split_den, Nat.pow_zero, times_one]
  match f with
  | ⟨.ok, b', o, _, _, h, _⟩ => pure ⟨.ok b' o.reverse, by show Rel _ _ _ _; rw [← e]; exact fed_ok (h rfl)⟩
  | ⟨.bad, _, _, _, _, _, _⟩ => pure ⟨.bad, trivial⟩
  | ⟨.hlt, _, o, _, _, _, h⟩ => pure ⟨.hlt o.reverse, by show HRel _ _ _; rw [← e]; exact fed_hlt (h rfl)⟩

theorem join (w₁ w₂ : Wd) : den (pushAll w₁.reverse w₂).reverse = den w₁ ++ den w₂ := by
  rw [den_reverse, pushAll_den, ← den_reverse, List.reverse_reverse]

theorem times_two (j : Nat) (w : List Lt) : times (2 ^ (j + 1)) w = times (2 ^ j) w ++ times (2 ^ j) w := by
  rw [← times_add]; congr 1; omega

/-- `2 ^ (j + 1)` copies as two times `2 ^ j`. -/
def halves (ask : Ask) (b : T) (t : Tok) (j : Nat) (g : List Nat) : StateM S (Ans ⟨b, t, j + 1, g⟩) := do
  let x ← ask ⟨b, t, j, []⟩
  match x with
  | ⟨.ok b₁ w₁, h₁⟩ =>
    let y ← ask ⟨b₁, t, j, []⟩
    match y with
    | ⟨.ok b₂ w₂, h₂⟩ => pure ⟨.ok b₂ (pushAll w₁.reverse w₂).reverse, by
        show Rel _ _ _ _
        rw [join, times_two]; exact Rel.append h₁ h₂⟩
    | ⟨.bad, _⟩ => pure ⟨.bad, trivial⟩
    | ⟨.hlt w₂, h₂⟩ => pure ⟨.hlt (pushAll w₁.reverse w₂).reverse, by
        show HRel _ _ _
        rw [join, times_two]; exact Rel.appendH h₁ h₂⟩
  | ⟨.bad, _⟩ => pure ⟨.bad, trivial⟩
  | ⟨.hlt w₁, h₁⟩ => pure ⟨.hlt w₁, by show HRel _ _ _; rw [times_two]; exact HRel.more _ h₁⟩

/-- One letter for one cell. -/
def cell (c : Bool) (t : Tok) (g : List Nat) : Ans ⟨.leaf c, t, 0, g⟩ :=
  match c, t with
  | false, .A => ⟨.ok (.leaf true) [], r0A⟩
  | false, .C => ⟨.ok (.leaf false) [(.A, 1)], r0C⟩
  | false, .D => ⟨.ok (.leaf true) [(.C, 1), (.A, 1), (.C, 1)], r0D⟩
  | false, .F => ⟨.ok (.leaf false) [], r0F⟩
  | false, .E0 => ⟨.ok (.leaf true) [], r0E⟩
  | true, .A => ⟨.ok (.leaf true) [(.A, 1), (.C, 1)], r1A⟩
  | true, .C => ⟨.ok (.leaf false) [(.D, 1)], r1C⟩
  | true, .D =>
    if g.head? = some 0 then ⟨.ok (.leaf true) [(.E1, 1), (.C, 1)], r1D1⟩
    else ⟨.ok (.leaf false) [(.E0, 1)], r1D0⟩
  | true, .E1 => ⟨.ok (.leaf true) [(.F, 1), (.C, 1)], r1E⟩
  | true, .F => ⟨.hlt [], r1F⟩
  | _, _ => ⟨.bad, trivial⟩

/-- Answer a question by asking smaller ones. -/
def answer (ask : Ask) : Ask
  | ⟨.leaf c, t, 0, g⟩ => if t.packed then asLetters ask (.leaf c) t g else pure (cell c t g)
  | ⟨.leaf c, t, j + 1, g⟩ => halves ask (.leaf c) t j g
  | ⟨.node h a b, t, 0, g⟩ =>
    if t.packed then do
      let x ← ask ⟨a, t, 0, []⟩
      match x with
      | ⟨.ok a' w, ha⟩ =>
        let f ← feed ask b w [] [] 0
        match f with
        | ⟨.ok, b', o, _, _, hb, _⟩ =>
          let ⟨n, hn⟩ ← mkNode a' b'
          pure ⟨.ok n o.reverse, by obtain ⟨h', rfl⟩ := hn; exact Rel.node h h' ha (fed_ok (hb rfl))⟩
        | _ => asLetters ask (.node h a b) t g
      | _ => asLetters ask (.node h a b) t g
    else guess ask h a b t g 100000 []
  | ⟨.node h a b, t, j + 1, g⟩ => do
    let x ← ask ⟨a, t, j + 1, []⟩
    match x with
    | ⟨.ok a' w, ha⟩ =>
      let f ← feed ask b w [] [] 0
      match f with
      | ⟨.ok, b', o, _, _, hb, _⟩ =>
        let ⟨n, hn⟩ ← mkNode a' b'
        pure ⟨.ok n o.reverse, by obtain ⟨h', rfl⟩ := hn; exact Rel.node h h' ha (fed_ok (hb rfl))⟩
      | _ => halves ask (.node h a b) t j g
    | _ => halves ask (.node h a b) t j g

/-- The whole computation; `fuel` bounds the depth of the questions. -/
def run : Nat → Ask
  | 0 => fun _ => pure ⟨.bad, trivial⟩
  | n + 1 => memo (answer (run n))

/-! ## Blank blocks -/

/-- A blank block of `2 ^ n` cells. -/
def zeros : Nat → T
  | 0 => .leaf false
  | n + 1 => let z := zeros n; .node (mix z.hash z.hash) z z

theorem zeros_on (n : Nat) : (zeros n).on blank = blank := by
  induction n with
  | zero => exact cons_false_blank
  | succ n ih => simp only [zeros, T.on, ih]

/-- A blank left side can take the word `w` (it answers every letter). -/
def Takes (w : Wd) : Prop := ∃ L, ProcW blank (den w) L

/-- The machine halts while a blank left side is given the word `w`. -/
def Stops (w : Wd) : Prop := HaltW blank (den w)

theorem takes_nil : Takes [] := ⟨blank, rfl⟩

/-- A blank block of `2 ^ n` cells turns the word `w` into the word `u`, with the guesses `g`; `st`: whether the machine
halts on the way. -/
def check (st : Status) (n : Nat) (w : Wd) (g : List Nat) (u : Wd) : Bool :=
  let f := (feed (run 1000000) (zeros n) w g [] 0 S.empty).1
  f.st = st && f.o.reverse = u

/-- If the blank left side can take the word `u`, then it can take `w` as well. -/
theorem Takes.step {n : Nat} {w : Wd} {g : List Nat} {u : Wd} (h : check .ok n w g u = true) (hu : Takes u) :
    Takes w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨L, hL⟩ := hu
  have := fed_ok (Fed.h _ h.1)
  rw [h.2] at this
  exact ⟨_, zeros_on n ▸ this.proc _ _ hL⟩

/-- The same for halting. -/
theorem Stops.step {n : Nat} {w : Wd} {g : List Nat} {u : Wd} (h : check .ok n w g u = true) (hu : Stops u) :
    Stops w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have := fed_ok (Fed.h _ h.1)
  rw [h.2] at this
  have e := this.halt _ hu
  rw [zeros_on] at e
  exact e

/-- The block in which the machine halts. -/
theorem Stops.here {n : Nat} {w : Wd} {g : List Nat} {u : Wd} (h : check .hlt n w g u = true) (hu : Takes u) :
    Stops w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨L, hL⟩ := hu
  have := fed_hlt (Fed.hh _ h.1)
  rw [h.2] at this
  have e := this.proc _ _ hL
  rw [zeros_on] at e
  exact e

end H69753.Cascade
