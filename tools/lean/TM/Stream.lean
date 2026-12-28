import TM.Insert
import Std.Data.HashMap

/-!
# Runs in which two halves of the tape answer each other

A cut of the tape at any place splits a run into crossings.  The head enters one half in state `q` and comes back in state `t`; a list of
such pairs `(q, t)` is a *stream*.  A block of cells turns the stream that it receives from the side of the head into a stream for the cells
behind it.  Long streams repeat, so they are kept as shared terms with concatenation and powers (`Node`), and a block handles
`s^n` at the price of a few copies of `s`.  Which answers come back is guessed from earlier crossings.  A wrong guess costs time only: the
head is then put where the guess first fails, and the run goes on from there.  Nothing about the machine has to be given.

First part: the meaning of streams (`Resp`, `BT`, `EP`).  Second part: the program (`run`), whose results carry their proofs.
-/

namespace TM.Stream

/-- A transition table; states are numbers. -/
abbrev Table := Nat → Bool → Option (Bool × Dir × Nat)

/-- A configuration seen from the side `d` where the head is (`true` = right): `near 0` is the cell under the head. -/
structure SC where
  d : Bool
  near : Tape
  far : Tape
  q : Nat

def isR : Dir → Bool
  | .R => true
  | .L => false

section
variable (δ : Table)

def sstep (c : SC) : Option SC :=
  match δ c.q (c.near 0) with
  | none => none
  | some (w, m, q) =>
    if isR m = c.d then some ⟨c.d, tail c.near, cons w c.far, q⟩ else some ⟨!c.d, c.far, cons w (tail c.near), q⟩

/-- `n` steps lead from `a` to `b`. -/
inductive Run : Nat → SC → SC → Prop
  | refl (a) : Run 0 a a
  | step {n a b c} : sstep δ a = some b → Run n b c → Run (n + 1) a c

variable {δ}

theorem Run.trans {n m a b c} (h : Run δ n a b) (h' : Run δ m b c) : Run δ (n + m) a c := by
  induction h with
  | refl => simpa using h'
  | step s _ ih => rw [Nat.add_right_comm]; exact .step s (ih h')

theorem Run.cast {n m a b} (h : Run δ n a b) (e : n = m) : Run δ m a b := e ▸ h

def SC.toCfg (c : SC) : Cfg Nat :=
  if c.d then ⟨c.far, c.near, c.q⟩ else ⟨tail c.near, cons (c.near 0) c.far, c.q⟩

theorem step_toCfg {a b : SC} (h : sstep δ a = some b) : TM.step δ a.toCfg = some b.toCfg := by
  obtain ⟨d, near, far, q⟩ := a
  cases d <;> simp only [sstep, SC.toCfg, TM.step, cons_zero, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
    (cases hd : δ q (near 0) with
     | none => simp [hd] at h
     | some x =>
       obtain ⟨w, m, q'⟩ := x
       cases m <;> simp [hd, isR] at h ⊢ <;> subst h <;> simp <;> rfl)

theorem Run.steps {n a b} (h : Run δ n a b) : TM.steps δ n a.toCfg = some b.toCfg := by
  induction h with
  | refl => rfl
  | step s _ ih => rw [steps_succ_of_step δ _ (step_toCfg s)]; exact ih

/-! ## Streams -/

abbrev Str := List (Nat × Nat)

/-- The half tape `W` on side `d`, entered in state `q`, becomes `W'` and the head comes back in state `t` after `n` steps. -/
def Trip (δ : Table) (d : Bool) (W : Tape) (q : Nat) (W' : Tape) (t n : Nat) : Prop :=
  ∀ O, Run δ n ⟨d, W, O, q⟩ ⟨!d, O, W', t⟩

/-- The half tape `W` answers the stream and becomes `W'`; `n` steps are made inside. -/
inductive Resp (δ : Table) (d : Bool) : Tape → Str → Tape → Nat → Prop
  | nil (W) : Resp δ d W [] W 0
  | cons {W q W₁ t n l W₂ m} : Trip δ d W q W₁ t n → Resp δ d W₁ l W₂ m → Resp δ d W ((q, t) :: l) W₂ (n + m)

theorem Resp.append {d W s W₁ n s' W₂ m} (h : Resp δ d W s W₁ n) (h' : Resp δ d W₁ s' W₂ m) :
    Resp δ d W (s ++ s') W₂ (n + m) := by
  induction h with
  | nil => simpa using h'
  | cons t _ ih => rw [Nat.add_assoc]; exact .cons t (ih h')

theorem Resp.split {d W s s' W₂ n} (h : Resp δ d W (s ++ s') W₂ n) :
    ∃ W₁ a b, Resp δ d W s W₁ a ∧ Resp δ d W₁ s' W₂ b ∧ n = a + b := by
  induction s generalizing W n with
  | nil => exact ⟨W, 0, n, .nil W, h, by omega⟩
  | cons x s ih =>
    cases h with
    | cons t r =>
      obtain ⟨W₁, a, b, h₁, h₂, e⟩ := ih r
      exact ⟨W₁, _, b, .cons t h₁, h₂, by omega⟩

/-- `s` repeated `n` times. -/
def pw (n : Nat) (s : List α) : List α := (List.replicate n s).flatten

theorem pw_zero (s : List α) : pw 0 s = [] := rfl
theorem pw_one (s : List α) : pw 1 s = s := by simp [pw]
theorem pw_add (n m : Nat) (s : List α) : pw (n + m) s = pw n s ++ pw m s := by
  induction n with
  | zero => simp [pw]
  | succ n ih => rw [Nat.add_right_comm]; simp only [pw, List.replicate_succ, List.flatten_cons, List.append_assoc] at ih ⊢; rw [ih]
theorem pw_succ (n : Nat) (s : List α) : pw (n + 1) s = pw n s ++ s := by rw [pw_add, pw_one]
theorem pw_mul (n m : Nat) (s : List α) : pw (n * m) s = pw n (pw m s) := by
  induction n with
  | zero => simp [pw]
  | succ n ih => rw [Nat.succ_mul, pw_add, ih, pw_succ]
theorem pw_nil (n : Nat) : pw n ([] : List α) = [] := by simp [pw]
theorem pw_map (n : Nat) (s : List α) (f : α → β) : (pw n s).map f = pw n (s.map f) := by
  simp [pw, List.map_flatten]

/-- The block `b` at the near end of side `d` turns the stream `s` into the stream `o` for the cells behind it, and becomes `b'`;
`n` steps are made in the block. -/
def BT (δ : Table) (d : Bool) (b : List Bool) (s : Str) (b' : List Bool) (o : Str) (n : Nat) : Prop :=
  ∀ R R' m, Resp δ d R o R' m → Resp δ d (app b R) s (app b' R') (n + m)

theorem BT.nil (d b) : BT δ d b [] b [] 0 := by
  intro R R' m h; cases h; exact .nil _

theorem BT.append {d b s b₁ o n s' b₂ o' n'} (h : BT δ d b s b₁ o n) (h' : BT δ d b₁ s' b₂ o' n') :
    BT δ d b (s ++ s') b₂ (o ++ o') (n + n') := by
  intro R R' m r
  obtain ⟨W, x, y, r₁, r₂, e⟩ := r.split
  have := (h _ _ _ r₁).append (h' _ _ _ r₂)
  rwa [show n + x + (n' + y) = n + n' + m by omega] at this

theorem BT.pow {d b s o n} (h : BT δ d b s b o n) (k : Nat) : BT δ d b (pw k s) b (pw k o) (k * n) := by
  induction k with
  | zero => simpa [pw_zero] using BT.nil d b
  | succ k ih => rw [pw_succ, pw_succ, Nat.succ_mul]; exact ih.append h

/-- The head leaves the block, whose content is `c`, for the cells behind it in state `q`; after the exchanges `o` it leaves it
again, the content is now `c'` and the state `q'`. -/
def EP (δ : Table) (d : Bool) (c : List Bool) (q : Nat) (o : Str) (c' : List Bool) (q' n : Nat) : Prop :=
  ∀ O R R' m, Resp δ d R o R' m → Run δ (n + m) ⟨d, R, app c.reverse O, q⟩ ⟨d, R', app c'.reverse O, q'⟩

theorem EP.nil (d c q) : EP δ d c q [] c q 0 := by
  intro O R R' m h; cases h; exact .refl _

theorem EP.append {d c q o c₁ q₁ n o' c₂ q₂ n'} (h : EP δ d c q o c₁ q₁ n) (h' : EP δ d c₁ q₁ o' c₂ q₂ n') :
    EP δ d c q (o ++ o') c₂ q₂ (n + n') := by
  intro O R R' m r
  obtain ⟨W, x, y, r₁, r₂, e⟩ := r.split
  exact ((h O _ _ _ r₁).trans (h' O _ _ _ r₂)).cast (by omega)

theorem EP.pow {d c q o n} (h : EP δ d c q o c q n) (k : Nat) : EP δ d c q (pw k o) c q (k * n) := by
  induction k with
  | zero => simpa [pw_zero] using EP.nil d c q
  | succ k ih => rw [pw_succ, Nat.succ_mul]; exact ih.append h

/-! ## Runs inside a block -/

variable (δ) in
/-- The run inside a window: `near` are the cells from the head on, on side `s`, `far` those behind it.  The result says on which side the
head leaves, what it leaves behind it, the state and the number of steps. -/
def win : Nat → Bool → List Bool → List Bool → Nat → Option (Bool × List Bool × Nat × Nat)
  | _, s, [], far, q => some (s, far, q, 0)
  | 0, _, _ :: _, _, _ => none
  | f + 1, s, a :: near, far, q =>
    match δ q a with
    | none => none
    | some (w, m, q') =>
      match (if isR m = s then win f s near (w :: far) q' else win f (!s) far (w :: near) q') with
      | none => none
      | some (s', far', q'', n) => some (s', far', q'', n + 1)

theorem win_ok {f s near far q s' far' q' n} (h : win δ f s near far q = some (s', far', q', n)) (A B : Tape) :
    Run δ n ⟨s, app near A, app far B, q⟩ ⟨s', if s' = s then A else B, app far' (if s' = s then B else A), q'⟩ := by
  induction f generalizing s near far q s' far' q' n A B with
  | zero =>
    cases near with
    | nil => simp only [win, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simpa using Run.refl _
    | cons => simp [win] at h
  | succ f ih =>
    cases near with
    | nil => simp only [win, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simpa using Run.refl _
    | cons a near =>
      simp only [win] at h
      cases hd : δ q a with
      | none => simp [hd] at h
      | some x =>
        obtain ⟨w, m, q₁⟩ := x
        simp only [hd] at h
        by_cases hm : isR m = s
        · simp only [hm, ite_true] at h
          cases hw : win δ f s near (w :: far) q₁ with
          | none => simp [hw] at h
          | some y =>
            obtain ⟨y1, y2, y3, y4⟩ := y
            simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            refine .step ?_ (ih hw A B)
            simp [sstep, hd, hm]
        · simp only [hm, ite_false] at h
          cases hw : win δ f (!s) far (w :: near) q₁ with
          | none => simp [hw] at h
          | some y =>
            obtain ⟨y1, y2, y3, y4⟩ := y
            simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            have := ih hw B A
            refine .step (b := ⟨!s, app far B, app (w :: near) A, q₁⟩) ?_ ?_
            · simp [sstep, hd, hm]
            · cases y1 <;> cases s <;> simpa using this

/-- Entering the block from the head's side and leaving it at the far end. -/
theorem in_deep {f d} {b : List Bool} {q far q' n} (h : win δ f d b [] q = some (d, far, q', n)) (O R : Tape) :
    Run δ n ⟨d, app b R, O, q⟩ ⟨d, R, app far.reverse.reverse O, q'⟩ := by
  simpa using win_ok h R O

theorem in_hub {f d} {b : List Bool} {q far q' n} (h : win δ f d b [] q = some (!d, far, q', n)) (O R : Tape) :
    Run δ n ⟨d, app b R, O, q⟩ ⟨!d, O, app far R, q'⟩ := by
  simpa using win_ok h R O

theorem back_deep {f d} {c : List Bool} {r far q' n} (h : win δ f (!d) c.reverse [] r = some (d, far, q', n)) (O R : Tape) :
    Run δ n ⟨!d, app c.reverse O, R, r⟩ ⟨d, R, app far.reverse.reverse O, q'⟩ := by
  have := win_ok h O R
  cases d <;> simpa using this

theorem back_hub {f d} {c : List Bool} {r far q' n} (h : win δ f (!d) c.reverse [] r = some (!d, far, q', n)) (O R : Tape) :
    Run δ n ⟨!d, app c.reverse O, R, r⟩ ⟨!d, O, app far R, q'⟩ := by
  simpa using win_ok h O R

theorem trip_single {d R q r R' m} (h : Resp δ d R [(q, r)] R' m) : Trip δ d R q R' r m := by
  cases h with
  | cons t h => cases h; simpa using t

theorem EP.one {f d} {c : List Bool} {q r far q' n} (h : win δ f (!d) c.reverse [] r = some (d, far, q', n)) :
    EP δ d c q [(q, r)] far.reverse q' n := by
  intro O R R' m hr
  exact ((trip_single hr (app c.reverse O)).trans (back_deep h O R')).cast (by omega)

/-- The start of a trip: the head has entered `b` in state `q`, the exchanges `o` are over, and it leaves for the cells behind. -/
def PL (δ : Table) (d : Bool) (b : List Bool) (q : Nat) (o : Str) (c : List Bool) (q' n : Nat) : Prop :=
  ∀ O R R' m, Resp δ d R o R' m → Run δ (n + m) ⟨d, app b R, O, q⟩ ⟨d, R', app c.reverse O, q'⟩

theorem PL.mk {f d b q} {far : List Bool} {q₁ n o c q₂ n'} (h : win δ f d b [] q = some (d, far, q₁, n)) (e : EP δ d far.reverse
    q₁ o c q₂ n') :
    PL δ d b q o c q₂ (n + n') := by
  intro O R R' m r
  exact ((in_deep h O R).trans (e O _ _ _ r)).cast (by omega)

/-- The end of a trip. -/
theorem PL.exit {f d b q o} {c : List Bool} {q₁ n r far t n'} (p : PL δ d b q o c q₁ n) (h : win δ f (!d) c.reverse [] r = some
    (!d, far, t, n'))
    {R R' m} (hr : Resp δ d R (o ++ [(q₁, r)]) R' m) : Trip δ d (app b R) q (app far R') t (n + n' + m) := by
  intro O
  obtain ⟨W, x, y, r₁, r₂, e⟩ := hr.split
  exact ((p O _ _ _ r₁).trans ((trip_single r₂ _).trans (back_hub h O R'))).cast (by omega)

theorem Trip.single {d W q W' t n} (h : Trip δ d W q W' t n) : Resp δ d W [(q, t)] W' n := by
  simpa using Resp.cons h (.nil _)

theorem BT.leaf {f d b q o} {c : List Bool} {q₁ n r far t n'} (p : PL δ d b q o c q₁ n)
    (h : win δ f (!d) c.reverse [] r = some (!d, far, t, n')) : BT δ d b [(q, t)] far (o ++ [(q₁, r)]) (n + n') := by
  intro R R' m hr; exact (p.exit h hr).single

theorem BT.leaf0 {f d b q far t n} (h : win δ f d b [] q = some (!d, far, t, n)) : BT δ d b [(q, t)] far [] n := by
  intro R R' m hr; cases hr; exact Trip.single (fun O => in_hub h O R)

/-! ## Two halves that answer each other -/

/-- A cycle: the head goes to side `d` in state `q`, comes back in `t`, and comes back from the other side in the next state. -/
abbrev Cyc := List (Nat × Nat × Nat)

def chain : Nat → Cyc → Nat → Prop
  | q, [], q' => q = q'
  | q, (a, _, c) :: l, q' => q = a ∧ chain c l q'

instance : ∀ q l q', Decidable (chain q l q')
  | q, [], q' => inferInstanceAs (Decidable (q = q'))
  | _, (_, _, c) :: l, q' => @instDecidableAnd _ _ _ (instDecidableChain c l q')

theorem chain_append {l l' q q₁ q'} (h : chain q l q₁) (h' : chain q₁ l' q') : chain q (l ++ l') q' := by
  induction l generalizing q with
  | nil => cases h; exact h'
  | cons x l ih => exact ⟨h.1, ih h.2⟩

theorem chain_pw {l q} (h : chain q l q) (n : Nat) : chain q (pw n l) q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw_succ]; exact chain_append ih h

def cA (l : Cyc) : Str := l.map fun x => (x.1, x.2.1)
def cB (l : Cyc) : Str := l.map fun x => (x.2.1, x.2.2)

theorem exchange {d l q q' U V U' V' n m} (h : chain q l q') (a : Resp δ d U (cA l) U' n) (b : Resp δ (!d) V (cB l) V' m) :
    Run δ (n + m) ⟨d, U, V, q⟩ ⟨d, U', V', q'⟩ := by
  induction l generalizing q U V n m with
  | nil => cases h; cases a; cases b; exact .refl _
  | cons x l ih =>
    obtain ⟨p, t, r⟩ := x
    obtain ⟨rfl, h⟩ := h
    cases a with
    | cons t₁ a =>
      cases b with
      | cons t₂ b =>
        have := (t₁ V).trans (t₂ _)
        rw [Bool.not_not] at this
        exact (this.trans (ih h a b)).cast (by omega)

end

/-! ## Stream terms -/

/-- A stream as a shared term.  `id` and `len` only steer the search. -/
inductive Node where
  | nil
  | leaf (id q t : Nat)
  | cat (id len : Nat) (a b : Node)
  | pow (id len : Nat) (a : Node) (n : Nat)
  deriving Inhabited

namespace Node

def flat : Node → Str
  | nil => []
  | leaf _ q t => [(q, t)]
  | cat _ _ a b => a.flat ++ b.flat
  | pow _ _ a n => pw n a.flat

def len : Node → Nat
  | nil => 0
  | leaf .. => 1
  | cat _ l _ _ => l
  | pow _ l _ _ => l

def id : Node → Nat
  | nil => 0
  | leaf i _ _ => i
  | cat i _ _ _ => i
  | pow i _ _ _ => i

/-- Equality; terms that are the same object are seen to be equal at once. -/
def dec : (a b : Node) → Decidable (a = b)
  | nil, nil => isTrue rfl
  | leaf i q t, leaf i' q' t' =>
    if h : i = i' ∧ q = q' ∧ t = t' then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
     else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | cat i l a b, cat i' l' a' b' => withPtrEqDecEq (cat i l a b) (cat i' l' a' b') fun _ =>
    if h : i = i' ∧ l = l' then
      match dec a a', dec b b' with
      | isTrue ha, isTrue hb => isTrue (by obtain ⟨rfl, rfl⟩ := h; rw [ha, hb])
      | isFalse ha, _ => isFalse (by intro e; cases e; exact ha rfl)
      | _, isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | pow i l a n, pow i' l' a' n' => withPtrEqDecEq (pow i l a n) (pow i' l' a' n') fun _ =>
    if h : i = i' ∧ l = l' ∧ n = n' then
      match dec a a' with
      | isTrue ha => isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rw [ha])
      | isFalse ha => isFalse (by intro e; cases e; exact ha rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | nil, leaf .. | nil, cat .. | nil, pow .. | leaf .., nil | leaf .., cat .. | leaf .., pow .. | cat .., nil | cat .., leaf ..
  | cat .., pow .. | pow .., nil | pow .., leaf .. | pow .., cat .. => isFalse (by intro e; cases e)

instance : DecidableEq Node := dec

end Node

/-! ## The state of the program -/

abbrev Cells := List Bool

variable (δ : Table)

/-- What is known of a block that gets the stream `s`: the whole way through, or where the guessed answers fail. -/
inductive TRes (d : Bool) (b : Cells) (s : Str) where
  | ok (b' : Cells) (h' : UInt64) (o : Node) (n : Nat) (pf : BT δ d b s b' o.flat n)
  | fail (i : Nat) (o : Node) (why k : Nat)

/-- `why`: 0 = other answer to the head's side, 1 = no guess for an answer, 2 = a cycle inside one crossing was cut off, 3 = halt -/
instance {d b s} : Inhabited (TRes δ d b s) := ⟨.fail 0 .nil 3 0⟩

structure BE where
  s : Bool
  c : Cells
  q : Nat
  r : Option (Bool × Cells × Nat × Nat)
  pf : win δ 4096 s c [] q = r

structure TE where
  d : Bool
  b : Cells
  s : Node
  r : TRes δ d b s.flat

structure S where
  w : Nat
  mask : UInt64
  cut : Nat := 64
  cnt : Nat := 1
  ops : Nat := 0
  rho : Std.HashMap UInt64 Nat := {}
  ver : UInt64 := 7
  nodes : Std.HashMap UInt64 Node := {}
  blk : Std.HashMap UInt64 (BE δ) := {}
  memo : Std.HashMap UInt64 (TE δ) := {}
  cyc : Std.HashMap Nat (List Cyc) := {}
  hub : Std.HashMap UInt64 Nat := {}

def hc (d : Bool) (c : Cells) : UInt64 := c.foldl (fun x b => 2 * x + (if b then 1 else 0)) (if d then 3 else 2)
def push (m h : UInt64) (q : Nat) : UInt64 := (h * 8 + (q + 1).toUInt64) &&& m
def h3 (a b c : UInt64) : UInt64 := mixHash (mixHash a b) c

variable {δ}

def getRho (σ : S δ) (d : Bool) (c : Cells) (h : UInt64) (q : Nat) : Option Nat :=
  let x := hc d c
  match σ.rho[h3 x h 1]? with
  | some r => some r
  | none => σ.rho[h3 x q.toUInt64 2]?

def setRho (σ : S δ) (d : Bool) (c : Cells) (h : UInt64) (q t : Nat) : S δ :=
  let x := hc d c
  let k := h3 x h 1
  let k' := h3 x q.toUInt64 2
  let old := σ.rho[k]?
  if old = some t ∧ σ.rho.contains k' then σ else
    let e (k : UInt64) (o : Option Nat) : UInt64 := match o with | none => 0 | some v => h3 k v.toUInt64 5
    let ver := σ.ver ^^^ e k old ^^^ e k (some t)
    let σ := { σ with rho := σ.rho.insert k t, ver }
    if σ.rho.contains k' then σ else { σ with rho := σ.rho.insert k' t, ver := σ.ver ^^^ e k' (some t) }

def mkLeaf (q t : Nat) (σ : S δ) : { n : Node // n.flat = [(q, t)] } × S δ :=
  (⟨.leaf (8 * q + t + 1) q t, rfl⟩, σ)

/-- The next number for a term; numbers below 100 are the leaves. -/
def fresh (σ : S δ) : Nat := σ.cnt + 100

def mkPow (a : Node) (n : Nat) (σ : S δ) : { x : Node // x.flat = pw n a.flat } × S δ :=
  if h : n = 0 then (⟨.nil, by subst h; rfl⟩, σ)
  else if h : n = 1 then (⟨a, by subst h; rw [pw_one]⟩, σ)
  else if h : a = .nil then (⟨.nil, by subst h; simp [Node.flat, pw_nil]⟩, σ)
  else
    let raw (a : Node) (n : Nat) (σ : S δ) : { x : Node // x.flat = pw n a.flat } × S δ :=
      let k := h3 a.id.toUInt64 (hash n) 11
      let new (σ : S δ) : { x : Node // x.flat = pw n a.flat } × S δ :=
        let x := Node.pow (fresh σ) (a.len * n) a n
        (⟨x, rfl⟩, { σ with nodes := (if σ.nodes.size > 200000 then {} else σ.nodes).insert k x, cnt := σ.cnt + 1 })
      match σ.nodes[k]? with
      | some (.pow i l a' n') => if h : a' = a ∧ n' = n then (⟨.pow i l a' n', by simp [Node.flat, h.1, h.2]⟩, σ) else new σ
      | _ => new σ
    match a with
    | .pow i l b m => let (r, σ) := raw b (n * m) σ; (⟨r.1, by rw [r.2, pw_mul]; rfl⟩, σ)
    | a => raw a n σ

def rawCat (a b : Node) (σ : S δ) : { x : Node // x.flat = a.flat ++ b.flat } × S δ :=
  let k := h3 a.id.toUInt64 b.id.toUInt64 13
  let new (σ : S δ) : { x : Node // x.flat = a.flat ++ b.flat } × S δ :=
    let x := Node.cat (fresh σ) (a.len + b.len) a b
    (⟨x, rfl⟩, { σ with nodes := (if σ.nodes.size > 200000 then {} else σ.nodes).insert k x, cnt := σ.cnt + 1 })
  match σ.nodes[k]? with
  | some (.cat i l a' b') => if h : a' = a ∧ b' = b then (⟨.cat i l a' b', by simp [Node.flat, h.1, h.2]⟩, σ) else new σ
  | _ => new σ

/-- A term as a power. -/
def split (a : Node) : { x : Node × Nat // a.flat = pw x.2 x.1.flat } :=
  match a with
  | .pow _ _ b n => ⟨(b, n), rfl⟩
  | a => ⟨(a, 1), by simp [pw_one]⟩

def mkCat (a b : Node) (σ : S δ) : { x : Node // x.flat = a.flat ++ b.flat } × S δ :=
  if h : a = .nil then (⟨b, by subst h; simp [Node.flat]⟩, σ)
  else if h : b = .nil then (⟨a, by subst h; simp [Node.flat]⟩, σ)
  else
    let ⟨(x, n), hx⟩ := split a
    let ⟨(y, m), hy⟩ := split b
    if h : x = y then
      let (r, σ) := mkPow x (n + m) σ
      (⟨r.1, by rw [r.2, hx, hy, pw_add, h]⟩, σ)
    else match a with
      | .cat i l a₁ a₂ =>
        let ⟨(z, k), hz⟩ := split a₂
        if h : z = y then
          let (r, σ) := mkPow z (k + m) σ
          let (r', σ) := rawCat a₁ r.1 σ
          (⟨r'.1, by rw [r'.2, r.2, hy, pw_add, ← h, ← hz]; simp [Node.flat]⟩, σ)
        else rawCat (.cat i l a₁ a₂) b σ
      | a => rawCat a b σ

/-! ## Blocks -/

def block (s : Bool) (c : Cells) (q : Nat) (σ : S δ) : { r // win δ 4096 s c [] q = r } × S δ :=
  let k := h3 (hc s c) q.toUInt64 3
  let new (σ : S δ) : { r // win δ 4096 s c [] q = r } × S δ :=
    let r := win δ 4096 s c [] q
    (⟨r, rfl⟩, { σ with blk := σ.blk.insert k ⟨s, c, q, r, rfl⟩ })
  match σ.blk[k]? with
  | some e => if h : e.s = s ∧ e.c = c ∧ e.q = q then (⟨e.r, by obtain ⟨rfl, rfl, rfl⟩ := h; exact e.pf⟩, σ) else new σ
  | none => new σ

theorem PL.append {d b q o c₁ q₁ n o' c₂ q₂ n'} (p : PL δ d b q o c₁ q₁ n) (e : EP δ d c₁ q₁ o' c₂ q₂ n') :
    PL δ d b q (o ++ o') c₂ q₂ (n + n') := by
  intro O R R' m r
  obtain ⟨W, x, y, r₁, r₂, h⟩ := r.split
  exact ((p O _ _ _ r₁).trans (e O _ _ _ r₂)).cast (by omega)

theorem PL.start {d b q far q₁ n} (h : win δ 4096 d b [] q = some (d, far, q₁, n)) : PL δ d b q [] far.reverse q₁ n :=
  PL.mk (o := []) (n' := 0) h (EP.nil _ _ _)

def leafLoop (d : Bool) (b : Cells) (q t : Nat) : (fuel : Nat) → (c : Cells) → (h : UInt64) → (q₁ n : Nat) → (o : Node) →
    (k : Nat) → PL δ d b q o.flat c q₁ n → List (Cells × UInt64 × Node) → S δ → TRes δ d b [(q, t)] × S δ
  | 0, _, _, _, _, o, k, _, _, σ => (.fail 0 o 3 k, σ)
  | f + 1, c, h, q₁, n, o, k, p, seen, σ =>
    let h := push σ.mask h q₁
    match getRho σ d c h q₁ with
    | none => (.fail 0 o 1 k, σ)
    | some r =>
      match seen.findIdx? (fun x => x.2.1 == h && x.1 == c) with
      | some j =>
        let cyc := (seen.take (j + 1)).reverse
        let (u, σ) := cyc.foldl (fun (u, σ) x => let (y, σ) := mkCat u x.2.2 σ; (y.1, σ)) (Node.nil, σ)
        let (v, σ) := mkPow u σ.cut σ
        let (o, σ) := mkCat o v.1 σ
        (.fail 0 o.1 2 (k + σ.cut * (j + 1)), σ)
      | none =>
        let (⟨x, hx⟩, σ) := block (!d) c.reverse r σ
        match x, hx with
        | none, _ => (.fail 0 o 3 k, σ)
        | some (s', far, q₂, n'), hx =>
          let (l, σ) := mkLeaf q₁ r σ
          let (o', σ) := mkCat o l.1 σ
          if hs : s' = d then
            have e : EP δ d c q₁ [(q₁, r)] far.reverse q₂ n' := EP.one (by rw [hx, hs])
            leafLoop d b q t f far.reverse (push σ.mask h r) q₂ (n + n') o'.1 (k + 1)
              (by rw [o'.2, l.2]; exact p.append e) ((c, h, l.1) :: seen) σ
          else
            if ht : q₂ = t then
              (.ok far (push σ.mask h r) o'.1 (n + n') (by
                rw [o'.2, l.2]; subst ht
                exact BT.leaf p (by rw [hx]; cases d <;> cases s' <;> simp_all)), σ)
            else (.fail 0 o'.1 0 (k + 1), σ)

def trLeaf (d : Bool) (b : Cells) (h : UInt64) (q t : Nat) (σ : S δ) : TRes δ d b [(q, t)] × S δ :=
  let (⟨x, hx⟩, σ) := block d b q σ
  match x, hx with
  | none, _ => (.fail 0 .nil 3 0, σ)
  | some (s', far, q₁, n), hx =>
    if hs : s' = d then leafLoop d b q t 100000 far.reverse h q₁ n .nil 0 (PL.start (by rw [hx, hs])) [] σ
    else if ht : q₁ = t then
      (.ok far h .nil n (BT.leaf0 (by subst ht; rw [hx]; cases d <;> cases s' <;> simp_all)), σ)
    else (.fail 0 .nil 0 0, σ)

/-- `m` more copies of the stream `A`. -/
def runsN {d : Bool} {A : Str} (l : Nat) (f : (b : Cells) → UInt64 → S δ → TRes δ d b A × S δ) (b₀ : Cells) : (m i : Nat) →
    (b : Cells) → UInt64 → (o : Node) → (n : Nat) → BT δ d b₀ (pw i A) b o.flat n → S δ → TRes δ d b₀ (pw (i + m) A) × S δ
  | 0, _, b, h, o, n, p, σ => (.ok b h o n p, σ)
  | m + 1, i, b, h, o, n, p, σ =>
    match f b h σ with
    | (.fail j o' why k, σ) => let (o, σ) := mkCat o o' σ; (.fail (i * l + j) o.1 why k, σ)
    | (.ok b' h' o' n' p', σ) =>
      let (o, σ) := mkCat o o' σ
      let (r, σ) := runsN l f b₀ m (i + 1) b' h' o.1 (n + n') (by rw [o.2, pw_succ]; exact p.append p') σ
      ((by rw [show i + (m + 1) = i + 1 + m by omega]; exact r), σ)

/-- Where the states of the block under copies of a stream begin to repeat: `(p, c)`, and `c = 0` if they do not. -/
def explore {d : Bool} {A : Str} (f : (b : Cells) → UInt64 → S δ → TRes δ d b A × S δ) : (fuel m : Nat) → Cells → UInt64 →
    List (Cells × UInt64) → S δ → (Nat × Nat) × S δ
  | 0, m, _, _, _, σ => ((m, 0), σ)
  | fuel + 1, m, b, h, seen, σ =>
    match seen.findIdx? (fun x => x.2 == h && x.1 == b) with
    | some j => ((seen.length - (j + 1), j + 1), σ)
    | none =>
      if seen.length ≥ m then ((m, 0), σ) else
      match f b h σ with
      | (.fail .., σ) => ((m, 0), σ)
      | (.ok b' h' .., σ) => explore f fuel m b' h' ((b, h) :: seen) σ

def trPow {d : Bool} {A : Str} (l : Nat) (f : (b : Cells) → UInt64 → S δ → TRes δ d b A × S δ) (m : Nat) (b : Cells) (h : UInt64)
    (σ : S δ) : TRes δ d b (pw m A) × S δ :=
  let start (m : Nat) (b : Cells) (h : UInt64) (σ : S δ) : TRes δ d b (pw m A) × S δ :=
    let (r, σ) := runsN l f b m 0 b h .nil 0 (BT.nil d b) σ
    ((by rw [show m = 0 + m by omega]; exact r), σ)
  let ((p, c), σ) := explore f 100000 m b h [] σ
  if hc : c = 0 ∨ m < p + c then start (min m 100000000) b h σ |> fun (r, σ) =>
    match r with
    | .fail i o w k => (.fail i o w k, σ)
    | r => if hm : min m 100000000 = m then ((by rw [← hm]; exact r), σ) else (.fail 0 .nil 3 0, σ)
  else
    match start p b h σ with
    | (.fail i o w k, σ) => (.fail i o w k, σ)
    | (.ok b₁ h₁ o₁ n₁ p₁, σ) =>
      match start c b₁ h₁ σ with
      | (.fail .., σ) => (.fail 0 .nil 3 0, σ)
      | (.ok b₂ _ o₂ n₂ p₂, σ) =>
        if hb : b₂ = b₁ then
          let k := (m - p) / c
          let r := (m - p) % c
          let (x, σ) := mkPow o₂ k σ
          match start r b₁ h₁ σ with
          | (.fail .., σ) => (.fail 0 .nil 3 0, σ)
          | (.ok b₃ h₃ o₃ n₃ p₃, σ) =>
            let (y, σ) := mkCat o₁ x.1 σ
            let (z, σ) := mkCat y.1 o₃ σ
            (.ok b₃ h₃ z.1 (n₁ + k * n₂ + n₃) (by
              rw [z.2, y.2, x.2]
              have e : m = p + k * c + r := by
                have := Nat.div_add_mod (m - p) c
                have h1 : k * c = c * ((m - p) / c) := Nat.mul_comm _ _
                omega
              rw [e, pw_add, pw_add, pw_mul]
              subst hb
              exact (p₁.append (p₂.pow k)).append p₃), σ)
        else (.fail 0 .nil 3 0, σ)

def memoize (d : Bool) (b : Cells) (h : UInt64) (s : Node) (f : S δ → TRes δ d b s.flat × S δ) (σ : S δ) :
    TRes δ d b s.flat × S δ :=
  let k := h3 (h3 (hc d b) h σ.ver) s.id.toUInt64 17
  let new (σ : S δ) : TRes δ d b s.flat × S δ :=
    let (r, σ) := f { σ with ops := σ.ops + 1 }
    match r with
    | .fail i o 2 k => (.fail i o 2 k, σ)
    | r => (r, { σ with memo := (if σ.memo.size > 200000 then {} else σ.memo).insert k ⟨d, b, s, r⟩ })
  match σ.memo[k]? with
  | some e => if h : e.d = d ∧ e.b = b ∧ e.s = s then ((by obtain ⟨rfl, rfl, rfl⟩ := h; exact e.r), σ) else new σ
  | none => new σ

/-- A block gets a stream. -/
def tr : (s : Node) → (d : Bool) → (b : Cells) → (h : UInt64) → S δ → TRes δ d b s.flat × S δ
  | .nil, d, b, h, σ => (.ok b h .nil 0 (BT.nil d b), σ)
  | .leaf i q t, d, b, h, σ => memoize d b h (.leaf i q t) (trLeaf d b h q t) σ
  | .cat i l x y, d, b, h, σ => memoize d b h (.cat i l x y) (fun σ =>
      match tr x d b h σ with
      | (.fail i o w k, σ) => (.fail i o w k, σ)
      | (.ok b₁ h₁ o₁ n₁ p₁, σ) =>
        match tr y d b₁ h₁ σ with
        | (.fail i o w k, σ) => let (o, σ) := mkCat o₁ o σ; (.fail (x.len + i) o.1 w k, σ)
        | (.ok b₂ h₂ o₂ n₂ p₂, σ) =>
          let (o, σ) := mkCat o₁ o₂ σ
          (.ok b₂ h₂ o.1 (n₁ + n₂) (by rw [o.2]; exact p₁.append p₂), σ)) σ
  | .pow i l x m, d, b, h, σ => memoize d b h (.pow i l x m) (trPow x.len (fun b h σ => tr x d b h σ) m b h) σ

/-- The crossing during which the block sends its message number `i` (from 0) to the cells behind it, and the number of messages before it
in that crossing.  Only a hint. -/
partial def pre (s : Node) (d : Bool) (b : Cells) (h : UInt64) (i : Nat) (σ : S δ) : (Nat × Nat) × S δ :=
  match s with
  | .nil | .leaf .. => ((0, i), σ)
  | .cat _ _ x y =>
    match tr x d b h σ with
    | (.fail .., σ) => pre x d b h i σ
    | (.ok b₁ h₁ o₁ .., σ) =>
      if i < o₁.len then pre x d b h i σ else
        let ((j, k), σ) := pre y d b₁ h₁ (i - o₁.len) σ
        ((x.len + j, k), σ)
  | .pow _ _ x m =>
    let ((p, c), σ) := explore (fun b h σ => tr x d b h σ) 100000 m b h [] σ
    -- `g` more copies one by one, `z`: messages so far, `a`: copies so far
    let rec walk (g : Nat) (b : Cells) (h : UInt64) (i a : Nat) (σ : S δ) : (Option (Nat × Nat) × Cells × UInt64 × Nat) × S δ :=
      if g = 0 then ((none, b, h, i), σ) else
      let last (σ : S δ) := let ((j, k), σ) := pre x d b h i σ; ((some (a * x.len + j, k), b, h, i), σ)
      match tr x d b h σ with
      | (.fail .., σ) => last σ
      | (.ok b₁ h₁ o₁ .., σ) => if i < o₁.len then last σ else walk (g - 1) b₁ h₁ (i - o₁.len) (a + 1) σ
    match walk (if c = 0 then m else p) b h i 0 σ with
    | ((some r, _), σ) => (r, σ)
    | ((none, b, h, i), σ) =>
      -- the number of messages in a cycle
      let (tot, _, _, σ) := (List.range c).foldl (fun (t, b, h, σ) _ => match tr x d b h σ with
        | (.fail .., σ) => (t, b, h, σ)
        | (.ok b₁ h₁ o₁ .., σ) => (t + o₁.len, b₁, h₁, σ)) (0, b, h, σ)
      if tot = 0 then ((0, 0), σ) else
      match walk c b h (i % tot) (p + c * (i / tot)) σ with
      | ((some r, _), σ) => (r, σ)
      | ((none, _), σ) => ((0, 0), σ)

/-! ## Half tapes -/

/-- A block and the last states in which the head crossed its far end. -/
abbrev Blk := Cells × UInt64

def tp : List Blk → Tape
  | [] => blank
  | x :: W => app x.1 (tp W)

theorem blank_block (w : Nat) : app (List.replicate w false) blank = blank := by
  induction w with
  | zero => rfl
  | succ w ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

/-- The first block of a half tape. -/
def first (w : Nat) (W : List Blk) : { x : Blk × List Blk // tp W = app x.1.1 (tp x.2) } :=
  match W with
  | [] => ⟨((List.replicate w false, 0), []), (blank_block w).symm⟩
  | x :: W => ⟨(x, W), rfl⟩

variable (δ) in
inductive GRes (d : Bool) (W : List Blk) (s : Str) where
  | ok (W' : List Blk) (n : Nat) (pf : Resp δ d (tp W) s (tp W') n)
  | fail (i : Nat) (ks : List Nat) (why : Nat)

/-- A half tape gets a stream. -/
def go (d : Bool) : (fuel : Nat) → (W : List Blk) → (s : Node) → S δ → GRes δ d W s.flat × S δ
  | 0, _, _, σ => (.fail 0 [] 3, σ)
  | f + 1, W, s, σ =>
    if hs : s = .nil then (.ok W 0 (by subst hs; exact .nil _), σ) else
    let ⟨((b, h), R), hW⟩ := first σ.w W
    let up (i : Nat) (ks : List Nat) (why : Nat) (σ : S δ) : GRes δ d W s.flat × S δ :=
      let ((j, k), σ) := pre s d b h i σ
      (.fail j (k :: ks) why, σ)
    match tr s d b h σ with
    | (.ok b' h' o n p, σ) =>
      match go d f R o σ with
      | (.ok R' m r, σ) => (.ok ((b', h') :: R') (n + m) (by rw [hW]; exact p _ _ _ r), σ)
      | (.fail i ks why, σ) => up i ks why σ
    | (.fail i o why k, σ) =>
      match go d f R o σ with
      | (.ok .., σ) => (.fail i [k] why, σ)
      | (.fail i ks why, σ) => up i ks why σ

/-! ## The place where a guess fails -/

variable (δ) in
structure ERes (d : Bool) (c : Cells) (q : Nat) where
  c' : Cells
  h' : UInt64
  o : Node
  q' : Nat
  n : Nat
  pf : EP δ d c q o.flat c' q' n

/-- `m` more messages of the block to the cells behind it, all with the guessed answer. -/
def erun (d : Bool) (c₀ : Cells) (q₀ : Nat) : Nat → ERes δ d c₀ q₀ → S δ → Option (ERes δ d c₀ q₀) × S δ
  | 0, e, σ => (some e, σ)
  | m + 1, e, σ =>
    match getRho σ d e.c' e.h' e.q' with
    | none => (none, σ)
    | some r =>
      let (⟨x, hx⟩, σ) := block (!d) e.c'.reverse r σ
      match x, hx with
      | none, _ => (none, σ)
      | some (s', far, q₂, n'), hx =>
        if hs : s' = d then
          let (l, σ) := mkLeaf e.q' r σ
          let (o, σ) := mkCat e.o l.1 σ
          erun d c₀ q₀ m ⟨far.reverse, push σ.mask (push σ.mask e.h' r) q₂, o.1, q₂, e.n + n',
            by rw [o.2, l.2]; exact e.pf.append (EP.one (by rw [hx, hs]))⟩ σ
        else (none, σ)

def eexplore (d : Bool) : (m : Nat) → (c : Cells) → UInt64 → Nat → List (Cells × UInt64) → S δ → (Nat × Nat) × S δ
  | 0, _, _, _, seen, σ => ((seen.length, 0), σ)
  | m + 1, c, h, q, seen, σ =>
    match seen.findIdx? (fun x => x.2 == h && x.1 == c) with
    | some j => ((seen.length - (j + 1), j + 1), σ)
    | none =>
      let (e, σ) := erun d c q 1 ⟨c, h, .nil, q, 0, EP.nil d c q⟩ σ
      match e with
      | none => ((0, 0), σ)
      | some e => eexplore d m e.c' e.h' e.q' ((c, h) :: seen) σ

def erunAll (d : Bool) (c : Cells) (h : UInt64) (q m : Nat) (σ : S δ) : Option (ERes δ d c q) × S δ :=
  let init (c : Cells) (h : UInt64) (q : Nat) : ERes δ d c q := ⟨c, h, .nil, q, 0, EP.nil d c q⟩
  let ((p, y), σ) := eexplore d (min m 100000) c h q [] σ
  if y = 0 then (if m ≤ 100000 then erun d c q m (init c h q) σ else (none, σ)) else
  match erun d c q p (init c h q) σ with
  | (none, σ) => (none, σ)
  | (some e₁, σ) =>
    match erun d e₁.c' e₁.q' y (init e₁.c' e₁.h' e₁.q') σ with
    | (none, σ) => (none, σ)
    | (some e₂, σ) =>
      if hc : e₂.c' = e₁.c' ∧ e₂.q' = e₁.q' then
        let k := (m - p) / y
        let (x, σ) := mkPow e₂.o k σ
        match erun d e₁.c' e₁.q' ((m - p) % y) (init e₁.c' e₁.h' e₁.q') σ with
        | (none, σ) => (none, σ)
        | (some e₃, σ) =>
          let (u, σ) := mkCat e₁.o x.1 σ
          let (v, σ) := mkCat u.1 e₃.o σ
          (some ⟨e₃.c', e₃.h', v.1, e₃.q', e₁.n + k * e₂.n + e₃.n, by
            rw [v.2, u.2, x.2]
            have h2 := e₂.pf
            rw [hc.1, hc.2] at h2
            exact (e₁.pf.append (h2.pow k)).append e₃.pf⟩, σ)
      else (none, σ)

/-- A configuration: the head is about to enter `U` on side `d` in state `q`; `h` holds the last crossings of the cut, `q` included. -/
structure Conf where
  d : Bool
  U : List Blk
  V : List Blk
  q : Nat
  h : UInt64
  deriving Inhabited

def Conf.sc (c : Conf) : SC := ⟨c.d, tp c.U, tp c.V, c.q⟩

variable (δ) in
structure DRes (d : Bool) (W : List Blk) (s : Str) (V : List Blk) (q : Nat) where
  c : Conf
  n : Nat
  /-- the content of the block before the cut and the crossings, when the head comes back over the cut -/
  back : Option (Cells × UInt64)
  pf : ∃ W₁ a b, Resp δ d (tp W) s W₁ a ∧ Run δ b ⟨d, W₁, tp V, q⟩ c.sc ∧ n = a + b

/-- After the stream `s` the head enters `W` in state `q` and goes in to the place where the guess fails: `ks` says how many messages each
block has exchanged with the cells behind it in the crossing that is going on. -/
def dive (d back : Bool) : (ks : List Nat) → (W : List Blk) → (s : Node) → (V : List Blk) → (q : Nat) → UInt64 → S δ →
    Option (DRes δ d W s.flat V q) × S δ
  | [], W, s, V, q, h, σ =>
    match go d 1000000 W s σ with
    | (.fail .., σ) => (none, σ)
    | (.ok W' n p, σ) => (some ⟨⟨d, W', V, q, h⟩, n, none, tp W', n, 0, p, .refl _, rfl⟩, σ)
  | k :: ks, W, s, V, q, h, σ =>
    let ⟨((b, hb), R), hW⟩ := first σ.w W
    match tr s d b hb σ with
    | (.fail .., σ) => (none, σ)
    | (.ok b₁ h₁ o₁ n₁ p₁, σ) =>
      let (⟨x, hx⟩, σ) := block d b₁ q σ
      match x, hx with
      | none, _ => (none, σ)
      | some (s', far, q₁, n₂), hx =>
        let bk : Option (Cells × UInt64) := match V with
          | [] => none
          | v :: _ => some (v.1.reverse, h)
        if hs : s' = d then
          let last := back && ks.isEmpty
          match erunAll d far.reverse (push σ.mask h₁ q₁) q₁ (if last then k - 1 else k) σ with
          | (none, σ) => (none, σ)
          | (some e, σ) =>
            have pl : PL δ d b₁ q e.o.flat e.c' e.q' (n₂ + e.n) := PL.mk (by rw [hx, hs]) e.pf
            let (o, σ) := mkCat o₁ e.o σ
            if last then
              match getRho σ d e.c' e.h' e.q' with
              | none => (none, σ)
              | some r =>
                let (⟨y, hy⟩, σ) := block (!d) e.c'.reverse r σ
                match y, hy with
                | none, _ => (none, σ)
                | some (s'', far', t, n₃), hy =>
                  if hs' : s'' = d then (none, σ) else
                  let (l, σ) := mkLeaf e.q' r σ
                  let (o', σ) := mkCat e.o l.1 σ
                  let (o'', σ) := mkCat o₁ o'.1 σ
                  match go d 1000000 R o''.1 σ with
                  | (.fail .., σ) => (none, σ)
                  | (.ok R' m r', σ) =>
                    (some ⟨⟨!d, V, (far', push σ.mask e.h' r) :: R', t, push σ.mask h t⟩, n₁ + (n₂ + e.n + n₃) + m, bk, by
                      rw [o''.2, o'.2, l.2] at r'
                      obtain ⟨X, a, b, r₁, r₂, ea⟩ := r'.split
                      have hy' : win δ 4096 (!d) e.c'.reverse [] r = some (!d, far', t, n₃) := by
                        rw [hy]; cases d <;> cases s'' <;> simp_all
                      exact ⟨_, _, _, by rw [hW]; exact p₁ _ _ _ r₁, pl.exit hy' r₂ _, by omega⟩⟩, σ)
            else
              match dive d back ks R o.1 ((e.c'.reverse, h) :: V) e.q' e.h' σ with
              | (none, σ) => (none, σ)
              | (some r, σ) =>
                (some ⟨r.c, n₁ + (n₂ + e.n) + r.n, r.back, by
                  obtain ⟨W₁, a, b, r₁, r₂, ea⟩ := r.pf
                  rw [o.2] at r₁
                  obtain ⟨X, a₁, a₂, r₃, r₄, eb⟩ := r₁.split
                  exact ⟨_, _, _, by rw [hW]; exact p₁ _ _ _ r₃, (pl _ _ _ _ r₄).trans r₂, by omega⟩⟩, σ)
        else if back && ks.isEmpty then
          match go d 1000000 R o₁ σ with
          | (.fail .., σ) => (none, σ)
          | (.ok R' m r', σ) =>
            (some ⟨⟨!d, V, (far, h₁) :: R', q₁, push σ.mask h q₁⟩, n₁ + n₂ + m, bk, by
              have hx' : win δ 4096 d b₁ [] q = some (!d, far, q₁, n₂) := by rw [hx]; cases d <;> cases s' <;> simp_all
              exact ⟨_, n₁ + m, n₂, by rw [hW]; exact p₁ _ _ _ r', in_hub hx' _ _, by omega⟩⟩, σ)
        else (none, σ)

/-! ## The main loop -/

variable (δ) in
/-- Something the run reaches from `c`. -/
structure Next (c : Conf) where
  c' : Conf
  n : Nat
  pf : Run δ n c.sc c'.sc

def mkStr (l : Str) (σ : S δ) : { x : Node // x.flat = l } × S δ :=
  match l with
  | [] => (⟨.nil, rfl⟩, σ)
  | (q, t) :: l =>
    let (a, σ) := mkLeaf q t σ
    let (b, σ) := mkStr l σ
    let (c, σ) := mkCat a.1 b.1 σ
    (⟨c.1, by rw [c.2, a.2, b.2]; rfl⟩, σ)

/-- `m` times round the cycle, if both sides answer as it says. -/
def around (l : Cyc) (A : { x : Node // x.flat = cA l }) (B : { x : Node // x.flat = cB l }) (m : Nat) (c : Conf) (σ : S δ) :
    (Option (Next δ c) × Nat) × S δ :=
  let la := l.length
  let (a, σ) := mkPow A.1 m σ
  match go c.d 1000000 c.U a.1 σ with
  | (.fail i _ _, σ) => ((none, i / la), σ)
  | (.ok U n p, σ) =>
    let (b, σ) := mkPow B.1 m σ
    match go (!c.d) 1000000 c.V b.1 σ with
    | (.fail i _ _, σ) => ((none, i / la), σ)
    | (.ok V n' p', σ) =>
      if h : chain c.q l c.q then
        let hh := (List.replicate (min m 21) ()).foldl (fun h _ => l.foldl (fun h x => push σ.mask (push σ.mask h x.2.1) x.2.2) h) c.h
        ((some ⟨⟨c.d, U, V, c.q, hh⟩, n + n', by
          rw [a.2, A.2] at p
          rw [b.2, B.2] at p'
          exact exchange (chain_pw h m) (by rw [cA, pw_map]; exact p) (by rw [cB, pw_map]; exact p')⟩, m), σ)
      else ((none, 0), σ)

/-- As many times round the cycle as it goes. -/
partial def rounds (l : Cyc) (A : { x : Node // x.flat = cA l }) (B : { x : Node // x.flat = cB l }) (c : Conf) (m : Nat)
    (r : Next δ c) (tot : Nat) (σ : S δ) : (Next δ c × Nat) × S δ :=
  let rec attempt (m : Nat) (σ : S δ) : (Option (Next δ r.c') × Nat) × S δ :=
    if m = 0 then ((none, 0), σ) else
    match around l A B m r.c' σ with
    | ((some x, _), σ) => ((some x, m), σ)
    | ((none, m'), σ) => attempt (min m' (m - 1)) σ
  match attempt m σ with
  | ((none, _), σ) => ((r, tot), σ)
  | ((some x, m'), σ) =>
    let r := ⟨x.c', r.n + x.n, r.pf.trans x.pf⟩
    if m' < m ∨ m.log2 > 1000000 then ((r, tot + m'), σ) else rounds l A B c (m * m) r (tot + m') σ

/-- The cycles to try: the last crossings if they repeat, and cycles that have worked. -/
def cands (H : Str) (c : Conf) (σ : S δ) : List Cyc :=
  -- `H`: the last trips `(q, t)`, newest first
  let rep := (List.range 24).findSome? fun i =>
    let k := 2 * (i + 1)
    let x := H.take k
    if x.length = k ∧ (H.drop k).take k = x then
      let y := x.reverse
      let l : Cyc := (List.range (i + 1)).map fun j => ((y.getD (2 * j) (0, 0)).1, (y.getD (2 * j) (0, 0)).2, (y.getD (2 * j + 1) (0, 0)).2)
      if (l.headD (9, 9, 9)).1 = c.q then some l else none
    else none
  let old := σ.cyc.getD (2 * c.q + (if c.d then 1 else 0)) []
  match rep with
  | none => old.take 3
  | some l => l :: (old.filter (· ≠ l)).take 3

/-- The number that comes back with a cycle says how often it was gone round. -/
def tryCyc (c : Conf) : List Cyc → S δ → Option (Next δ c × Cyc × Nat) × S δ
  | [], σ => (none, σ)
  | l :: ls, σ =>
    let (A, σ) := mkStr (cA l) σ
    let (B, σ) := mkStr (cB l) σ
    let ((r, m), σ) := rounds l A B c 64 ⟨c, 0, .refl _⟩ 0 σ
    if m = 0 then tryCyc c ls σ else
      let key := 2 * c.q + (if c.d then 1 else 0)
      let σ := if m = 1 then σ else { σ with cyc := σ.cyc.insert key ((l :: (σ.cyc.getD key []).filter (· ≠ l)).take 6) }
      (some (r, l, m), σ)

def single (c : Conf) (σ : S δ) : Option (Next δ c × Option Nat) × S δ :=
  let kh := h3 (if c.d then 1 else 2) c.h 19
  let kq := h3 (if c.d then 1 else 2) c.q.toUInt64 23
  let g := match σ.hub[kh]? with
    | some g => g
    | none => σ.hub.getD kq 0
  let learn (t : Nat) (σ : S δ) : S δ := { σ with hub := (σ.hub.insert kh t).insert kq t }
  let (l, σ) := mkLeaf c.q g σ
  match go c.d 1000000 c.U l.1 σ with
  | (.ok U n p, σ) =>
    let σ := learn g σ
    let σ := match c.V with
      | [] => σ
      | v :: _ => setRho σ c.d v.1.reverse c.h c.q g
    (some (⟨⟨!c.d, c.V, U, g, push σ.mask c.h g⟩, n, by
      rw [l.2] at p; exact trip_single p _⟩, some g), σ)
  | (.fail _ ks why, σ) =>
    if why ≥ 3 then (none, σ) else
    let (r, σ) := dive c.d (why == 0) ks c.U .nil c.V c.q c.h σ
    let σ := if why = 2 then { σ with cut := σ.cut * σ.cut } else σ
    match r with
    | none => (none, σ)
    | some r =>
      let σ := match r.back with
        | none => σ
        | some (b, h) => setRho σ c.d b h ((h.toNat % 8) - 1) r.c.q
      let here := why = 0 ∧ ks.length ≤ 1
      let σ := if here then learn r.c.q σ else σ
      (some (⟨r.c, r.n, by
        obtain ⟨W, a, b, r₁, r₂, e⟩ := r.pf
        cases r₁
        rw [e, Nat.zero_add]; exact r₂⟩, if here then some r.c.q else none), σ)

variable (δ) in
abbrev Good := { n : Nat // ∃ c, Run δ n (Conf.sc ⟨true, [], [], 0, 1⟩) c }

instance : Inhabited (Good δ) := ⟨⟨0, _, .refl _⟩⟩

/-- The run up to `T` steps or `fuel` turns of the loop; the number of steps made. -/
partial def loop (T : Nat) (fuel : Nat) (c : Conf) (n : Nat) (pf : Run δ n (Conf.sc ⟨true, [], [], 0, 1⟩) c.sc) (H : Str) (σ : S δ) :
    Good δ × S δ :=
  if n ≥ T ∨ fuel = 0 then (⟨n, _, pf⟩, σ) else
  let (x, σ) := tryCyc c (cands H c σ) σ
  let (⟨c₁, H, n, pf⟩, σ) : (Σ' (c₁ : Conf) (_ : Str) (n : Nat), Run δ n (Conf.sc ⟨true, [], [], 0, 1⟩) c₁.sc) × S δ := match x with
    | none => (⟨c, H, n, pf⟩, σ)
    | some (r, l, m) =>
      let t := (l.flatMap fun x => [(x.1, x.2.1), (x.2.1, x.2.2)]).reverse
      -- a cycle that went round a few times only can be part of a longer one, so what came before it is kept
      (⟨r.c', if m < 24 then ((List.replicate m t).flatten ++ H).take 400 else t, n + r.n, pf.trans r.pf⟩, σ)
  match single c₁ σ with
  | (none, σ) => (⟨n, _, pf⟩, σ)
  | (some (r, t), σ) =>
    let H := match t with
      | none => []
      | some t => (c₁.q, t) :: (if H.length > 400 then H.take 100 else H)
    loop T (fuel - 1) r.c' (n + r.n) (pf.trans r.pf) H σ

variable (δ) in
/-- `w`: cells in a block; `K`: crossings that a guess looks back. -/
def run (w K T fuel : Nat) : Good δ × S δ :=
  loop T fuel ⟨true, [], [], 0, 1⟩ 0 (.refl _) []
    { w := w, mask := (8 ^ K - 1).toUInt64, hub := {} }

theorem run_ok {w K T fuel} (h : T ≤ (run δ w K T fuel).1.1) : ∃ c, TM.steps δ T (blankCfg 0) = some c := by
  obtain ⟨c, hc⟩ := (run δ w K T fuel).1.2
  have := hc.steps
  generalize (run δ w K T fuel).1.1 = n at *
  have e : (Conf.sc ⟨true, [], [], 0, 1⟩).toCfg = blankCfg 0 := rfl
  rw [e] at this
  cases hT : TM.steps δ T (blankCfg 0) with
  | some c => exact ⟨c, rfl⟩
  | none =>
    exfalso
    have key : ∀ (a b : Nat) (x : Cfg Nat), TM.steps δ a x = none → TM.steps δ (a + b) x = none := by
      intro a b
      induction a with
      | zero => intro x h; simp at h
      | succ a ih =>
        intro x h
        rw [Nat.add_right_comm]
        simp only [TM.steps] at h ⊢
        cases hs : TM.step δ x with
        | none => rfl
        | some y => rw [hs] at h; exact ih y h
    have := key T (n - T) _ hT
    rw [Nat.add_sub_cancel' h] at this
    simp_all

/-- The same for a machine with its own states: `δ` is its table with the states numbered by `f`. -/
theorem run_named {Q : Type} [DecidableEq Q] {δQ : Q → Bool → Option (Bool × Dir × Q)} {f : Q → Nat} {q₀ : Q} (hq : f q₀ = 0)
    (hδ : ∀ q b, δ (f q) b = (δQ q b).map (fun t => (t.1, t.2.1, f t.2.2))) {w K T fuel}
    (h : T ≤ (run δ w K T fuel).1.1) : ∃ c, TM.steps δQ T (blankCfg q₀) = some c := by
  have hs : ∀ (n : Nat) (c : Cfg Q), TM.steps δ n (renameCfg f c) = (TM.steps δQ n c).map (renameCfg f) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      have e := step_renameCfg δQ δ f hδ c
      cases h : TM.step δQ c with
      | none => rw [h] at e; simp only [TM.steps, h, e, Option.map_none]
      | some c' => rw [h] at e; simp only [TM.steps, h, e, Option.map_some]; exact ih c'
  obtain ⟨c, hc⟩ := run_ok h
  have e : renameCfg f (blankCfg q₀) = blankCfg 0 := by simp [renameCfg, blankCfg, hq]
  rw [← e, hs] at hc
  cases hT : TM.steps δQ T (blankCfg q₀) with
  | none => rw [hT] at hc; cases hc
  | some c => exact ⟨c, rfl⟩

end TM.Stream
