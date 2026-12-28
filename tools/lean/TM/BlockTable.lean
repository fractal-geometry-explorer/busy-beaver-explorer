import TM.Memo

/-!
# A checked run on blocks of cells with a table, for machines that leave most of the tape behind

The tape is cut into blocks of `K` cells, each a number; the head stands at an edge between two blocks, entering one of them.  A table says
for every block, side and state how the head leaves the block again: the new block, side and state, and the number of steps.  So one visit to
a block costs one lookup, whatever happens inside it.  Blocks far on the left are forgotten: the statements hold for some tape there, and the
run stops if the head comes back for it.  (A machine that moves on to the left is run as its mirror image, `TM/SameTable.lean`.)

An entry of the table is one number.  It is made from a run inside the block (`Memo.runLeaf`, which brings its own proof), and it is 0, "not
known", unless reading the number back gives that run's result.  So nothing has to be proved about the packing.

A long run can be cut into parts that are checked at the same time: `At x` says that the run from blank tape passes through `x`, and
`part_ok` leads from one such `x` to the next by evaluation.  An `x` is small, since it holds only the blocks near the head.  `At.runs` turns
the last one into a bounded run.
-/

namespace TM.BlockTable

open TM.Memo (edge ent exi)

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat) (dec : Nat → Q)

/-! ## Blocks and table entries -/

/-- The cells of the block `w` from left to right. -/
def bl (w : Nat) : List Bool := (List.range K).map w.testBit

/-- The block with these cells. -/
def num : List Bool → Nat
  | [] => 0
  | a :: w => a.toNat + 2 * num w

/-! A code below 16 is a side and a state: odd when the head moves left, and half of it numbers the state (`dec`).
An entry holds a code (4 bits), a number of steps (28 bits) and a block. -/

@[inline] def left (c : Nat) : Bool := c % 2 == 1
@[inline] def codeOf (p : Nat) : Nat := p % 16
@[inline] def stepsOf (p : Nat) : Nat := p / 16 % 268435456
@[inline] def blockOf (p : Nat) : Nat := p / 4294967296

/-- What the entry `p` for the block `w` entered with code `c` claims. -/
def Good (w c p : Nat) : Prop :=
  p ≠ 0 → ∀ L R, steps δ (stepsOf p) (ent (bl K w) (left c) (dec (c / 2)) L R) =
    some (exi (bl K (blockOf p)) (left (codeOf p)) (dec (codeOf p / 2)) L R)

/-- The entry for the index `16 w + c`; `S` is the number of states. -/
def entry (S i : Nat) : Nat :=
  match Memo.runLeaf δ (bl K (i / 16)) (left (i % 16)) (dec (i % 16 / 2)) with
  | none => 0
  | some r =>
    let s := ((List.range S).find? fun s => dec s = r.q).getD 0
    let p := 2 * s + r.d.toNat + 16 * r.n + 4294967296 * num r.t.cells
    if bl K (blockOf p) = r.t.cells ∧ left (codeOf p) = r.d ∧ dec (codeOf p / 2) = r.q ∧ stepsOf p = r.n then p else 0

theorem entry_good (S i : Nat) : Good δ K dec (i / 16) (i % 16) (entry δ K dec S i) := by
  unfold entry
  split
  · exact fun h => absurd rfl h
  · next r _ =>
    dsimp only
    split
    · next h => intro _ L R; rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; exact r.ok L R
    · exact fun h => absurd rfl h

def table (S : Nat) : Array Nat := Array.ofFn fun i : Fin (16 * 2 ^ K) => entry δ K dec S i

@[inline] def look (T : Array Nat) (i : Nat) : Nat := if h : i < T.size then T[i] else 0

theorem look_good (S : Nat) {w c : Nat} (hc : c < 16) : Good δ K dec w c (look (table δ K dec S) (w * 16 + c)) := by
  unfold look
  split
  · have h := entry_good δ K dec S (w * 16 + c)
    rw [show (w * 16 + c) / 16 = w by omega, show (w * 16 + c) % 16 = c by omega] at h
    simpa [table] using h
  · exact fun h => absurd rfl h

/-! ## Visits -/

/-- The tape right of an edge, nearest block first. -/
def RT : List Nat → Tape
  | [] => blank
  | w :: r => app (bl K w) (RT r)

/-- The tape left of an edge, nearest block first, up to the tape `L`. -/
def LT (L : Tape) : List Nat → Tape
  | [] => L
  | w :: l => app (bl K w).reverse (LT L l)

/-- Blocks on the left and on the right of the edge, code of the head, steps so far. -/
structure X where
  l : List Nat
  r : List Nat
  c : Nat
  n : Nat
  deriving DecidableEq

def X.cfg (L : Tape) (x : X) : Cfg Q := edge (left x.c) (LT K L x.l) (RT K x.r) (dec (x.c / 2))

/-- At most `f` visits.  Stops early at the last block of the left list, and at an unknown entry. -/
def visits (T : Array Nat) : Nat → List Nat → List Nat → Nat → Nat → X
  | 0, l, r, c, n => ⟨l, r, c, n⟩
  | f + 1, l, r, c, n =>
    if left c then
      match l with
      | [] => ⟨[], r, c, n⟩
      | w :: l =>
        let p := look T (w * 16 + c)
        if p = 0 then ⟨w :: l, r, c, n⟩
        else if left (codeOf p) then visits T f l (blockOf p :: r) (codeOf p) (n + stepsOf p)
        else visits T f (blockOf p :: l) r (codeOf p) (n + stepsOf p)
    else
      match r with
      | [] =>
        let p := look T c
        if p = 0 then ⟨l, [], c, n⟩
        else if left (codeOf p) then visits T f l [blockOf p] (codeOf p) (n + stepsOf p)
        else visits T f (blockOf p :: l) [] (codeOf p) (n + stepsOf p)
      | w :: r =>
        let p := look T (w * 16 + c)
        if p = 0 then ⟨l, w :: r, c, n⟩
        else if left (codeOf p) then visits T f l (blockOf p :: r) (codeOf p) (n + stepsOf p)
        else visits T f (blockOf p :: l) r (codeOf p) (n + stepsOf p)

theorem bl_zero_blank : app (bl K 0) blank = blank := by
  unfold bl
  induction List.range K with
  | nil => rfl
  | cons i l ih => simp [ih, cons_false_blank]

theorem bl_zero_reverse : app (bl K 0).reverse blank = blank := by
  unfold bl
  rw [← List.map_reverse]
  induction (List.range K).reverse with
  | nil => rfl
  | cons i l ih => simp [ih, cons_false_blank]

variable {δ K dec}

/-- `x` is the configuration after `x.n` steps from `c₀`. -/
def Inv (δ : Q → Bool → Option (Bool × Dir × Q)) (K : Nat) (dec : Nat → Q) (c₀ : Cfg Q) (L : Tape) (x : X) : Prop :=
  x.c < 16 ∧ steps δ x.n c₀ = some (x.cfg K dec L)

omit [DecidableEq Q] in
/-- One visit. -/
theorem visit {c₀ : Cfg Q} {n c p w : Nat} {L R : Tape} (g : Good δ K dec w c p) (hp : p ≠ 0)
    (h : steps δ n c₀ = some (ent (bl K w) (left c) (dec (c / 2)) L R)) :
    steps δ (n + stepsOf p) c₀ = some (exi (bl K (blockOf p)) (left (codeOf p)) (dec (codeOf p / 2)) L R) :=
  steps_seq δ h (g hp L R)

theorem visits_ok (S : Nat) (c₀ : Cfg Q) (L : Tape) (f : Nat) : ∀ (l r : List Nat) (c n : Nat), Inv δ K dec c₀ L ⟨l, r, c, n⟩ →
    Inv δ K dec c₀ L (visits (table δ K dec S) f l r c n) := by
  induction f with
  | zero => exact fun _ _ _ _ h => h
  | succ f ih =>
    intro l r c n h
    have g := fun w => look_good δ K dec S (w := w) h.1
    have lt : ∀ p, codeOf p < 16 := fun p => Nat.mod_lt _ (by decide)
    have go : ∀ (w : Nat) (l r : List Nat), look (table δ K dec S) (w * 16 + c) ≠ 0 →
        steps δ n c₀ = some (ent (bl K w) (left c) (dec (c / 2)) (LT K L l) (RT K r)) →
        Inv δ K dec c₀ L (if left (codeOf (look (table δ K dec S) (w * 16 + c))) then
          visits (table δ K dec S) f l (blockOf (look (table δ K dec S) (w * 16 + c)) :: r)
            (codeOf (look (table δ K dec S) (w * 16 + c))) (n + stepsOf (look (table δ K dec S) (w * 16 + c)))
          else visits (table δ K dec S) f (blockOf (look (table δ K dec S) (w * 16 + c)) :: l) r
            (codeOf (look (table δ K dec S) (w * 16 + c))) (n + stepsOf (look (table δ K dec S) (w * 16 + c)))) := by
      intro w l r hp hs
      have v := visit (g w) hp hs
      generalize look (table δ K dec S) (w * 16 + c) = p at *
      split
      · next e => rw [e] at v; exact ih _ _ _ _ ⟨lt p, by rw [v]; simp only [X.cfg, e]; rfl⟩
      · next e =>
        rw [Bool.not_eq_true] at e; rw [e] at v
        exact ih _ _ _ _ ⟨lt p, by rw [v]; simp only [X.cfg, e]; rfl⟩
    unfold visits
    split
    · next e =>
      split
      · exact h
      · next w l =>
        dsimp only
        split
        · exact h
        · next hp => exact go w l r hp (by rw [h.2]; simp only [X.cfg, e]; rfl)
    · next e =>
      rw [Bool.not_eq_true] at e
      split
      · dsimp only
        split
        · exact h
        · next hp =>
          have := go 0 l [] (by simpa using hp) (by
            rw [h.2]; simp only [X.cfg, e, RT, ent, bl_zero_blank]; rfl)
          simpa using this
      · next w r =>
        dsimp only
        split
        · exact h
        · next hp => exact go w l r hp (by rw [h.2]; simp only [X.cfg, e]; rfl)

/-! ## Long runs -/

theorem LT_append (L : Tape) (a b : List Nat) : LT K L (a ++ b) = LT K (LT K L b) a := by
  induction a with
  | nil => rfl
  | cons w a ih => simp only [List.cons_append, LT, ih]

/-- Forgets the blocks on the left beyond the nearest `b`. -/
def X.cut (b : Nat) (x : X) : X := { x with l := x.l.take b }

variable (δ K dec) in
/-- The run from blank tape in state `q₀` is at `x` after `x.n` steps, with some tape left of the blocks that `x` holds. -/
def At (q₀ : Q) (x : X) : Prop := ∃ L, Inv δ K dec (blankCfg q₀) L x

omit [DecidableEq Q] in
theorem At.cut {q₀ : Q} {x : X} (b : Nat) (h : At δ K dec q₀ x) : At δ K dec q₀ (x.cut b) := by
  obtain ⟨L, h₁, h₂⟩ := h
  refine ⟨LT K L (x.l.drop b), h₁, ?_⟩
  simp only [X.cfg, X.cut, ← LT_append, List.take_append_drop]; exact h₂

omit [DecidableEq Q] in
/-- A bounded run: the machine has not halted before step `x.n`. -/
theorem At.runs {q₀ : Q} {x : X} (h : At δ K dec q₀ x) {N : Nat} (hN : N ≤ x.n) : ∃ c, steps δ N (blankCfg q₀) = some c := by
  obtain ⟨L, _, h₂⟩ := h
  rw [show x.n = N + (x.n - N) by omega] at h₂
  exact steps_le δ h₂

/-- `b` blank blocks on the left, in the state with number `q`. -/
def start (q b : Nat) : X := ⟨List.replicate b 0, [], 2 * q, 0⟩

omit [DecidableEq Q] in
theorem start_at {q : Nat} (hq : q < 8) (b : Nat) : At δ K dec (dec q) (start q b) := by
  have e : left (2 * q) = false := by simp [left]
  have z : LT K blank (List.replicate b 0) = blank := by
    induction b with
    | zero => rfl
    | succ b ih => rw [List.replicate_succ, LT, ih, bl_zero_reverse]
  refine ⟨blank, by show 2 * q < 16; omega, ?_⟩
  simp only [start, X.cfg, e, z, show 2 * q / 2 = q by omega]; rfl

/-- `f` rounds of `F` visits.  After each, the left list is cut to `B` blocks if it is longer than `2 B`. -/
def rounds (F B : Nat) (T : Array Nat) : Nat → X → X
  | 0, x => x
  | f + 1, x =>
    let y := visits T F x.l x.r x.c x.n
    rounds F B T f (if y.l.length ≤ 2 * B then y else y.cut B)

theorem visits_at (S : Nat) {q₀ : Q} {x : X} (f : Nat) (h : At δ K dec q₀ x) :
    At δ K dec q₀ (visits (table δ K dec S) f x.l x.r x.c x.n) :=
  let ⟨L, h⟩ := h
  ⟨L, visits_ok S _ L f x.l x.r x.c x.n h⟩

theorem rounds_at (S F B : Nat) {q₀ : Q} (f : Nat) : ∀ {x : X}, At δ K dec q₀ x → At δ K dec q₀ (rounds F B (table δ K dec S) f x) := by
  induction f with
  | zero => exact fun h => h
  | succ f ih =>
    intro x h
    refine ih ?_
    split
    · exact visits_at S F h
    · exact (visits_at S F h).cut B

variable (δ K dec) in
/-- The configuration after `v` visits from `x`, for `S` states.  A round is `2 ^ 20` visits. -/
def run (S B v : Nat) (x : X) : X :=
  let T := table δ K dec S
  let y := rounds 1048576 B T (v / 1048576) x
  visits T (v % 1048576) y.l y.r y.c y.n

theorem run_at (S B v : Nat) {q₀ : Q} {x : X} (h : At δ K dec q₀ x) : At δ K dec q₀ (run δ K dec S B v x) :=
  visits_at S _ (rounds_at S _ B _ h)

/-- **One part of a long run**, from `x` to `y`. -/
theorem part_ok (S B v : Nat) {q₀ : Q} {x y : X} (h : (run δ K dec S B v x).cut y.l.length = y) (hx : At δ K dec q₀ x) : At δ K dec q₀ y :=
  h ▸ (run_at S B v hx).cut _

/-- The `n` blocks packed into the number `p`, the first one lowest. -/
def unpack (K n p : Nat) : List Nat := (List.range n).map fun i => (p >>> (K * i)) % 2 ^ K

end TM.BlockTable
