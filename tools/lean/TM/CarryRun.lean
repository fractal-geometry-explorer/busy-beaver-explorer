import TM.MacroRun
import TM.DfaPair

/-!
# A fast checked run on blocks of cells, with one block carried behind the head

The tape is two stacks of runs of equal blocks, of `K` cells each (8 unless told otherwise). The head stands at an edge between two blocks and takes the block behind it along
(`carry`). One move reads the next block: the machine runs inside the two blocks until it leaves them, on the far side (the trip goes
on) or on the near side (it turns). When it leaves on the far side in the same state and with the same block behind it, every block of
the run in front is crossed in the same way, so the whole run is crossed in one move. The carried block matters: a head that steps
back a few cells on its way would turn at every edge without it.

All moves are looked up in one table (`Tab`), built by `Tab.build` and checked once by `Tab.ok`: each entry is the result of a run of the
machine inside its two blocks (`lrun` of `TM/MacroRun.lean`). `run_ok`: if the run accounts for `N` steps, the machine makes `N` steps
from blank tape without halting. A move that is not in the table stops the run; it can only make the check fail.
-/

namespace TM.CarryRun

open TM TM.MR

variable {Q : Type} [DecidableEq Q]

/-! ## Blocks and stacks -/

/-- The cells of block `b` from left to right. -/
def bl (K b : Nat) : List Bool := (List.range K).map b.testBit

/-- The block with these cells. -/
def num : List Bool → Nat
  | [] => 0
  | a :: w => a.toNat + 2 * num w

/-- The cells of a block nearest to the head first, for a block on the left (`true`) or on the right of it. -/
def near (K : Nat) (left : Bool) (b : Nat) : List Bool := if left then (bl K b).reverse else bl K b

inductive Stk where
  | nil
  | cons (b n : Nat) (s : Stk)
  deriving Inhabited

def Stk.den (K : Nat) (left : Bool) : Stk → Tape
  | .nil => blank
  | .cons b n s => rep n (near K left b) (s.den K left)

@[inline] def Stk.push (b n : Nat) : Stk → Stk
  | .nil => if b = 0 then .nil else .cons b n .nil
  | .cons b' n' s => if b' = b then .cons b (n + n') s else .cons b n (.cons b' n' s)

theorem near_zero (K : Nat) (left : Bool) (n : Nat) : rep n (near K left 0) blank = blank :=
  rep_allzero_blank n _ (by cases left <;> simp [near, bl])

theorem Stk.den_push (K : Nat) (left : Bool) (b n : Nat) (s : Stk) :
    (s.push b n).den K left = rep n (near K left b) (s.den K left) := by
  cases s with
  | nil =>
    simp only [Stk.push]; split
    · rename_i h; subst h; exact (near_zero K left n).symm
    · rfl
  | cons b' n' s =>
    simp only [Stk.push]; split
    · rename_i h; subst h; exact rep_add n n' _ _
    · rfl

/-! ## The table -/

/-- What the head brings to an edge: moving left or not, the state, the block behind it. -/
structure Node (Q : Type) where
  left : Bool
  q : Q
  carry : Nat
  deriving DecidableEq

/-- A move: does the trip go on, the block left behind, the next node, the steps. -/
structure Entry where
  pass : Bool
  out : Nat
  node : Nat
  n : Nat
  deriving Inhabited

variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The most steps inside two blocks. -/
@[irreducible] def FUEL : Nat := 10000

/-- The machine inside the two blocks. -/
def inside (K : Nat) (x : Node Q) (b : Nat) : Option (LR Q) :=
  if x.left then
    match near K true b with
    | [] => none
    | a :: l => lrun δ FUEL 0 l (a :: near K false x.carry) x.q
  else lrun δ FUEL 0 (near K true x.carry) (near K false b) x.q

/-- What an entry claims. -/
def Entry.fits (K : Nat) (x y : Node Q) (e : Entry) : LR Q → Bool
  | .exR n l q => !y.left && (e.pass == !x.left) && decide (n = e.n) && decide (q = y.q) &&
      decide (l = near K true y.carry ++ near K true e.out)
  | .exL n r q => y.left && (e.pass == x.left) && decide (n = e.n) && decide (q = y.q) &&
      decide (r = near K false y.carry ++ near K false e.out)
  | .halt => false

structure Tab (Q : Type) where
  /-- The cells of a block. -/
  K : Nat
  nodes : Array (Node Q)
  /-- The move of node `i` on block `b` at `2^K i + b`. -/
  moves : Array (Option Entry)

/-- The number of blocks. -/
def Tab.W (T : Tab Q) : Nat := 2 ^ T.K

def Tab.okAt (T : Tab Q) (k : Nat) : Bool :=
  match T.moves[k]? with
  | some (some e) =>
    match T.nodes[k / T.W]?, T.nodes[e.node]? with
    | some x, some y =>
      match inside δ T.K x (k % T.W) with
      | some r => e.fits T.K x y r
      | none => false
    | _, _ => false
  | _ => true

/-- The table is right, and its first node is the start: moving right in state `q₀` with blank cells behind. -/
def Tab.ok (T : Tab Q) (q₀ : Q) : Bool :=
  decide (T.nodes[0]? = some ⟨false, q₀, 0⟩) && DfaPair.allBelow (T.okAt δ) T.moves.size

/-- All nodes that can be reached, and their moves on every block. Unverified. -/
def Tab.build : Nat → Nat → Tab Q → Tab Q
  | 0, _, T => T
  | fuel + 1, i, T =>
    match T.nodes[i]? with
    | none => T
    | some x =>
      let row := (List.range T.W).foldl (fun (p : Array (Node Q) × Array (Option Entry)) b =>
        let add := fun (left : Bool) (n : Nat) (w : List Bool) (q : Q) =>
          let v := fun (u : List Bool) => num (if left then u else u.reverse)
          let y : Node Q := ⟨left, q, v (w.take T.K)⟩
          let j := p.1.findIdx (fun z => decide (z = y))
          (if j < p.1.size then p.1 else p.1.push y, p.2.set! b (some ⟨left == x.left, v (w.drop T.K), j, n⟩))
        match inside δ T.K x b with
        | some (.exR n l q) => add false n l q
        | some (.exL n r q) => add true n r q
        | _ => p) (T.nodes, Array.replicate T.W none)
      Tab.build fuel (i + 1) ⟨T.K, row.1, T.moves ++ row.2⟩

def Tab.make (q₀ : Q) (K : Nat := 8) : Tab Q := Tab.build δ 100000 0 ⟨K, #[⟨false, q₀, 0⟩], #[]⟩

/-! ## The run -/

/-- The node, the two stacks, the steps so far. -/
structure St where
  node : Nat
  left : Bool
  l : Stk
  r : Stk
  n : Nat

/-- The configuration of a node between the tapes `L` and `R`. -/
def Node.cfg (K : Nat) (x : Node Q) (L R : Tape) : Cfg Q :=
  if x.left then lcfg L (app (near K false x.carry) R) x.q else ⟨app (near K true x.carry) L, R, x.q⟩

def St.Is (T : Tab Q) (s : St) (c : Cfg Q) : Prop :=
  ∃ x, T.nodes[s.node]? = some x ∧ x.left = s.left ∧ c = x.cfg T.K (s.l.den T.K true) (s.r.den T.K false)

/-- One move; `none` if the table has none. -/
@[inline] def move (W : Nat) (moves : Array (Option Entry)) (s : St) : Option St :=
  match s with
  | ⟨i, left, l, r, n⟩ =>
    match (if left then l else r) with
    | .nil =>
      match moves.getD (W * i) none with
      | none => none
      | some e =>
        if e.pass then
          if left then some ⟨e.node, true, .nil, r.push e.out 1, n + e.n⟩ else some ⟨e.node, false, l.push e.out 1, .nil, n + e.n⟩
        else if left then some ⟨e.node, false, Stk.nil.push e.out 1, r, n + e.n⟩
        else some ⟨e.node, true, l, Stk.nil.push e.out 1, n + e.n⟩
    | .cons b k t =>
      if W ≤ b then none else
      match moves.getD (W * i + b) none with
      | none => none
      | some e =>
        if e.pass then
          if e.node = i then
            if left then some ⟨i, true, t, r.push e.out k, n + k * e.n⟩ else some ⟨i, false, l.push e.out k, t, n + k * e.n⟩
          else
            match k with
            | 0 => none
            | k + 1 =>
              let f := if k = 0 then t else .cons b k t
              if left then some ⟨e.node, true, f, r.push e.out 1, n + e.n⟩ else some ⟨e.node, false, l.push e.out 1, f, n + e.n⟩
        else
          match k with
          | 0 => none
          | k + 1 =>
            let f := if k = 0 then t else .cons b k t
            if left then some ⟨e.node, false, f.push e.out 1, r, n + e.n⟩ else some ⟨e.node, true, l, f.push e.out 1, n + e.n⟩

/-- Moves until `N` steps are reached (the fields of `St` are separate arguments, for speed). -/
def go (W : Nat) (moves : Array (Option Entry)) (N : Nat) : Nat → Nat → Bool → Stk → Stk → Nat → St
  | 0, i, left, l, r, n => ⟨i, left, l, r, n⟩
  | f + 1, i, left, l, r, n =>
    if N ≤ n then ⟨i, left, l, r, n⟩ else
      match move W moves ⟨i, left, l, r, n⟩ with
      | none => ⟨i, left, l, r, n⟩
      | some ⟨i, left, l, r, n⟩ => go W moves N f i left l r n

def run (W : Nat) (moves : Array (Option Entry)) (N fuel : Nat) (s : St) : St := go W moves N fuel s.node s.left s.l s.r s.n

/-- The whole check: the table is right and the run reaches `N` steps. -/
def check (T : Tab Q) (q₀ : Q) (N fuel : Nat) : Bool :=
  T.ok δ q₀ && decide (N ≤ (run T.W T.moves N fuel ⟨0, false, .nil, .nil, 0⟩).n)

/-! ## A table that is filled in on the way

With long blocks most moves are never made, and a table of all of them takes long to build. `far` takes the table of the
moves made in the first thousandth of the run, checks it, and starts again; whenever the run stops at a move that is not there, the move
is worked out and added, the larger table is checked, and the run goes on. -/

/-- The table with the move that the run needs next. Unverified. -/
def Tab.learn (T : Tab Q) (s : St) : Tab Q :=
  match T.nodes[s.node]? with
  | none => T
  | some x =>
    let b := match (if s.left then s.l else s.r) with
      | .nil => 0
      | .cons b _ _ => b
    let add := fun (left : Bool) (n : Nat) (w : List Bool) (q : Q) =>
      let v := fun (u : List Bool) => num (if left then u else u.reverse)
      let y : Node Q := ⟨left, q, v (w.take T.K)⟩
      let j := T.nodes.findIdx (fun z => decide (z = y))
      let e : Entry := ⟨left == x.left, v (w.drop T.K), j, n⟩
      if j < T.nodes.size then ⟨T.K, T.nodes, T.moves.set! (T.W * s.node + b) (some e)⟩
      else (⟨T.K, T.nodes.push y, (T.moves ++ Array.replicate T.W none).set! (T.W * s.node + b) (some e)⟩ : Tab Q)
    match inside δ T.K x b with
    | some (.exR n l q) => add false n l q
    | some (.exL n r q) => add true n r q
    | _ => T

/-- The table of a first run to `N` steps. Unverified, and so without any check on the way. -/
def Tab.warm (N fuel : Nat) : Nat → Tab Q → St → Tab Q
  | 0, T, _ => T
  | k + 1, T, s =>
    let s' := run T.W T.moves N fuel s
    if N ≤ s'.n then T else Tab.warm N fuel k (T.learn δ s') s'

/-- Run, learn the missing move, go on; at most so many times. -/
def farGo (q₀ : Q) (N fuel : Nat) : Nat → Tab Q → St → Bool
  | 0, _, _ => false
  | k + 1, T, s =>
    let s' := run T.W T.moves N fuel s
    if N ≤ s'.n then true else
      let T' := T.learn δ s'
      T'.ok δ q₀ && decide (T'.K = T.K) && decide (T'.nodes[s'.node]? = T.nodes[s'.node]?) && farGo q₀ N fuel k T' s'

/-- The whole check with blocks of `K` cells: the run from blank tape reaches `N` steps. -/
def far (K : Nat) (q₀ : Q) (N fuel : Nat) : Bool :=
  let s : St := ⟨0, false, .nil, .nil, 0⟩
  let T : Tab Q := Tab.warm δ (N / 1000) fuel 100000 ⟨K, #[⟨false, q₀, 0⟩], Array.replicate (2 ^ K) none⟩ s
  T.ok δ q₀ && farGo δ q₀ N fuel 100000 T s

/-! ## Soundness -/

variable {δ}

omit [DecidableEq Q] in
theorem inside_eq {K : Nat} {x : Node Q} {b : Nat} {r : LR Q} (h : inside δ K x b = some r) :
    ∃ l₀ r₀, lrun δ FUEL 0 l₀ r₀ x.q = some r ∧ ∀ L R : Tape,
      (if x.left then x.cfg K (app (near K true b) L) R else x.cfg K L (app (near K false b) R)) = ⟨app l₀ L, app r₀ R, x.q⟩ := by
  cases hx : x.left with
  | true =>
    simp only [inside, hx, ite_true] at h
    split at h
    · cases h
    · rename_i a l e
      exact ⟨l, a :: near K false x.carry, h, fun L R => by simp only [Node.cfg, hx, ite_true, e]; rfl⟩
  | false =>
    simp only [inside, hx, ite_false, Bool.false_eq_true] at h
    exact ⟨near K true x.carry, near K false b, h, fun L R => by simp [Node.cfg, hx]⟩

/-- An entry is a run of the machine, for all tapes on both sides. -/
theorem entry_sound {K : Nat} {x y : Node Q} {b : Nat} {e : Entry} {r : LR Q} (h : inside δ K x b = some r) (hf : e.fits K x y r = true)
    (L R : Tape) : e.pass = (x.left == y.left) ∧
      steps δ e.n (if x.left then x.cfg K (app (near K true b) L) R else x.cfg K L (app (near K false b) R)) =
        some (if y.left then y.cfg K L (app (near K false e.out) R) else y.cfg K (app (near K true e.out) L) R) := by
  obtain ⟨l₀, r₀, hin, start⟩ := inside_eq h
  have key := lrun_sound δ _ _ _ _ _ _ hin
  rw [start]
  cases r with
  | halt => cases hf
  | exR n l q =>
    simp only [Entry.fits, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨hy, hp⟩, rfl⟩, rfl⟩, rfl⟩ := hf
    refine ⟨by rw [hp, hy]; cases x.left <;> rfl, ?_⟩
    have := key L R
    rw [Nat.sub_zero, ← app_app] at this
    rw [this, hy]; simp only [Node.cfg, hy]; rfl
  | exL n r q =>
    simp only [Entry.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨hy, hp⟩, rfl⟩, rfl⟩, rfl⟩ := hf
    refine ⟨by rw [hp, hy]; cases x.left <;> rfl, ?_⟩
    have := key L R
    rw [Nat.sub_zero, ← app_app] at this
    rw [this, hy]; simp only [Node.cfg, hy]; rfl

theorem entry_at {T : Tab Q} {q₀ : Q} (hT : T.ok δ q₀ = true) {i b : Nat} (hb : b < T.W) {x : Node Q}
    (hx : T.nodes[i]? = some x) {e : Entry} (he : T.moves.getD (T.W * i + b) none = some e) :
    ∃ y, T.nodes[e.node]? = some y ∧ ∀ L R : Tape, e.pass = (x.left == y.left) ∧
      steps δ e.n (if x.left then x.cfg T.K (app (near T.K true b) L) R else x.cfg T.K L (app (near T.K false b) R)) =
        some (if y.left then y.cfg T.K L (app (near T.K false e.out) R) else y.cfg T.K (app (near T.K true e.out) L) R) := by
  simp only [Tab.ok, Bool.and_eq_true] at hT
  have hW : 0 < T.W := Nat.two_pow_pos _
  have hk : T.moves[T.W * i + b]? = some (some e) := by
    rw [Array.getD_eq_getD_getElem?] at he
    cases h : T.moves[T.W * i + b]? with
    | none => rw [h] at he; cases he
    | some o => rw [h] at he; exact congrArg some he
  have hlt : T.W * i + b < T.moves.size := (Array.getElem?_eq_some_iff.1 hk).1
  have h := DfaPair.allBelow_spec hT.2 _ hlt
  unfold Tab.okAt at h
  rw [hk, show (T.W * i + b) / T.W = i by
    rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hb, Nat.add_zero], show (T.W * i + b) % T.W = b by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb], hx] at h
  simp only at h
  cases hy : T.nodes[e.node]? with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    simp only at h
    cases hr : inside δ T.K x b with
    | none => rw [hr] at h; cases h
    | some r => rw [hr] at h; exact ⟨y, rfl, entry_sound hr h⟩

omit [DecidableEq Q] in
theorem chain_left {K : Nat} {x : Node Q} {b o n : Nat}
    (h : ∀ L R : Tape, steps δ n (x.cfg K (app (near K true b) L) R) = some (x.cfg K L (app (near K false o) R))) (k : Nat) :
    ∀ L R : Tape, steps δ (k * n) (x.cfg K (rep k (near K true b) L) R) = some (x.cfg K L (rep k (near K false o) R)) := by
  induction k with
  | zero => intro L R; simp
  | succ k ih =>
    intro L R
    have h₂ := ih L (app (near K false o) R)
    rw [rep_app_comm] at h₂
    rw [show (k + 1) * n = n + k * n by rw [Nat.succ_mul, Nat.add_comm]]
    exact steps_seq δ (h (rep k (near K true b) L) R) h₂

omit [DecidableEq Q] in
theorem chain_right {K : Nat} {x : Node Q} {b o n : Nat}
    (h : ∀ L R : Tape, steps δ n (x.cfg K L (app (near K false b) R)) = some (x.cfg K (app (near K true o) L) R)) (k : Nat) :
    ∀ L R : Tape, steps δ (k * n) (x.cfg K L (rep k (near K false b) R)) = some (x.cfg K (rep k (near K true o) L) R) := by
  induction k with
  | zero => intro L R; simp
  | succ k ih =>
    intro L R
    have h₂ := ih (app (near K true o) L) R
    rw [rep_app_comm] at h₂
    rw [show (k + 1) * n = n + k * n by rw [Nat.succ_mul, Nat.add_comm]]
    exact steps_seq δ (h L (rep k (near K false b) R)) h₂

theorem blank_block (K : Nat) (left : Bool) : blank = app (near K left 0) blank := (near_zero K left 1).symm

theorem den_front (K : Nat) (left : Bool) (b k : Nat) (t : Stk) :
    (Stk.cons b (k + 1) t).den K left = app (near K left b) ((if k = 0 then t else .cons b k t).den K left) := by
  split
  · rename_i h; subst h; rfl
  · rfl

theorem den_push_one (K : Nat) (left : Bool) (b : Nat) (s : Stk) : (s.push b 1).den K left = app (near K left b) (s.den K left) :=
  Stk.den_push K left b 1 s

theorem move_sound {T : Tab Q} {q₀ : Q} (hT : T.ok δ q₀ = true) {s s' : St} (h : move T.W T.moves s = some s') {c : Cfg Q}
    (hc : s.Is T c) : ∃ m c', s'.n = s.n + m ∧ steps δ m c = some c' ∧ s'.Is T c' := by
  obtain ⟨i, left, l, r, n⟩ := s
  obtain ⟨x, hx, hl, rfl⟩ := hc
  simp only at hx hl
  subst hl
  unfold move at h
  simp only at h
  split at h
  · -- blank tape in front
    rename_i hf
    split at h
    · cases h
    rename_i e he
    obtain ⟨y, hy, hs⟩ := entry_at hT (b := 0) (Nat.two_pow_pos _) hx he
    cases hxl : x.left <;> simp only [hxl, ite_true, ite_false, Bool.false_eq_true] at h hf hs <;> subst hf
    · have h₁ := (hs (l.den T.K true) blank).2
      rw [← blank_block] at h₁
      have hp := (hs blank blank).1
      cases hyl : y.left <;> rw [hyl] at hp h₁ <;> simp only [hp] at h <;> cases h
      · exact ⟨e.n, _, rfl, h₁, y, hy, hyl, by simp only [den_push_one]; rfl⟩
      · exact ⟨e.n, _, rfl, h₁, y, hy, hyl, by simp only [den_push_one]; rfl⟩
    · have h₁ := (hs blank (r.den T.K false)).2
      rw [← blank_block] at h₁
      have hp := (hs blank blank).1
      cases hyl : y.left <;> rw [hyl] at hp h₁ <;> simp only [hp] at h <;> cases h
      · exact ⟨e.n, _, rfl, h₁, y, hy, hyl, by simp only [den_push_one]; rfl⟩
      · exact ⟨e.n, _, rfl, h₁, y, hy, hyl, by simp only [den_push_one]; rfl⟩
  · rename_i b k t hf
    split at h
    · cases h
    rename_i hb
    split at h
    · cases h
    rename_i e he
    obtain ⟨y, hy, hs⟩ := entry_at hT (b := b) (by omega) hx he
    have hp := (hs blank blank).1
    split at h
    · rename_i hpass
      split at h
      · -- the whole run
        rename_i hi
        have : y = x := by rw [hi, hx] at hy; exact (Option.some.inj hy).symm
        subst this
        cases hxl : y.left <;> simp only [hxl, ite_true, ite_false, Bool.false_eq_true] at h hf hs <;> subst hf <;> cases h
        · exact ⟨k * e.n, _, rfl, chain_right (fun L R => (hs L R).2) k _ _, y, hx, hxl, by simp only [Stk.den_push]⟩
        · exact ⟨k * e.n, _, rfl, chain_left (fun L R => (hs L R).2) k _ _, y, hx, hxl, by simp only [Stk.den_push]⟩
      · split at h
        · cases h
        rename_i k
        have hyl : y.left = x.left := by rw [hpass] at hp; exact (beq_iff_eq.1 hp.symm).symm
        cases hxl : x.left <;> rw [hxl] at hyl <;>
          simp only [hxl, hyl, ite_true, ite_false, Bool.false_eq_true] at h hf hs <;> subst hf <;> cases h
        · refine ⟨e.n, _, rfl, ?_, y, hy, hyl, rfl⟩
          simp only [den_push_one, den_front]; exact (hs _ _).2
        · refine ⟨e.n, _, rfl, ?_, y, hy, hyl, rfl⟩
          simp only [den_push_one, den_front]; exact (hs _ _).2
    · rename_i hpass
      split at h
      · cases h
      rename_i k
      cases hxl : x.left <;> cases hyl : y.left <;> rw [hxl, hyl] at hp <;> try exact absurd hp hpass
      all_goals
        simp only [hxl, hyl, ite_true, ite_false, Bool.false_eq_true] at h hf hs
        subst hf; cases h
        refine ⟨e.n, _, rfl, ?_, y, hy, hyl, rfl⟩
        simp only [den_push_one, den_front]; exact (hs _ _).2

theorem go_sound {T : Tab Q} {q₀ : Q} (hT : T.ok δ q₀ = true) (N : Nat) {c₀ : Cfg Q} :
    ∀ (f i : Nat) (left : Bool) (l r : Stk) (n : Nat) {c : Cfg Q}, steps δ n c₀ = some c → St.Is T ⟨i, left, l, r, n⟩ c →
      ∃ c', steps δ (go T.W T.moves N f i left l r n).n c₀ = some c' ∧ (go T.W T.moves N f i left l r n).Is T c'
  | 0, _, _, _, _, _, c, h, hc => ⟨c, h, hc⟩
  | f + 1, i, left, l, r, n, c, h, hc => by
    unfold go
    split
    · exact ⟨c, h, hc⟩
    · split
      · exact ⟨c, h, hc⟩
      · rename_i hs
        obtain ⟨m, c', hn, hm, hc'⟩ := move_sound hT hs hc
        simp only at hn
        exact go_sound hT N f _ _ _ _ _ (by rw [hn]; exact steps_seq δ h hm) hc'

/-- The start of the run. -/
theorem start_is {T : Tab Q} {q₀ : Q} (hT : T.ok δ q₀ = true) : St.Is T ⟨0, false, .nil, .nil, 0⟩ (blankCfg q₀) := by
  have h0 : T.nodes[0]? = some ⟨false, q₀, 0⟩ := by
    simp only [Tab.ok, Bool.and_eq_true, decide_eq_true_eq] at hT; exact hT.1
  exact ⟨_, h0, rfl, by show _ = (⟨app (near T.K true 0) blank, blank, q₀⟩ : Cfg Q); rw [← blank_block T.K]; rfl⟩

omit [DecidableEq Q] in
theorem enough {N n : Nat} (hN : N ≤ n) {c₀ c : Cfg Q} (h : steps δ n c₀ = some c) : ∃ c, steps δ N c₀ = some c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact steps_le δ h

/-- **If the check passes, the machine makes `N` steps from blank tape without halting.** -/
theorem run_ok {T : Tab Q} {q₀ : Q} {N fuel : Nat} (h : check δ T q₀ N fuel = true) :
    ∃ c, steps δ N (blankCfg q₀) = some c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, _⟩ := go_sound h.1 N fuel 0 false .nil .nil 0 (c₀ := blankCfg q₀) rfl (start_is h.1)
  exact enough h.2 hc

theorem farGo_sound {q₀ : Q} {N fuel : Nat} : ∀ (k : Nat) (T : Tab Q) (s : St) {c : Cfg Q}, T.ok δ q₀ = true →
    steps δ s.n (blankCfg q₀) = some c → s.Is T c → farGo δ q₀ N fuel k T s = true → ∃ c, steps δ N (blankCfg q₀) = some c
  | 0, _, _, _, _, _, _, h => by cases h
  | k + 1, T, s, c, hT, hs, hc, h => by
    obtain ⟨c', hs', hc'⟩ := go_sound hT N fuel s.node s.left s.l s.r s.n hs hc
    unfold farGo at h
    simp only at h
    split at h
    · rename_i hN; exact enough hN hs'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hT', hK⟩, hn⟩, h⟩ := h
      obtain ⟨x, hx, hl, he⟩ := hc'
      exact farGo_sound k _ _ hT' hs' ⟨x, hn.trans hx, hl, by rw [hK]; exact he⟩ h

/-- **The same for the check that fills in its table on the way.** -/
theorem far_ok {K : Nat} {q₀ : Q} {N fuel : Nat} (h : far δ K q₀ N fuel = true) : ∃ c, steps δ N (blankCfg q₀) = some c := by
  simp only [far, Bool.and_eq_true] at h
  exact farGo_sound _ _ _ h.1 rfl (start_is h.1) h.2

/-! ## Machines given as text -/

/-- The transition function of a machine in the usual notation, such as `1RB1LB_1LA0LC_---1LD_...`; state `A` is `0`. A transition to
no state is a halt. -/
def ofText (m : String) : Fin 6 → Bool → Option (Bool × Dir × Fin 6) :=
  let t := (m.toList.filter (· != '_')).toArray
  fun q b =>
    let i := 6 * q.val + if b then 3 else 0
    let s := (t.getD (i + 2) '-').toNat - 65
    if h : 'A' ≤ t.getD (i + 2) '-' ∧ s < 6 then
      some (t.getD i '0' == '1', if t.getD (i + 1) 'R' == 'R' then .R else .L, ⟨s, h.2⟩)
    else none

end TM.CarryRun
