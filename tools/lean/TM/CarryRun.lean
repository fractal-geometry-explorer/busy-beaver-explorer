import TM.MacroRun
import TM.DfaPair

/-!
# A fast checked run on blocks of 8 cells, with one block carried behind the head

The tape is two stacks of runs of equal blocks. The head stands at an edge between two blocks and takes the block behind it along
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
def bl (b : Nat) : List Bool := (List.range 8).map b.testBit

/-- The block with these cells. -/
def num : List Bool → Nat
  | [] => 0
  | a :: w => a.toNat + 2 * num w

/-- The cells of a block nearest to the head first, for a block on the left (`true`) or on the right of it. -/
def near (left : Bool) (b : Nat) : List Bool := if left then (bl b).reverse else bl b

inductive Stk where
  | nil
  | cons (b n : Nat) (s : Stk)
  deriving Inhabited

def Stk.den (left : Bool) : Stk → Tape
  | .nil => blank
  | .cons b n s => rep n (near left b) (s.den left)

@[inline] def Stk.push (b n : Nat) : Stk → Stk
  | .nil => if b = 0 then .nil else .cons b n .nil
  | .cons b' n' s => if b' = b then .cons b (n + n') s else .cons b n (.cons b' n' s)

theorem near_zero (left : Bool) (n : Nat) : rep n (near left 0) blank = blank :=
  rep_allzero_blank n _ (by cases left <;> decide)

theorem Stk.den_push (left : Bool) (b n : Nat) (s : Stk) : (s.push b n).den left = rep n (near left b) (s.den left) := by
  cases s with
  | nil =>
    simp only [Stk.push]; split
    · rename_i h; subst h; exact (near_zero left n).symm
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
def inside (x : Node Q) (b : Nat) : Option (LR Q) :=
  if x.left then
    match near true b with
    | [] => none
    | a :: l => lrun δ FUEL 0 l (a :: near false x.carry) x.q
  else lrun δ FUEL 0 (near true x.carry) (near false b) x.q

/-- What an entry claims. -/
def Entry.fits (x y : Node Q) (e : Entry) : LR Q → Bool
  | .exR n l q => !y.left && (e.pass == !x.left) && decide (n = e.n) && decide (q = y.q) &&
      decide (l = near true y.carry ++ near true e.out)
  | .exL n r q => y.left && (e.pass == x.left) && decide (n = e.n) && decide (q = y.q) &&
      decide (r = near false y.carry ++ near false e.out)
  | .halt => false

structure Tab (Q : Type) where
  nodes : Array (Node Q)
  /-- The move of node `i` on block `b` at `256 i + b`. -/
  moves : Array (Option Entry)

def Tab.okAt (T : Tab Q) (k : Nat) : Bool :=
  match T.moves[k]? with
  | some (some e) =>
    match T.nodes[k / 256]?, T.nodes[e.node]? with
    | some x, some y =>
      match inside δ x (k % 256) with
      | some r => e.fits x y r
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
      let row := (List.range 256).foldl (fun (p : Array (Node Q) × Array (Option Entry)) b =>
        let add := fun (left : Bool) (n : Nat) (w : List Bool) (q : Q) =>
          let v := fun (u : List Bool) => num (if left then u else u.reverse)
          let y : Node Q := ⟨left, q, v (w.take 8)⟩
          let j := p.1.findIdx (fun z => decide (z = y))
          (if j < p.1.size then p.1 else p.1.push y, p.2.set! b (some ⟨left == x.left, v (w.drop 8), j, n⟩))
        match inside δ x b with
        | some (.exR n l q) => add false n l q
        | some (.exL n r q) => add true n r q
        | _ => p) (T.nodes, Array.replicate 256 none)
      Tab.build fuel (i + 1) ⟨row.1, T.moves ++ row.2⟩

def Tab.make (q₀ : Q) : Tab Q := Tab.build δ 100000 0 ⟨#[⟨false, q₀, 0⟩], #[]⟩

/-! ## The run -/

/-- The node, the two stacks, the steps so far. -/
structure St where
  node : Nat
  left : Bool
  l : Stk
  r : Stk
  n : Nat

/-- The configuration of a node between the tapes `L` and `R`. -/
def Node.cfg (x : Node Q) (L R : Tape) : Cfg Q :=
  if x.left then lcfg L (app (near false x.carry) R) x.q else ⟨app (near true x.carry) L, R, x.q⟩

def St.Is (T : Tab Q) (s : St) (c : Cfg Q) : Prop :=
  ∃ x, T.nodes[s.node]? = some x ∧ x.left = s.left ∧ c = x.cfg (s.l.den true) (s.r.den false)

/-- One move; `none` if the table has none. -/
@[inline] def move (moves : Array (Option Entry)) (s : St) : Option St :=
  match s with
  | ⟨i, left, l, r, n⟩ =>
    match (if left then l else r) with
    | .nil =>
      match moves.getD (256 * i) none with
      | none => none
      | some e =>
        if e.pass then
          if left then some ⟨e.node, true, .nil, r.push e.out 1, n + e.n⟩ else some ⟨e.node, false, l.push e.out 1, .nil, n + e.n⟩
        else if left then some ⟨e.node, false, Stk.nil.push e.out 1, r, n + e.n⟩
        else some ⟨e.node, true, l, Stk.nil.push e.out 1, n + e.n⟩
    | .cons b k t =>
      if 256 ≤ b then none else
      match moves.getD (256 * i + b) none with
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
def go (moves : Array (Option Entry)) (N : Nat) : Nat → Nat → Bool → Stk → Stk → Nat → St
  | 0, i, left, l, r, n => ⟨i, left, l, r, n⟩
  | f + 1, i, left, l, r, n =>
    if N ≤ n then ⟨i, left, l, r, n⟩ else
      match move moves ⟨i, left, l, r, n⟩ with
      | none => ⟨i, left, l, r, n⟩
      | some ⟨i, left, l, r, n⟩ => go moves N f i left l r n

def run (moves : Array (Option Entry)) (N fuel : Nat) (s : St) : St := go moves N fuel s.node s.left s.l s.r s.n

/-- The whole check: the table is right and the run reaches `N` steps. -/
def check (T : Tab Q) (q₀ : Q) (N fuel : Nat) : Bool :=
  T.ok δ q₀ && decide (N ≤ (run T.moves N fuel ⟨0, false, .nil, .nil, 0⟩).n)

/-! ## Soundness -/

variable {δ}

theorem near_cons (b : Nat) : ∃ a l, near true b = a :: l := by
  have h : (near true b).length = 8 := by simp [near, bl]
  cases e : near true b with
  | nil => rw [e] at h; cases h
  | cons a l => exact ⟨a, l, rfl⟩

omit [DecidableEq Q] in
theorem inside_eq (x : Node Q) (b : Nat) : ∃ l₀ r₀, inside δ x b = lrun δ FUEL 0 l₀ r₀ x.q ∧ ∀ L R : Tape,
    (if x.left then x.cfg (app (near true b) L) R else x.cfg L (app (near false b) R)) = ⟨app l₀ L, app r₀ R, x.q⟩ := by
  obtain ⟨a, l, e⟩ := near_cons b
  cases hx : x.left with
  | true => exact ⟨l, a :: near false x.carry, by simp only [inside, hx, ite_true, e], fun L R => by simp only [Node.cfg, hx, ite_true, e]; rfl⟩
  | false => exact ⟨near true x.carry, near false b, by simp [inside, hx], fun L R => by simp [Node.cfg, hx]⟩

/-- An entry is a run of the machine, for all tapes on both sides. -/
theorem entry_sound {x y : Node Q} {b : Nat} {e : Entry} {r : LR Q} (h : inside δ x b = some r) (hf : e.fits x y r = true)
    (L R : Tape) : e.pass = (x.left == y.left) ∧
      steps δ e.n (if x.left then x.cfg (app (near true b) L) R else x.cfg L (app (near false b) R)) =
        some (if y.left then y.cfg L (app (near false e.out) R) else y.cfg (app (near true e.out) L) R) := by
  obtain ⟨l₀, r₀, hin, start⟩ := inside_eq (δ := δ) x b
  have key := lrun_sound δ _ _ _ _ _ _ (hin ▸ h)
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

theorem entry_at {T : Tab Q} {q₀ : Q} (hT : T.ok δ q₀ = true) {i b : Nat} (hb : b < 256) {x : Node Q}
    (hx : T.nodes[i]? = some x) {e : Entry} (he : T.moves.getD (256 * i + b) none = some e) :
    ∃ y, T.nodes[e.node]? = some y ∧ ∀ L R : Tape, e.pass = (x.left == y.left) ∧
      steps δ e.n (if x.left then x.cfg (app (near true b) L) R else x.cfg L (app (near false b) R)) =
        some (if y.left then y.cfg L (app (near false e.out) R) else y.cfg (app (near true e.out) L) R) := by
  simp only [Tab.ok, Bool.and_eq_true] at hT
  have hk : T.moves[256 * i + b]? = some (some e) := by
    rw [Array.getD_eq_getD_getElem?] at he
    cases h : T.moves[256 * i + b]? with
    | none => rw [h] at he; cases he
    | some o => rw [h] at he; exact congrArg some he
  have hlt : 256 * i + b < T.moves.size := (Array.getElem?_eq_some_iff.1 hk).1
  have h := DfaPair.allBelow_spec hT.2 _ hlt
  unfold Tab.okAt at h
  rw [hk, show (256 * i + b) / 256 = i by omega, show (256 * i + b) % 256 = b by omega, hx] at h
  simp only at h
  cases hy : T.nodes[e.node]? with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    simp only at h
    cases hr : inside δ x b with
    | none => rw [hr] at h; cases h
    | some r => rw [hr] at h; exact ⟨y, rfl, entry_sound hr h⟩

omit [DecidableEq Q] in
theorem chain_left {x : Node Q} {b o n : Nat}
    (h : ∀ L R : Tape, steps δ n (x.cfg (app (near true b) L) R) = some (x.cfg L (app (near false o) R))) (k : Nat) :
    ∀ L R : Tape, steps δ (k * n) (x.cfg (rep k (near true b) L) R) = some (x.cfg L (rep k (near false o) R)) := by
  induction k with
  | zero => intro L R; simp
  | succ k ih =>
    intro L R
    have h₂ := ih L (app (near false o) R)
    rw [rep_app_comm] at h₂
    rw [show (k + 1) * n = n + k * n by rw [Nat.succ_mul, Nat.add_comm]]
    exact steps_seq δ (h (rep k (near true b) L) R) h₂

omit [DecidableEq Q] in
theorem chain_right {x : Node Q} {b o n : Nat}
    (h : ∀ L R : Tape, steps δ n (x.cfg L (app (near false b) R)) = some (x.cfg (app (near true o) L) R)) (k : Nat) :
    ∀ L R : Tape, steps δ (k * n) (x.cfg L (rep k (near false b) R)) = some (x.cfg (rep k (near true o) L) R) := by
  induction k with
  | zero => intro L R; simp
  | succ k ih =>
    intro L R
    have h₂ := ih (app (near true o) L) R
    rw [rep_app_comm] at h₂
    rw [show (k + 1) * n = n + k * n by rw [Nat.succ_mul, Nat.add_comm]]
    exact steps_seq δ (h L (rep k (near false b) R)) h₂

theorem blank_block (left : Bool) : blank = app (near left 0) blank := (near_zero left 1).symm

theorem den_front (left : Bool) (b k : Nat) (t : Stk) :
    (Stk.cons b (k + 1) t).den left = app (near left b) ((if k = 0 then t else .cons b k t).den left) := by
  split
  · rename_i h; subst h; rfl
  · rfl

theorem den_push_one (left : Bool) (b : Nat) (s : Stk) : (s.push b 1).den left = app (near left b) (s.den left) :=
  Stk.den_push left b 1 s

theorem move_sound {T : Tab Q} {q₀ : Q} (hT : T.ok δ q₀ = true) {s s' : St} (h : move T.moves s = some s') {c : Cfg Q}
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
    obtain ⟨y, hy, hs⟩ := entry_at hT (b := 0) (by decide) hx he
    cases hxl : x.left <;> simp only [hxl, ite_true, ite_false, Bool.false_eq_true] at h hf hs <;> subst hf
    · have h₁ := (hs (l.den true) blank).2
      rw [← blank_block] at h₁
      have hp := (hs blank blank).1
      cases hyl : y.left <;> rw [hyl] at hp h₁ <;> simp only [hp] at h <;> cases h
      · exact ⟨e.n, _, rfl, h₁, y, hy, hyl, by simp only [den_push_one]; rfl⟩
      · exact ⟨e.n, _, rfl, h₁, y, hy, hyl, by simp only [den_push_one]; rfl⟩
    · have h₁ := (hs blank (r.den false)).2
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
      ∃ c', steps δ (go T.moves N f i left l r n).n c₀ = some c'
  | 0, _, _, _, _, _, c, h, _ => ⟨c, h⟩
  | f + 1, i, left, l, r, n, c, h, hc => by
    unfold go
    split
    · exact ⟨c, h⟩
    · split
      · exact ⟨c, h⟩
      · rename_i hs
        obtain ⟨m, c', hn, hm, hc'⟩ := move_sound hT hs hc
        simp only at hn
        exact go_sound hT N f _ _ _ _ _ (by rw [hn]; exact steps_seq δ h hm) hc'

/-- **If the check passes, the machine makes `N` steps from blank tape without halting.** -/
theorem run_ok {T : Tab Q} {q₀ : Q} {N fuel : Nat} (h : check δ T q₀ N fuel = true) :
    ∃ c, steps δ N (blankCfg q₀) = some c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, hN⟩ := h
  have h0 : T.nodes[0]? = some ⟨false, q₀, 0⟩ := by
    simp only [Tab.ok, Bool.and_eq_true, decide_eq_true_eq] at hT; exact hT.1
  obtain ⟨c, hc⟩ := go_sound hT N fuel 0 false .nil .nil 0 (c₀ := blankCfg q₀) (c := blankCfg q₀) rfl
    ⟨_, h0, rfl, by show _ = (⟨app (near true 0) blank, blank, q₀⟩ : Cfg Q); rw [← blank_block]; rfl⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN
  rw [show (go T.moves N fuel 0 false .nil .nil 0).n = N + m from hm] at hc
  exact steps_le δ hc

end TM.CarryRun
