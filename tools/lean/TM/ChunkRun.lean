import TM.CarryRun

/-!
# A checked run on chunks of 16 cells, looked up in one table

For tapes in which nothing repeats, where the other simulators here gain nothing.  The tape is cut into chunks of 16 cells, each kept
as a `UInt16`, on two stacks.  A table says, for every chunk, state and side of entry, what the head leaves behind, where and in which
state it comes out, and after how many steps.  The table is made by following the machine cell by cell on 16 cells (`walk`), so an
entry is right by construction (`entry_ok`); an entry for a halt inside the chunk, or for a stay of more than `fuel` steps, is empty,
and the run stops there.

`far_ok`: when `far` answers `true` the machine makes `N` steps from blank tape without halting.
-/

namespace TM
namespace Chunk

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The head at the cut between `L` and `R`, about to read the first cell of `R` (`d = false`) or of `L` (`d = true`). -/
def at' (d : Bool) (L R : Tape) (q : Q) : Cfg Q :=
  if d then ⟨tail L, cons (L 0) R, q⟩ else ⟨L, R, q⟩

/-- What a chunk does: the side the head leaves on (`true`: left), the cells left behind (in reading order), state and steps. -/
structure Out (Q : Type) where
  d : Bool
  w : List Bool
  q : Q
  n : Nat

/-- Follow the head inside a word: `l` the cells left of it (nearest first), `r` the cells from the head on. -/
def walk : Nat → List Bool → List Bool → Q → Nat → Option (Out Q)
  | 0, _, _, _, _ => none
  | _ + 1, l, [], q, n => some ⟨false, l.reverse, q, n⟩
  | f + 1, l, a :: r, q, n =>
    match δ q a with
    | none => none
    | some (b, .R, q') => walk f (b :: l) r q' (n + 1)
    | some (b, .L, q') =>
      match l with
      | [] => some ⟨true, b :: r, q', n + 1⟩
      | c :: l => walk f l (c :: b :: r) q' (n + 1)

/-- The configuration in which a chunk with the tapes `X` and `Y` around it is left. -/
def Out.cfg (o : Out Q) (X Y : Tape) : Cfg Q :=
  if o.d then at' true X (app o.w Y) o.q else at' false (app o.w.reverse X) Y o.q

theorem walk_ok (X Y : Tape) : ∀ (f : Nat) (l r : List Bool) (q : Q) (n : Nat) {o : Out Q}, walk δ f l r q n = some o →
    ∃ m, o.n = n + m ∧ steps δ m ⟨app l X, app r Y, q⟩ = some (o.cfg X Y) := by
  intro f
  induction f with
  | zero => intro l r q n o h; simp [walk] at h
  | succ f ih =>
    intro l r q n o h
    cases r with
    | nil =>
      simp only [walk, Option.some.injEq] at h
      subst h
      exact ⟨0, rfl, by simp [Out.cfg, at']⟩
    | cons a r =>
      simp only [walk] at h
      split at h
      · cases h
      · rename_i b q' e
        obtain ⟨m, h1, h2⟩ := ih _ _ _ _ h
        refine ⟨m + 1, by omega, ?_⟩
        rw [steps_succ_of_step δ m (c' := ⟨app (b :: l) X, app r Y, q'⟩) (by simp [step, e])]
        exact h2
      · rename_i b q' e
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨1, rfl, ?_⟩
          rw [show (1 : Nat) = 0 + 1 from rfl,
            steps_succ_of_step δ 0 (c' := ⟨tail X, cons (X 0) (app (b :: r) Y), q'⟩) (by simp [step, e])]
          simp [Out.cfg, at']
        · rename_i c l
          obtain ⟨m, h1, h2⟩ := ih _ _ _ _ h
          refine ⟨m + 1, by omega, ?_⟩
          rw [steps_succ_of_step δ m (c' := ⟨app l X, app (c :: b :: r) Y, q'⟩) (by simp [step, e])]
          exact h2

/-! ## Chunks as numbers -/

/-- The 16 cells of a number, highest bit first. -/
def cells (w : UInt16) : List Bool := (List.range 16).map fun i => w.toNat.testBit (15 - i)

/-- The number of a list of cells. -/
def num (l : List Bool) : UInt16 := (l.foldl (fun (n : Nat) (b : Bool) => 2 * n + b.toNat) 0).toUInt16

/-- A packed table entry: 2^31 is set for an entry, then the side, 3 bits of state and the chunk. -/
def pack (d : Bool) (q : Nat) (w : UInt16) : UInt32 := 2147483648 + (if d then 524288 else 0) + q.toUInt32 * 65536 + w.toUInt32

def sideOf (e : UInt32) : Bool := e &&& 524288 != 0
def stOf (e : UInt32) : UInt32 := (e >>> 16) &&& 7
def wordOf (e : UInt32) : UInt16 := e.toUInt16

/-! ## The table -/

/-- Enter a chunk from the right (`d = true`) or from the left. -/
def enter (fuel : Nat) (d : Bool) (q : Q) (w : List Bool) : Option (Out Q) :=
  if d then
    match w.reverse with
    | [] => none
    | c :: l => walk δ fuel l [c] q 0
  else walk δ fuel [] w q 0

theorem enter_ok (X Y : Tape) {fuel : Nat} {d : Bool} {q : Q} {w : List Bool} {o : Out Q} (h : enter δ fuel d q w = some o) :
    steps δ o.n (if d then at' true (app w.reverse X) Y q else at' false X (app w Y) q) = some (o.cfg X Y) := by
  unfold enter at h
  split at h
  · rename_i hd
    split at h
    · cases h
    · rename_i c l e
      obtain ⟨m, h1, h2⟩ := walk_ok δ X Y _ _ _ _ _ h
      rw [h1, Nat.zero_add, ite_eq_left hd, e]
      exact h2
  · rename_i hd
    obtain ⟨m, h1, h2⟩ := walk_ok δ X Y _ _ _ _ _ h
    rw [h1, Nat.zero_add, ite_eq_right hd]
    exact h2

variable (δ : Fin 6 → Bool → Option (Bool × Dir × Fin 6))

/-- One entry: the packed result and its number of steps, 0 if there is none (or the packing fails, which is checked here). -/
def entry (fuel : Nat) (d : Bool) (q : Nat) (w : UInt16) : UInt32 × UInt32 :=
  if h : q < 6 then
    match enter δ fuel d ⟨q, h⟩ (cells w) with
    | none => (0, 0)
    | some o =>
      let e := pack o.d o.q.val (num o.w)
      if sideOf e = o.d ∧ (stOf e).toNat = o.q.val ∧ cells (wordOf e) = o.w ∧ o.n.toUInt32.toNat = o.n then (e, o.n.toUInt32) else (0, 0)
  else (0, 0)

theorem entry_ok {fuel : Nat} {d : Bool} {q : Nat} {w : UInt16} (h : (entry δ fuel d q w).2 ≠ 0) (X Y : Tape) :
    ∃ (hq : q < 6) (q' : Fin 6), (stOf (entry δ fuel d q w).1).toNat = q'.val ∧
      steps δ (entry δ fuel d q w).2.toNat
        (if d then at' true (app (cells w).reverse X) Y ⟨q, hq⟩ else at' false X (app (cells w) Y) ⟨q, hq⟩) =
      some (if sideOf (entry δ fuel d q w).1 then at' true X (app (cells (wordOf (entry δ fuel d q w).1)) Y) q'
        else at' false (app (cells (wordOf (entry δ fuel d q w).1)).reverse X) Y q') := by
  unfold entry at h ⊢
  split
  · rename_i hq
    rw [dite_eq_left hq] at h
    split
    · rename_i e; simp [e] at h
    · rename_i o e
      simp only [e] at h
      dsimp only
      split
      · rename_i c
        obtain ⟨c1, c2, c3, c4⟩ := c
        refine ⟨hq, o.q, c2, ?_⟩
        dsimp only
        rw [c1, c3, c4]
        exact enter_ok δ X Y e
      · rename_i c
        rw [ite_eq_right c] at h
        exact absurd rfl h
  · rename_i hq
    rw [dite_eq_right hq] at h
    exact absurd rfl h

/-- The entry for a place in the table. -/
def entryAt (fuel i : Nat) : UInt32 × UInt32 := entry δ fuel (i / 65536 % 2 == 1) (i / 131072) (i % 65536).toUInt16

/-- Both numbers of an entry in one: a small number is kept in the array itself, so a look at the table is one read. -/
def both (p : UInt32 × UInt32) : Nat := p.2.toNat * 4294967296 + p.1.toNat

def outOf (v : Nat) : UInt32 := v.toUInt64.toUInt32
def timeOf (v : Nat) : UInt32 := (v.toUInt64 >>> 32).toUInt32

theorem outOf_both (p : UInt32 × UInt32) : outOf (both p) = p.1 := by
  apply UInt32.toNat_inj.mp
  have h1 := p.1.toNat_lt
  simp [outOf, both]

theorem timeOf_both (p : UInt32 × UInt32) : timeOf (both p) = p.2 := by
  apply UInt32.toNat_inj.mp
  have h1 := p.1.toNat_lt
  have h2 := p.2.toNat_lt
  simp [timeOf, both, Nat.shiftRight_eq_div_pow]
  omega

def table (fuel : Nat) : Array Nat := Array.ofFn (n := 786432) fun i => both (entryAt δ fuel i.val)

theorem table_get {fuel i : Nat} (h : timeOf ((table δ fuel).getD i 0) ≠ 0) :
    timeOf ((table δ fuel).getD i 0) = (entryAt δ fuel i).2 ∧ outOf ((table δ fuel).getD i 0) = (entryAt δ fuel i).1 := by
  by_cases hi : i < 786432
  · have e : (table δ fuel).getD i 0 = both (entryAt δ fuel i) := by simp [table, Array.getD, hi]
    rw [e]
    exact ⟨timeOf_both _, outOf_both _⟩
  · exact absurd (by simp [table, Array.getD, hi, timeOf]) h

/-! ## The run -/

/-- The tape right of the cut: the last chunk of the array is the nearest. -/
def tapeR : List UInt16 → Tape
  | [] => blank
  | w :: a => app (cells w) (tapeR a)

def tapeL : List UInt16 → Tape
  | [] => blank
  | w :: a => app (cells w).reverse (tapeL a)

def top (a : Array UInt16) : UInt16 := a.back?.getD 0

theorem blank16 : app (cells 0) blank = blank ∧ app (cells 0).reverse blank = blank := by
  have e : cells 0 = List.replicate 16 false := by decide
  rw [e]
  have h : ∀ n, app (List.replicate n false) blank = blank := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]
  exact ⟨h 16, by rw [List.reverse_replicate]; exact h 16⟩

theorem rev_eq (a : Array UInt16) : a.toList.reverse = [] ∧ a.pop.toList.reverse = [] ∧ top a = 0 ∨
    a.toList.reverse = top a :: a.pop.toList.reverse := by
  obtain ⟨l⟩ := a
  rcases List.eq_nil_or_concat l with h | ⟨m, x, h⟩
  · subst h; left; simp [top]
  · subst h; right; simp [top]

theorem tapeR_top (a : Array UInt16) : tapeR a.toList.reverse = app (cells (top a)) (tapeR a.pop.toList.reverse) := by
  rcases rev_eq a with ⟨h1, h2, h3⟩ | h
  · rw [h1, h2, h3]; exact blank16.1.symm
  · rw [h]; rfl

theorem tapeL_top (a : Array UInt16) : tapeL a.toList.reverse = app (cells (top a)).reverse (tapeL a.pop.toList.reverse) := by
  rcases rev_eq a with ⟨h1, h2, h3⟩ | h
  · rw [h1, h2, h3]; exact blank16.2.symm
  · rw [h]; rfl

/-- The run from chunk to chunk; the answer is the number of machine steps covered. -/
def go (T : Array Nat) (N : Nat) : Nat → Bool → Array UInt16 → Array UInt16 → UInt32 → Nat → Nat
  | 0, _, _, _, _, n => n
  | f + 1, true, L, R, s, n =>
    if N ≤ n then n else
    let i := s.toNat * 131072 + 65536 + (top L).toNat
    let v := T.getD i 0
    let k := timeOf v
    if k = 0 then n else
    let e := outOf v
    if sideOf e then go T N f true L.pop (R.push (wordOf e)) (stOf e) (n + k.toNat)
    else go T N f false (L.pop.push (wordOf e)) R (stOf e) (n + k.toNat)
  | f + 1, false, L, R, s, n =>
    if N ≤ n then n else
    let i := s.toNat * 131072 + (top R).toNat
    let v := T.getD i 0
    let k := timeOf v
    if k = 0 then n else
    let e := outOf v
    if sideOf e then go T N f true L (R.pop.push (wordOf e)) (stOf e) (n + k.toNat)
    else go T N f false (L.push (wordOf e)) R.pop (stOf e) (n + k.toNat)

theorem at_true (s : Nat) (w : UInt16) (fuel : Nat) :
    entryAt δ fuel (s * 131072 + 65536 + w.toNat) = entry δ fuel true s w := by
  have := w.toNat_lt
  unfold entryAt
  rw [show (s * 131072 + 65536 + w.toNat) / 65536 % 2 = 1 by omega, show (s * 131072 + 65536 + w.toNat) / 131072 = s by omega,
    show (s * 131072 + 65536 + w.toNat) % 65536 = w.toNat by omega]
  simp

theorem at_false (s : Nat) (w : UInt16) (fuel : Nat) :
    entryAt δ fuel (s * 131072 + w.toNat) = entry δ fuel false s w := by
  have := w.toNat_lt
  unfold entryAt
  rw [show (s * 131072 + w.toNat) / 65536 % 2 = 0 by omega, show (s * 131072 + w.toNat) / 131072 = s by omega,
    show (s * 131072 + w.toNat) % 65536 = w.toNat by omega]
  simp

theorem go_ok {c₀ : Cfg (Fin 6)} (fuel N : Nat) : ∀ (f : Nat) (d : Bool) (L R : Array UInt16) (s : UInt32) (n : Nat) (q : Fin 6),
    s.toNat = q.val → steps δ n c₀ = some (at' d (tapeL L.toList.reverse) (tapeR R.toList.reverse) q) →
    ∃ c, steps δ (go (table δ fuel) N f d L R s n) c₀ = some c := by
  intro f
  induction f with
  | zero => intro d L R s n q _ h; exact ⟨_, h⟩
  | succ f ih =>
    intro d L R s n q hs h
    cases d with
    | true =>
      unfold go
      split
      · exact ⟨_, h⟩
      dsimp only
      split
      · exact ⟨_, h⟩
      rename_i hk
      obtain ⟨e2, e1⟩ := table_get δ hk
      rw [e2] at hk
      rw [e2, e1]
      rw [at_true] at hk ⊢
      obtain ⟨hq, q', h1, h2⟩ := entry_ok δ hk (tapeL L.pop.toList.reverse) (tapeR R.toList.reverse)
      have hqq : (⟨s.toNat, hq⟩ : Fin 6) = q := Fin.ext hs
      rw [ite_eq_left rfl, ← tapeL_top, hqq] at h2
      have h3 := steps_seq δ h h2
      split
      · rename_i hd
        rw [ite_eq_left hd] at h3
        exact ih true _ _ _ _ q' h1 (by simpa [tapeR] using h3)
      · rename_i hd
        rw [ite_eq_right hd] at h3
        exact ih false _ _ _ _ q' h1 (by simpa [tapeL] using h3)
    | false =>
      unfold go
      split
      · exact ⟨_, h⟩
      dsimp only
      split
      · exact ⟨_, h⟩
      rename_i hk
      obtain ⟨e2, e1⟩ := table_get δ hk
      rw [e2] at hk
      rw [e2, e1]
      rw [at_false] at hk ⊢
      obtain ⟨hq, q', h1, h2⟩ := entry_ok δ hk (tapeL L.toList.reverse) (tapeR R.pop.toList.reverse)
      have hqq : (⟨s.toNat, hq⟩ : Fin 6) = q := Fin.ext hs
      rw [ite_eq_right (by decide), ← tapeR_top, hqq] at h2
      have h3 := steps_seq δ h h2
      split
      · rename_i hd
        rw [ite_eq_left hd] at h3
        exact ih true _ _ _ _ q' h1 (by simpa [tapeR] using h3)
      · rename_i hd
        rw [ite_eq_right hd] at h3
        exact ih false _ _ _ _ q' h1 (by simpa [tapeL] using h3)

/-- The steps covered from blank tape in state A, stopping at `N`. -/
def reach (N : Nat) : Nat := go (table δ 5000) N N false #[] #[] 0 0

theorem reach_ok {N : Nat} (h : N ≤ reach δ N) : ∃ c, steps δ N (blankCfg 0) = some c := by
  obtain ⟨c, hc⟩ := go_ok δ (c₀ := blankCfg 0) 5000 N N false #[] #[] 0 0 0 rfl rfl
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
  unfold reach at hb
  rw [hb] at hc
  exact steps_le δ hc

end Chunk
end TM
