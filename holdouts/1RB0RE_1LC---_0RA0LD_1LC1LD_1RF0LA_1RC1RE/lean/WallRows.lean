import TM
namespace TM.WallRows

/-- The states of the table. -/
inductive S where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE`. -/
def tr : S → Bool → Option (Bool × Dir × S)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => none
  | .C, false => some (false, .R, .A)
  | .C, true => some (false, .L, .D)
  | .D, false => some (true, .L, .C)
  | .D, true => some (true, .L, .D)
  | .E, false => some (true, .R, .F)
  | .E, true => some (false, .L, .A)
  | .F, false => some (true, .R, .C)
  | .F, true => some (true, .R, .E)

abbrev W := List Bool

/-- A background block. -/
def Dw : W := [true, true, true, false]

/-- `n` background blocks. -/
def repL : Nat → W
  | 0 => []
  | n + 1 => Dw ++ repL n

theorem app_repL (n : Nat) (X : Tape) : app (repL n) X = rep n Dw X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repL, ← app_app, ih]; rfl

theorem repL_length (n : Nat) : (repL n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repL, ih, Dw]; omega

theorem repL_comm (n : Nat) : Dw ++ repL n = repL n ++ Dw := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repL, List.append_assoc, ← ih]

theorem repL_add (a b : Nat) : repL (a + b) = repL a ++ repL b := by
  induction a with
  | zero => simp [repL]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, repL, ih, repL, List.append_assoc]

theorem app_append (v w : W) (X : Tape) : app (v ++ w) X = app v (app w X) := (app_app v w X).symm

/-! ## The machine on a piece of tape -/

/-- How a run on a piece of tape ends: at its goal, or by leaving the piece. -/
inductive Out where
  | done (l r : W) (n : Nat)
  | left | right | bad

def isF : S → Bool | .F => true | _ => false
def isD : S → Bool | .D => true | _ => false
def allF : W → Bool | [] => true | a :: w => !a && allF w

/-- Goals: `rF` past the right end in F; `lD` on the first cell, a 0, in D; `gF` a sweep start, in F one cell right of
the leftmost 1. -/
inductive Goal where | rF | lD | gF

def hit (g : Goal) (l r : W) (q : S) : Bool :=
  match g with
  | .rF => r.isEmpty && isF q
  | .lD => l.isEmpty && isD q && (match r with | false :: _ => true | _ => false)
  | .gF => isF q && (match l with | true :: l => allF l | _ => false)

/-- One step on a piece of tape. -/
inductive Nx where
  | to (l r : W) (q : S)
  | left | right | bad

/-- `lb`, `rb`: the tape beyond the piece is blank on that side. -/
@[inline] def next (lb rb : Bool) (l r : W) (q : S) : Nx :=
  match r with
  | [] => if rb then go false [] else .right
  | a :: r => go a r
where
  @[inline] go (a : Bool) (r : W) : Nx :=
    match tr q a with
    | none => .bad
    | some (w, .R, q') => .to (w :: l) r q'
    | some (w, .L, q') =>
      match l with
      | b :: l => .to l (b :: w :: r) q'
      | [] => if lb then .to [] (false :: w :: r) q' else .left

/-- The run. -/
def run (g : Goal) (lb rb : Bool) : Nat → W → W → S → Nat → Out
  | 0, _, _, _, _ => .bad
  | k + 1, l, r, q, n =>
    match next lb rb l r q with
    | .to l r q => if hit g l r q then .done l r (n + 1) else run g lb rb k l r q (n + 1)
    | .left => .left
    | .right => .right
    | .bad => .bad

/-- What a finished run says. -/
def RunOk (g : Goal) (l r : W) (q : S) (l' r' : W) (n m : Nat) (L R : Tape) : Prop :=
  ∃ j q', m = n + j ∧ hit g l' r' q' = true ∧ steps tr j ⟨app l L, app r R, q⟩ = some ⟨app l' L, app r' R, q'⟩

theorem RunOk.step {g : Goal} {l r l1 r1 l' r' : W} {q q1 : S} {n m : Nat} {L R : Tape}
    (h : TM.step tr ⟨app l L, app r R, q⟩ = some ⟨app l1 L, app r1 R, q1⟩) (h2 : RunOk g l1 r1 q1 l' r' (n + 1) m L R) :
    RunOk g l r q l' r' n m L R := by
  obtain ⟨j, q', e, hh, hs⟩ := h2
  exact ⟨j + 1, q', by omega, hh, by rw [steps_succ_of_step tr j h]; exact hs⟩

theorem RunOk.here {g : Goal} {l r l1 r1 : W} {q q1 : S} {n : Nat} {L R : Tape}
    (h : TM.step tr ⟨app l L, app r R, q⟩ = some ⟨app l1 L, app r1 R, q1⟩) (h2 : hit g l1 r1 q1 = true) :
    RunOk g l r q l1 r1 n (n + 1) L R :=
  RunOk.step h ⟨0, q1, by omega, h2, rfl⟩

theorem next_go {lb : Bool} {L R : Tape} (hL : lb = true → L = blank) {l l' r' : W} {q q' : S} {a : Bool} {r : W}
    (h : next.go lb l q a r = .to l' r' q') :
    TM.step tr ⟨app l L, app (a :: r) R, q⟩ = some ⟨app l' L, app r' R, q'⟩ := by
  unfold next.go at h
  split at h
  · cases h
  · rename_i ht; cases h; simp [TM.step, ht]
  · rename_i ht
    split at h
    · cases h; simp [TM.step, ht]
    · split at h
      · rename_i hb
        cases h
        rw [hL hb]
        simp [TM.step, ht, tail_blank, blank]
      · cases h

theorem next_ok {lb rb : Bool} {L R : Tape} (hL : lb = true → L = blank) (hR : rb = true → R = blank) {l r l' r' : W} {q q' : S}
    (h : next lb rb l r q = .to l' r' q') :
    TM.step tr ⟨app l L, app r R, q⟩ = some ⟨app l' L, app r' R, q'⟩ := by
  unfold next at h
  split at h
  · split at h
    · rename_i hb
      have e : app [false] R = app [] R := by rw [hR hb]; exact cons_false_blank
      rw [← e]; exact next_go hL h
    · cases h
  · exact next_go hL h

theorem run_ok {g : Goal} {lb rb : Bool} {L R : Tape} (hL : lb = true → L = blank) (hR : rb = true → R = blank) :
    ∀ (k : Nat) (l r : W) (q : S) (n : Nat) (l' r' : W) (m : Nat),
      run g lb rb k l r q n = .done l' r' m → RunOk g l r q l' r' n m L R
  | 0, l, r, q, n, l', r', m, h => by unfold run at h; cases h
  | k + 1, l, r, q, n, l', r', m, h => by
    have ih := run_ok (g := g) hL hR k
    unfold run at h
    split at h
    · rename_i hn
      split at h
      · rename_i hh; cases h; exact .here (next_ok hL hR hn) hh
      · exact .step (next_ok hL hR hn) (ih _ _ _ _ _ _ _ h)
    · cases h
    · cases h
    · cases h

theorem hit_rF {l r : W} {q : S} (h : hit .rF l r q = true) : r = [] ∧ q = .F := by
  cases r <;> cases q <;> simp_all [hit, isF]

theorem hit_lD {l r : W} {q : S} (h : hit .lD l r q = true) : l = [] ∧ q = .D ∧ ∃ y, r = false :: y := by
  cases l <;> cases q <;> simp_all [hit, isD]
  cases r with
  | nil => simp at h
  | cons a r => cases a <;> simp_all

theorem app_allF : ∀ {w : W}, allF w = true → app w blank = blank
  | [], _ => rfl
  | a :: w, h => by
    simp [allF] at h
    obtain ⟨rfl, h⟩ := h
    show cons false (app w blank) = blank
    rw [app_allF h, cons_false_blank]

/-- The left side at a sweep start: one 1, then blank. -/
def G0 : Tape := cons true blank

theorem hit_gF {l r : W} {q : S} (h : hit .gF l r q = true) : app l blank = G0 ∧ q = .F := by
  cases l with
  | nil => simp [hit] at h
  | cons a l =>
    cases a <;> cases q <;> simp_all [hit, isF]
    show cons true (app l blank) = G0
    rw [app_allF h]; rfl

/-! ## One cycle of a word -/

/-- At least `n` steps lead from `c` to `c'`. -/
def Go (n : Nat) (c c' : Cfg S) : Prop := ∃ m, n ≤ m ∧ steps tr m c = some c'

theorem Go.trans {a b : Nat} {c c' c'' : Cfg S} (h1 : Go a c c') (h2 : Go b c' c'') : Go (a + b) c c'' := by
  obtain ⟨m, hm, h1⟩ := h1
  obtain ⟨k, hk, h2⟩ := h2
  exact ⟨m + k, by omega, steps_seq tr h1 h2⟩

theorem Go.mono {a b : Nat} {c c' : Cfg S} (h : Go a c c') (hb : b ≤ a) : Go b c c' := by
  obtain ⟨m, hm, h⟩ := h; exact ⟨m, by omega, h⟩

/-- The head crosses `w` to the right in F, and later crosses what it left there to the left in D; after the cycle the
word is `v` (one cell is handed on: the 1 the pass leaves in front of the word moves behind it). -/
def Cyc (w v : W) (n : Nat) : Prop := ∃ (f g : Tape → Tape) (a b : Nat), n ≤ a + b ∧
  (∀ L X, steps tr a ⟨L, app w X, .F⟩ = some ⟨f L, X, .F⟩) ∧
  (∀ L Y, steps tr b ⟨f L, cons false Y, .D⟩ = some ⟨L, cons false (g Y), .D⟩) ∧
  ∀ Y, cons true (g Y) = app v (cons true Y)

theorem Cyc.nil : Cyc [] [] 0 := ⟨id, id, 0, 0, by omega, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem Cyc.app {w w' v v' : W} {n n' : Nat} (h : Cyc w v n) (h' : Cyc w' v' n') : Cyc (w ++ w') (v ++ v') (n + n') := by
  obtain ⟨f, g, a, b, hn, h1, h2, h3⟩ := h
  obtain ⟨f', g', a', b', hn', h1', h2', h3'⟩ := h'
  refine ⟨f' ∘ f, g ∘ g', a + a', b' + b, by omega, fun L X => ?_, fun L Y => ?_, fun Y => ?_⟩
  · rw [app_append]; exact steps_seq tr (h1 L _) (h1' _ X)
  · exact steps_seq tr (h2' _ Y) (h2 L _)
  · show cons true (g (g' Y)) = _
    rw [h3, h3', app_append]

theorem Cyc.mono {w v : W} {n m : Nat} (h : Cyc w v n) (hm : m ≤ n) : Cyc w v m := by
  obtain ⟨f, g, a, b, hn, h⟩ := h; exact ⟨f, g, a, b, by omega, h⟩

def FUEL : Nat := 100000000

/-- Drop the last cell, which must be a 1. -/
def dl1 : W → Option W
  | [] => none
  | [a] => if a then some [] else none
  | a :: b :: w => (dl1 (b :: w)).map (a :: ·)

theorem dl1_ok : ∀ {w v : W}, dl1 w = some v → w = v ++ [true]
  | [], v, h => by simp [dl1] at h
  | [a], v, h => by
    cases a <;> simp [dl1] at h
    subst h; rfl
  | a :: b :: w, v, h => by
    simp only [dl1, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    rw [dl1_ok hu]; rfl

/-- One cycle of a word the head passes through, computed on the machine. -/
def cyc (w : W) : Option W :=
  match run .rF false false FUEL [] w .F 0 with
  | .done l _ n =>
    match run .lD false false FUEL l [false] .D n with
    | .done _ (_ :: y) m => if 2 * w.length ≤ m then dl1 (true :: y) else none
    | _ => none
  | _ => none

theorem nofalse {p : Prop} (h : false = true) : p := by cases h

theorem cyc_ok {w v : W} (h : cyc w = some v) : Cyc w v (2 * w.length) := by
  unfold cyc at h
  split at h
  · rename_i l r n h1
    split at h
    · rename_i l2 a y m h2
      split at h
      · rename_i hm
        have k1 := fun L X => run_ok (L := L) (R := X) nofalse nofalse _ _ _ _ _ _ _ _ h1
        have k2 := fun L X => run_ok (L := L) (R := X) nofalse nofalse _ _ _ _ _ _ _ _ h2
        have hv := dl1_ok h
        obtain ⟨j1, q1, e1, e2, -⟩ := k1 blank blank
        obtain ⟨j2, q2, e3, e4, -⟩ := k2 blank blank
        refine ⟨app l, app y, j1, j2, by omega, fun L X => ?_, fun L Y => ?_, fun Y => ?_⟩
        · obtain ⟨j, q, f1, f2, f3⟩ := k1 L X
          have : j = j1 := by omega
          subst this
          obtain ⟨rfl, rfl⟩ := hit_rF f2
          exact f3
        · obtain ⟨j, q, f1, f2, f3⟩ := k2 L Y
          have : j = j2 := by omega
          subst this
          obtain ⟨rfl, rfl, z, hz⟩ := hit_lD f2
          cases hz
          exact f3
        · show app (true :: y) Y = _
          rw [hv, app_append]; rfl
      · cases h
    · cases h
  · cases h

theorem cyc_D : Cyc Dw Dw 8 := ⟨app Dw, app [true, true, false, true], 6, 4, by omega, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem cyc_repL : ∀ n, Cyc (repL n) (repL n) (8 * n)
  | 0 => Cyc.nil
  | n + 1 => (Cyc.app cyc_D (cyc_repL n)).mono (by omega)

/-! ## Rows of walls -/

/-- A wall (or a group of touching walls) seen in two forms: `C` with a background block in front, and `M` one cycle later. -/
structure Ent where
  C : W
  M : W
  h1 : Cyc (Dw ++ C) M (2 * M.length)
  h2 : Cyc M (C ++ Dw) (2 * M.length)

theorem cyc_D1 : Cyc (Dw ++ [true, false]) [true, true, true, true, true, false] 14 :=
  ⟨app ([true, true] ++ Dw), app [true, true, true, true, false, true], 8, 6, by omega, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem cyc_5 : Cyc [true, true, true, true, true, false] ([true, false] ++ Dw) 16 :=
  ⟨app [true, true, true, false, true, false], app [false, true, true, true, false, true], 10, 6, by omega,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- A single wall, `10` with background before it, then `111110`. -/
def e1 : Ent := ⟨[true, false], [true, true, true, true, true, false], cyc_D1.mono (by decide), cyc_5.mono (by decide)⟩

/-- The same wall, one cycle later. -/
def e5 : Ent := ⟨[true, true, true, true, true, false], Dw ++ [true, false] ++ Dw,
  (cyc_D.app cyc_5).mono (by decide), (cyc_D1.app cyc_D).mono (by decide)⟩

/-- The group with first form `c`. -/
def mkC (c : W) : Option { e : Ent // e.C = c } :=
  if h : [true, false] = c then some ⟨e1, h⟩ else
  if h : [true, true, true, true, true, false] = c then some ⟨e5, h⟩ else
  match h1 : cyc (Dw ++ c) with
  | none => none
  | some m => match h2 : cyc m with
    | none => none
    | some v => if h : v = c ++ Dw ∧ m.length = (Dw ++ c).length then
        some ⟨⟨c, m, by rw [h.2]; exact cyc_ok h1, by rw [← h.1]; exact cyc_ok h2⟩, rfl⟩ else none

/-- Ends with a background block: drop it. -/
def dropD (w : W) : Option W :=
  match w.reverse with
  | false :: true :: true :: true :: v => some v.reverse
  | _ => none

/-- The group with second form `m`. -/
def mkM (m : W) : Option { e : Ent // e.M = m } :=
  if m = [true, false] then none else
  if h : [true, true, true, true, true, false] = m then some ⟨e1, h⟩ else
  if h : Dw ++ [true, false] ++ Dw = m then some ⟨e5, h⟩ else
  match h2 : cyc m with
  | none => none
  | some v => match dropD v with
    | none => none
    | some c => match h1 : cyc (Dw ++ c) with
      | none => none
      | some m' => if h : m' = m ∧ v = c ++ Dw ∧ m.length = (Dw ++ c).length then
          some ⟨⟨c, m, by rw [h.2.2, ← h.1]; exact cyc_ok h1, by rw [← h.2.1]; exact cyc_ok h2⟩, rfl⟩ else none

/-- The group in form `b`. -/
def Ent.w (e : Ent) (b : Bool) : W := if b then e.M else Dw ++ e.C

/-- A row of groups with background between them. -/
inductive Tr where
  | leaf (e : Ent)
  | node (l : Tr) (g : Nat) (r : Tr)

def Tr.w : Tr → Bool → W
  | .leaf e, b => e.w b
  | .node l g r, b => l.w b ++ (repL g ++ r.w b)

def Tr.cells : Tr → Nat
  | .leaf e => e.M.length
  | .node l g r => l.cells + 4 * g + r.cells

theorem Tr.cyc0 : ∀ t : Tr, Cyc (t.w false) (t.w true) (2 * t.cells)
  | .leaf e => e.h1
  | .node l g r => ((l.cyc0).app ((cyc_repL g).app r.cyc0)).mono (by simp only [Tr.cells]; omega)

theorem Tr.cyc1 : ∀ t : Tr, ∃ v, Cyc (t.w true) v (2 * t.cells) ∧ Dw ++ v = t.w false ++ Dw
  | .leaf e => ⟨_, e.h2, by simp [Tr.w, Ent.w]⟩
  | .node l g r => by
    obtain ⟨v, h1, h2⟩ := l.cyc1
    obtain ⟨u, h3, h4⟩ := r.cyc1
    refine ⟨v ++ (repL g ++ u), (h1.app ((cyc_repL g).app h3)).mono (by simp only [Tr.cells]; omega), ?_⟩
    show Dw ++ (v ++ (repL g ++ u)) = (l.w false ++ (repL g ++ r.w false)) ++ Dw
    rw [← List.append_assoc, h2, List.append_assoc, ← List.append_assoc Dw, repL_comm, List.append_assoc, h4]
    simp

/-- A row, its last group apart, that knows (a lower bound of) its number of cells. -/
structure Row where
  i : Option (Nat × Tr)
  e : Ent
  len : Nat
  h : len ≤ (match i with | none => Tr.leaf e | some (g, t) => .node t g (.leaf e)).cells

/-- The whole row. -/
def Row.t (r : Row) : Tr :=
  match r.i with
  | none => .leaf r.e
  | some (g, t) => .node t g (.leaf r.e)

theorem Row.ht (r : Row) : r.len ≤ r.t.cells := r.h

def Row.one (e : Ent) : Row := ⟨none, e, e.M.length, Nat.le_refl _⟩

def Row.join (a : Row) (g : Nat) (b : Row) : Row :=
  match h : b.i with
  | none => ⟨some (g, a.t), b.e, a.len + 4 * g + b.len, by
      have h1 := a.ht; have h2 := b.h; rw [h] at h2; simp only [Tr.cells] at *; omega⟩
  | some (k, t) => ⟨some (k, .node a.t g t), b.e, a.len + 4 * g + b.len, by
      have h1 := a.ht; have h2 := b.h; rw [h] at h2; simp only [Tr.cells] at *; omega⟩

theorem join_w (a c : Row) (g : Nat) (b : Bool) : (a.join g c).t.w b = a.t.w b ++ (repL g ++ c.t.w b) := by
  unfold Row.join
  split
  · rename_i h
    have e : c.t = .leaf c.e := by unfold Row.t; rw [h]
    rw [e]; rfl
  · rename_i k t h
    have e : c.t = .node t k (.leaf c.e) := by unfold Row.t; rw [h]
    rw [e]; simp [Row.t, Tr.w]

abbrev Rem := Option (Nat × Tr)

/-- First group, and what follows it. -/
def Tr.first : Tr → Rem → Ent × Rem
  | .leaf e, acc => (e, acc)
  | .node l g r, none => l.first (some (g, r))
  | .node l g r, some (h, a) => l.first (some (g, .node r h a))

/-- Last group, and what comes before it. -/
def Tr.last : Tr → Rem → Rem × Ent
  | .leaf e, acc => (acc, e)
  | .node l g r, none => r.last (some (g, l))
  | .node l g r, some (h, a) => r.last (some (g, .node a h l))

def remR (b : Bool) : Rem → W
  | none => []
  | some (g, t) => repL g ++ t.w b
def remL (b : Bool) : Rem → W
  | none => []
  | some (g, t) => t.w b ++ repL g
def remC : Rem → Nat
  | none => 0
  | some (g, t) => 4 * g + t.cells

theorem Tr.first_ok : ∀ (t : Tr) (acc : Rem),
    (∀ b, t.w b ++ remR b acc = (t.first acc).1.w b ++ remR b (t.first acc).2) ∧
      t.cells + remC acc = (t.first acc).1.M.length + remC (t.first acc).2
  | .leaf _, _ => ⟨fun _ => rfl, rfl⟩
  | .node l g r, none => by
    obtain ⟨h1, h2⟩ := l.first_ok (some (g, r))
    exact ⟨fun b => by rw [Tr.first, ← h1 b]; simp [Tr.w, remR],
      by rw [Tr.first, ← h2]; simp only [Tr.cells, remC]; omega⟩
  | .node l g r, some (h, a) => by
    obtain ⟨h1, h2⟩ := l.first_ok (some (g, .node r h a))
    exact ⟨fun b => by rw [Tr.first, ← h1 b]; simp [Tr.w, remR],
      by rw [Tr.first, ← h2]; simp only [Tr.cells, remC]; omega⟩

theorem Tr.last_ok : ∀ (t : Tr) (acc : Rem),
    (∀ b, remL b acc ++ t.w b = remL b (t.last acc).1 ++ (t.last acc).2.w b) ∧
      t.cells + remC acc = (t.last acc).2.M.length + remC (t.last acc).1
  | .leaf _, _ => ⟨fun _ => rfl, rfl⟩
  | .node l g r, none => by
    obtain ⟨h1, h2⟩ := r.last_ok (some (g, l))
    exact ⟨fun b => by rw [Tr.last, ← h1 b]; simp [Tr.w, remL],
      by rw [Tr.last, ← h2]; simp only [Tr.cells, remC]; omega⟩
  | .node l g r, some (h, a) => by
    obtain ⟨h1, h2⟩ := r.last_ok (some (g, .node a h l))
    exact ⟨fun b => by rw [Tr.last, ← h1 b]; simp [Tr.w, remL],
      by rw [Tr.last, ← h2]; simp only [Tr.cells, remC]; omega⟩

/-- Split off the first group. -/
def Row.first (r : Row) : Ent × Option (Nat × Row) :=
  match hi : r.i with
  | none => (r.e, none)
  | some (k, t) => match h : t.first none with
    | (e, none) => (e, some (k, ⟨none, r.e, r.e.M.length, Nat.le_refl _⟩))
    | (e, some (g, t')) => (e, some (g, ⟨some (k, t'), r.e, r.len - e.M.length - 4 * g, by
        have h1 := (t.first_ok none).2; have h2 := r.h; rw [hi] at h2; rw [h] at h1
        simp only [remC, Tr.cells] at *; omega⟩))

/-- Split off the last group. -/
def Row.last (r : Row) : Option (Nat × Row) × Ent :=
  match hi : r.i with
  | none => (none, r.e)
  | some (k, t) => match h : t.last none with
    | (none, e) => (some (k, ⟨none, e, e.M.length, Nat.le_refl _⟩), r.e)
    | (some (g, t'), e) => (some (k, ⟨some (g, t'), e, r.len - r.e.M.length - 4 * k, by
        have h1 := (t.last_ok none).2; have h2 := r.h; rw [hi] at h2; rw [h] at h1
        simp only [remC, Tr.cells] at *; omega⟩), r.e)

def orR (b : Bool) : Option (Nat × Row) → W
  | none => []
  | some (g, r) => repL g ++ r.t.w b
def orL (b : Bool) : Option (Nat × Row) → W
  | none => []
  | some (g, r) => r.t.w b ++ repL g

theorem Row.first_ok (r : Row) (b : Bool) : r.t.w b = r.first.1.w b ++ orR b r.first.2 := by
  unfold Row.first
  split
  · rename_i hi
    have e : r.t = .leaf r.e := by unfold Row.t; rw [hi]
    rw [e]; simp [Tr.w, orR]
  · rename_i k t hi
    have e : r.t = .node t k (.leaf r.e) := by unfold Row.t; rw [hi]
    have h := (t.first_ok none).1 b
    rw [show remR b none = [] from rfl, List.append_nil] at h
    rw [e, Tr.w, h]
    split
    · rename_i e1 h1
      have := congrArg (fun p => p.1.w b ++ remR b p.2) h1
      simp only at this
      rw [this]; simp [remR, orR, Row.t, Tr.w]
    · rename_i e1 g t' h1
      have := congrArg (fun p => p.1.w b ++ remR b p.2) h1
      simp only at this
      rw [this]; simp [remR, orR, Row.t, Tr.w]

theorem Row.last_ok (r : Row) (b : Bool) : r.t.w b = orL b r.last.1 ++ r.last.2.w b := by
  unfold Row.last
  split
  · rename_i hi
    have e : r.t = .leaf r.e := by unfold Row.t; rw [hi]
    rw [e]; simp [Tr.w, orL]
  · rename_i k t hi
    have e : r.t = .node t k (.leaf r.e) := by unfold Row.t; rw [hi]
    have h := (t.last_ok none).1 b
    rw [show remL b none = [] from rfl, List.nil_append] at h
    rw [e, Tr.w, h]
    split
    · rename_i e1 h1
      have := congrArg (fun p => remL b p.1 ++ p.2.w b) h1
      simp only at this
      rw [this]; simp [remL, orL, Row.t, Tr.w]
    · rename_i g t' e1 h1
      have := congrArg (fun p => remL b p.1 ++ p.2.w b) h1
      simp only at this
      rw [this]; simp [remL, orL, Row.t, Tr.w]

/-- Another last group. -/
def Row.setLast (r : Row) (e : Ent) (h : r.e.M.length ≤ e.M.length) : Row :=
  ⟨r.i, e, r.len, by
    have := r.h
    split <;> (rename_i hi; rw [hi] at this; simp only [Tr.cells] at *; omega)⟩

theorem Row.setLast_ok {r : Row} {e : Ent} {h : r.e.M.length ≤ e.M.length} {b : Bool} {w : W} (hw : e.w b = r.e.w b ++ w) :
    (r.setLast e h).t.w b = r.t.w b ++ w := by
  obtain ⟨i, e0, len, h0⟩ := r
  cases i with
  | none => exact hw
  | some p =>
    show p.2.w b ++ (repL p.1 ++ e.w b) = (p.2.w b ++ (repL p.1 ++ e0.w b)) ++ w
    rw [hw]; simp

/-- A row on the tape: its form now, and the background blocks behind it. -/
structure Seg where
  b : Bool
  r : Row
  g : Nat

def Seg.w (s : Seg) : W := s.r.t.w s.b ++ repL s.g

/-- The rows from the front, with `k` background blocks before. -/
def wordR (k : Nat) : List Seg → W
  | [] => repL k
  | s :: ss => repL k ++ s.r.t.w s.b ++ wordR s.g ss

def cellsR (k : Nat) : List Seg → Nat
  | [] => 4 * k
  | s :: ss => 4 * k + s.r.len + cellsR s.g ss

/-- All rows one cycle on: rows in form 1 take the background block in front of them and leave one behind. -/
def rows : Nat → List Seg → Option (Nat × List Seg)
  | k, [] => some (k, [])
  | k, s :: ss =>
    if s.b then
      match k with
      | 0 => none
      | k + 1 => match rows (s.g + 1) ss with
        | some (g, ss') => some (k, { s with b := false, g := g } :: ss')
        | none => none
    else
      match rows s.g ss with
      | some (g, ss') => some (k, { s with b := true, g := g } :: ss')
      | none => none

theorem rows_ok : ∀ (ss : List Seg) (k e k' : Nat) (ss' : List Seg), rows (k + e) ss = some (k', ss') →
    ∃ v, Cyc (wordR k ss) v (2 * cellsR k ss) ∧ repL e ++ v = wordR k' ss'
  | [], k, e, k', ss', h => by
    simp only [rows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨repL k, (cyc_repL k).mono (by simp only [cellsR]; omega), by
      show repL e ++ repL k = repL (k + e); rw [← repL_add, Nat.add_comm]⟩
  | s :: ss, k, e, k', ss', h => by
    have hl := s.r.ht
    unfold rows at h
    split at h
    · rename_i hb
      split at h
      · cases h
      · rename_i k0 hk
        split at h
        · rename_i g ss1 hr
          cases h
          obtain ⟨v, h1, h2⟩ := rows_ok ss s.g 1 g ss1 hr
          obtain ⟨u, h3, h4⟩ := s.r.t.cyc1
          refine ⟨repL k ++ u ++ v, ?_, ?_⟩
          · show Cyc (repL k ++ s.r.t.w s.b ++ wordR s.g ss) _ _
            rw [hb]
            exact (((cyc_repL k).app h3).app h1).mono (by simp only [cellsR]; omega)
          · show _ = repL k' ++ s.r.t.w false ++ wordR g ss1
            have e1 : repL e ++ repL k = repL k' ++ Dw := by
              rw [← repL_add, ← repL_comm]
              show _ = repL (k' + 1)
              rw [show e + k = k' + 1 by omega]
            calc repL e ++ (repL k ++ u ++ v) = (repL e ++ repL k) ++ (u ++ v) := by simp
              _ = repL k' ++ (Dw ++ u) ++ v := by rw [e1]; simp
              _ = repL k' ++ s.r.t.w false ++ (Dw ++ v) := by rw [h4]; simp
              _ = _ := by rw [← h2]; rfl
        · cases h
    · rename_i hb
      have hb : s.b = false := by simpa using hb
      split at h
      · rename_i g ss1 hr
        cases h
        obtain ⟨v, h1, h2⟩ := rows_ok ss s.g 0 g ss1 hr
        refine ⟨repL k ++ s.r.t.w true ++ v, ?_, ?_⟩
        · show Cyc (repL k ++ s.r.t.w s.b ++ wordR s.g ss) _ _
          rw [hb]
          exact (((cyc_repL k).app s.r.t.cyc0).app h1).mono (by simp only [cellsR]; omega)
        · show _ = repL (k + e) ++ s.r.t.w true ++ wordR g ss1
          rw [Nat.add_comm k e, repL_add, ← h2]
          simp [repL]
      · cases h

/-- Two cycles are possible: between a row in form 0 and one in form 1 there is background. -/
def okR : List Seg → Bool
  | [] => true
  | s :: ss => (match ss with | [] => true | t :: _ => s.b || !t.b || s.g != 0) && okR ss

/-- One more background block behind the last row. -/
def bump (a : Nat) : List Seg → List Seg
  | [] => []
  | [s] => [{ s with g := s.g + a }]
  | s :: t :: ss => s :: bump a (t :: ss)

theorem rows_true {k g g1 : Nat} {r : Row} {ss ss1 : List Seg} (h : rows (g + 1) ss = some (g1, ss1)) :
    rows (k + 1) (⟨true, r, g⟩ :: ss) = some (k, ⟨false, r, g1⟩ :: ss1) := by
  show (match rows (g + 1) ss with | some (g, ss') => some (k, (⟨false, r, g⟩ : Seg) :: ss') | none => none) = _
  rw [h]

theorem rows_false {k g g1 : Nat} {r : Row} {ss ss1 : List Seg} (h : rows g ss = some (g1, ss1)) :
    rows k (⟨false, r, g⟩ :: ss) = some (k, ⟨true, r, g1⟩ :: ss1) := by
  show (match rows g ss with | some (g, ss') => some (k, (⟨true, r, g⟩ : Seg) :: ss') | none => none) = _
  rw [h]

theorem rows_two : ∀ (ss : List Seg) (g e : Nat), e ≤ 1 → okR ss = true → ss ≠ [] →
    (∀ s ∈ ss.head?, s.b = true → 1 ≤ g + e) →
    ∃ g1 ss1, rows (g + e) ss = some (g1, ss1) ∧ rows (g1 + (1 - e)) ss1 = some (g, bump 1 ss)
  | [], _, _, _, _, h, _ => absurd rfl h
  | [s], g, e, he, _, _, hg => by
    obtain ⟨b, r, sg⟩ := s
    cases b with
    | true =>
      have : 1 ≤ g + e := hg _ rfl rfl
      obtain ⟨m, hm⟩ : ∃ m, g + e = m + 1 := ⟨g + e - 1, by omega⟩
      refine ⟨m, _, by rw [hm]; rfl, ?_⟩
      have : m + (1 - e) = g := by omega
      rw [this]; rfl
    | false =>
      refine ⟨g + e, _, rfl, ?_⟩
      have : g + e + (1 - e) = g + 1 := by omega
      rw [this]; rfl
  | s :: t :: ss, g, e, he, hok, _, hg => by
    obtain ⟨b, r, sg⟩ := s
    simp only [okR, Bool.and_eq_true] at hok
    obtain ⟨h1, h2⟩ := hok
    cases b with
    | true =>
      have : 1 ≤ g + e := hg _ rfl rfl
      obtain ⟨m, hm⟩ : ∃ m, g + e = m + 1 := ⟨g + e - 1, by omega⟩
      obtain ⟨g1, ss1, r1, r2⟩ := rows_two (t :: ss) sg 1 (by omega) (by simp only [okR, Bool.and_eq_true]; exact h2) (by simp) (by intros; omega)
      refine ⟨m, _, by rw [hm]; exact rows_true r1, ?_⟩
      have : m + (1 - e) = g := by omega
      rw [this]
      exact rows_false r2
    | false =>
      obtain ⟨g1, ss1, r1, r2⟩ := rows_two (t :: ss) sg 0 (by omega) (by simp only [okR, Bool.and_eq_true]; exact h2) (by simp) (by
        intro u hu hb
        cases hu
        simp [hb] at h1
        omega)
      refine ⟨g + e, _, rows_false r1, ?_⟩
      have : g + e + (1 - e) = g + 1 := by omega
      rw [this]
      exact rows_true r2

/-! ## The tape in pieces -/

/-- What the head crosses in every cycle: a front word, `k` background blocks, the rows (last one first). -/
structure Pre where
  fw : W
  k : Nat
  segs : List Seg

def Pre.w (p : Pre) : W := p.fw ++ wordR p.k p.segs.reverse

theorem wordR_snoc : ∀ (l : List Seg) (k : Nat) (s : Seg), wordR k (l ++ [s]) = wordR k l ++ (s.r.t.w s.b ++ repL s.g)
  | [], k, s => by simp [wordR]
  | t :: l, k, s => by
    show repL k ++ t.r.t.w t.b ++ wordR t.g (l ++ [s]) = _
    rw [wordR_snoc l]; simp [wordR]

theorem Pre.w_nil (fw : W) (k : Nat) : Pre.w ⟨fw, k, []⟩ = fw ++ repL k := rfl

theorem Pre.w_cons (fw : W) (k : Nat) (b : Bool) (r : Row) (g : Nat) (gs : List Seg) :
    Pre.w ⟨fw, k, ⟨b, r, g⟩ :: gs⟩ = Pre.w ⟨fw, k, gs⟩ ++ (r.t.w b ++ repL g) := by
  simp [Pre.w, wordR_snoc]

/-- `a` more background blocks behind. -/
def Pre.add (p : Pre) (a : Nat) : Pre :=
  match a with
  | 0 => p
  | a + 1 => match p with
    | ⟨fw, k, []⟩ => ⟨fw, k + (a + 1), []⟩
    | ⟨fw, k, ⟨b, r, g⟩ :: gs⟩ => ⟨fw, k, ⟨b, r, g + (a + 1)⟩ :: gs⟩

theorem Pre.add_ok (p : Pre) (a : Nat) : (p.add a).w = p.w ++ repL a := by
  unfold Pre.add
  split
  · simp [repL]
  · split
    · rw [Pre.w_nil, Pre.w_nil, repL_add, List.append_assoc]
    · rw [Pre.w_cons, Pre.w_cons, repL_add]; simp only [List.append_assoc]

/-- One background block taken from behind. -/
def Pre.take : Pre → Option Pre
  | ⟨fw, k + 1, []⟩ => some ⟨fw, k, []⟩
  | ⟨fw, k, ⟨b, r, g + 1⟩ :: gs⟩ => some ⟨fw, k, ⟨b, r, g⟩ :: gs⟩
  | _ => none

theorem repL_succ' (n : Nat) : repL (n + 1) = repL n ++ Dw := by rw [← repL_comm]; rfl

theorem Pre.take_ok {p p' : Pre} (h : p.take = some p') : p.w = p'.w ++ Dw := by
  unfold Pre.take at h
  split at h
  · cases h; simp only [Pre.w_nil, repL_succ', List.append_assoc]
  · cases h; simp only [Pre.w_cons, repL_succ', List.append_assoc]
  · cases h

/-- What the head has not reached yet. -/
inductive Tok where
  | gap (n : Nat)
  | word (w : W)
  | row (b : Bool) (r : Row)

def Tok.w : Tok → W
  | .gap n => repL n
  | .word w => w
  | .row b r => r.t.w b

def restW : List Tok → W
  | [] => []
  | t :: r => t.w ++ restW r

/-- The tape at a sweep start: the part before the window, the window, the frozen part. -/
structure Vw where
  p : Pre
  x : W
  rest : List Tok

def Vw.w (v : Vw) : W := v.p.w ++ (v.x ++ restW v.rest)

def addTok (n : Nat) (r : List Tok) : List Tok :=
  match n with
  | 0 => r
  | n + 1 => match r with
    | .gap m :: r => .gap (n + 1 + m) :: r
    | r => .gap (n + 1) :: r

theorem addTok_ok (n : Nat) (r : List Tok) : restW (addTok n r) = repL n ++ restW r := by
  unfold addTok
  split
  · rfl
  · split
    · simp only [restW, Tok.w, repL_add (_ + 1), List.append_assoc]
    · rfl

/-- Strip leading background blocks. -/
def strip : W → Nat → Nat × W
  | true :: true :: true :: false :: w, a => strip w (a + 1)
  | w, a => (a, w)

theorem strip_ok (w : W) (a : Nat) : repL (strip w a).1 ++ (strip w a).2 = repL a ++ w := by
  fun_induction strip w a with
  | case1 a w ih => rw [ih, repL_succ']; simp [Dw]
  | case2 => rfl

/-- First block `1^k 0`: its length and the rest. -/
def block : W → Nat → Option (Nat × W)
  | [], _ => none
  | true :: w, k => block w (k + 1)
  | false :: w, k => some (k, w)

def ones : Nat → W → W
  | 0, w => w
  | n + 1, w => true :: ones n w

theorem ones_true (n : Nat) (w : W) : ones n (true :: w) = ones (n + 1) w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ones, ih]; rfl

theorem ones_false (n : Nat) (w : W) : ones n (false :: w) = ones n [false] ++ w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ones, ih]; rfl

theorem block_ok : ∀ (w : W) (k j : Nat) (y : W), block w k = some (j, y) → ones k w = ones j [false] ++ y
  | [], _, _, _, h => by simp [block] at h
  | true :: w, k, j, y, h => by rw [ones_true]; exact block_ok w (k + 1) j y h
  | false :: w, k, j, y, h => by
    simp only [block, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ones_false k w

theorem block_ok0 {w y : W} {j : Nat} (h : block w 0 = some (j, y)) : w = ones j [false] ++ y := block_ok w 0 j y h

/-- `q` joins the last group of row `r`, in form 0. -/
def merge0 (r : Row) (g : Nat) (q : W) : Option Row :=
  if g ≤ 3 then
    match mkC (r.e.C ++ (repL g ++ q)) with
    | some e => if h : r.e.M.length ≤ e.1.M.length then some (r.setLast e.1 h) else none
    | none => none
  else none

def merge1 (r : Row) (g : Nat) (q : W) : Option Row :=
  if g ≤ 3 then
    match mkM (r.e.M ++ (repL g ++ q)) with
    | some e => if h : r.e.M.length ≤ e.1.M.length then some (r.setLast e.1 h) else none
    | none => none
  else none

theorem merge0_ok {r r' : Row} {g : Nat} {q : W} (h : merge0 r g q = some r') : r'.t.w false = r.t.w false ++ (repL g ++ q) := by
  unfold merge0 at h
  split at h
  · split at h
    · rename_i e _
      split at h
      · cases h
        refine Row.setLast_ok ?_
        show Dw ++ e.1.C = Dw ++ r.e.C ++ _
        rw [e.2, List.append_assoc]
      · cases h
    · cases h
  · cases h

theorem merge1_ok {r r' : Row} {g : Nat} {q : W} (h : merge1 r g q = some r') : r'.t.w true = r.t.w true ++ (repL g ++ q) := by
  unfold merge1 at h
  split at h
  · split at h
    · rename_i e _
      split at h
      · cases h
        exact Row.setLast_ok e.2
      · cases h
    · cases h
  · cases h

/-- Put the group `q` (followed by `x`) on the rows. -/
def push (p : Pre) (q x : W) : Option (Pre × W) :=
  match p with
  | ⟨fw, 0, []⟩ => first1 fw 0
  | ⟨fw, k + 1, []⟩ =>
    match mkC q with
    | some e => some (⟨fw, k, [⟨false, .one e.1, 0⟩]⟩, x)
    | none => first1 fw (k + 1)
  | ⟨fw, k, ⟨false, r, 0⟩ :: gs⟩ =>
    match merge0 r 0 q with
    | some r' => some (⟨fw, k, ⟨false, r', 0⟩ :: gs⟩, x)
    | none => none
  | ⟨fw, k, ⟨false, r, g + 1⟩ :: gs⟩ =>
    match mkC q with
    | some e => some (⟨fw, k, ⟨false, r.join g (.one e.1), 0⟩ :: gs⟩, x)
    | none => match merge0 r (g + 1) q with
      | some r' => some (⟨fw, k, ⟨false, r', 0⟩ :: gs⟩, x)
      | none => if x.isEmpty then
          match mkM q with
          | some e => some (⟨fw, k, ⟨true, .one e.1, 0⟩ :: ⟨false, r, g + 1⟩ :: gs⟩, x)
          | none => none
        else none
  | ⟨fw, k, ⟨true, r, g⟩ :: gs⟩ =>
    match mkM q with
    | some e => some (⟨fw, k, ⟨true, r.join g (.one e.1), 0⟩ :: gs⟩, x)
    | none =>
      match x with
      | true :: true :: true :: false :: x' =>
        match g with
        | 0 => mergeD fw k r 0 gs x'
        | g + 1 => match mkM (Dw ++ (q ++ Dw)) with
          | some e => some (⟨fw, k, ⟨true, r.join g (.one e.1), 0⟩ :: gs⟩, x')
          | none => mergeD fw k r (g + 1) gs x'
      | _ => match merge1 r g q with
        | some r' => some (⟨fw, k, ⟨true, r', 0⟩ :: gs⟩, x)
        | none => match x, g with
          | [], g + 1 => match mkC q with
            | some e => some (⟨fw, k, ⟨false, .one e.1, 0⟩ :: ⟨true, r, g⟩ :: gs⟩, [])
            | none => none
          | _, _ => none
where
  first1 (fw : W) (k : Nat) : Option (Pre × W) :=
    match mkM q with
    | some e => some (⟨fw, k, [⟨true, .one e.1, 0⟩]⟩, x)
    | none => none
  mergeD (fw : W) (k : Nat) (r : Row) (g : Nat) (gs : List Seg) (x' : W) : Option (Pre × W) :=
    match merge1 r g (q ++ Dw) with
    | some r' => some (⟨fw, k, ⟨true, r', 0⟩ :: gs⟩, x')
    | none => match merge1 r g q with
      | some r' => some (⟨fw, k, ⟨true, r', 0⟩ :: gs⟩, Dw ++ x')
      | none => none

theorem one_w (e : Ent) (b : Bool) : (Row.one e).t.w b = e.w b := rfl
theorem ent0 (e : Ent) : e.w false = Dw ++ e.C := rfl
theorem ent1 (e : Ent) : e.w true = e.M := rfl
theorem repL0 : repL 0 = [] := rfl

theorem first1_ok {q x : W} {fw : W} {k : Nat} {p' : Pre} {x' : W} (h : push.first1 q x fw k = some (p', x')) :
    p'.w ++ x' = Pre.w ⟨fw, k, []⟩ ++ (q ++ x) := by
  unfold push.first1 at h
  split at h
  · rename_i e _
    cases h
    simp only [Pre.w_cons, one_w, ent1, e.2, repL0, List.append_nil, List.append_assoc]
  · cases h

theorem mergeD_ok {q : W} {fw : W} {k : Nat} {r : Row} {g : Nat} {gs : List Seg} {x x' : W} {p' : Pre}
    (h : push.mergeD q fw k r g gs x = some (p', x')) :
    p'.w ++ x' = Pre.w ⟨fw, k, ⟨true, r, g⟩ :: gs⟩ ++ (q ++ (Dw ++ x)) := by
  unfold push.mergeD at h
  split at h
  · rename_i r' hr
    cases h
    simp only [Pre.w_cons, merge1_ok hr, repL0, List.append_nil, List.append_assoc]
  · split at h
    · rename_i r' hr
      cases h
      simp only [Pre.w_cons, merge1_ok hr, repL0, List.append_nil, List.append_assoc]
    · cases h

theorem push_ok {p : Pre} {q x : W} {p' : Pre} {x' : W} (h : push p q x = some (p', x')) :
    p'.w ++ x' = p.w ++ (q ++ x) := by
  unfold push at h
  split at h
  · exact first1_ok h
  · split at h
    · rename_i e _
      cases h
      simp only [Pre.w_cons, Pre.w_nil, one_w, ent0, e.2, repL0, repL_succ', List.append_nil, List.append_assoc]
    · exact first1_ok h
  · split at h
    · rename_i r' hr
      cases h
      simp only [Pre.w_cons, merge0_ok hr, repL0, List.append_nil, List.nil_append, List.append_assoc]
    · cases h
  · split at h
    · rename_i e _
      cases h
      simp only [Pre.w_cons, join_w, one_w, ent0, e.2, repL0, repL_succ', List.append_nil, List.append_assoc]
    · split at h
      · rename_i r' hr
        cases h
        simp only [Pre.w_cons, merge0_ok hr, repL0, List.append_nil, List.append_assoc]
      · split at h
        · split at h
          · rename_i e _
            cases h
            simp only [Pre.w_cons, one_w, ent1, e.2, repL0, List.append_nil, List.append_assoc]
          · cases h
        · cases h
  · split at h
    · rename_i e _
      cases h
      simp only [Pre.w_cons, join_w, one_w, ent1, e.2, repL0, List.append_nil, List.append_assoc]
    · split at h
      · split at h
        · exact mergeD_ok h
        · split at h
          · rename_i e _
            cases h
            simp only [Pre.w_cons, join_w, one_w, ent1, e.2, repL0, repL_succ', List.append_nil, List.append_assoc]
            rfl
          · exact mergeD_ok h
      · split at h
        · rename_i r' hr
          cases h
          simp only [Pre.w_cons, merge1_ok hr, repL0, List.append_nil, List.append_assoc]
        · split at h
          · split at h
            · rename_i e _
              cases h
              simp only [Pre.w_cons, one_w, ent0, e.2, repL0, repL_succ', List.append_nil, List.append_assoc]
            · cases h
          · cases h

/-- One piece of the frozen part, added to the window. -/
def feed (x : W) : List Tok → Option (W × List Tok)
  | [] => none
  | .gap 0 :: r => some (x, r)
  | .gap 1 :: r => some (x ++ Dw, r)
  | .gap (n + 2) :: r => some (x ++ Dw, .gap (n + 1) :: r)
  | .word w :: r => some (x ++ w, r)
  | .row b t :: r =>
    match t.first with
    | (e, none) => some (x ++ e.w b, r)
    | (e, some (g, t')) => some (x ++ e.w b, addTok g (.row b t' :: r))

theorem feed_ok {x : W} {r : List Tok} {x' : W} {r' : List Tok} (h : feed x r = some (x', r')) :
    x' ++ restW r' = x ++ restW r := by
  unfold feed at h
  split at h
  · cases h
  · cases h; rfl
  · cases h; simp [restW, Tok.w, repL]
  · cases h; simp only [restW, Tok.w, repL, List.append_assoc]
  · cases h; simp only [restW, Tok.w, List.append_assoc]
  · rename_i b t r
    have ht := t.first_ok b
    split at h
    · rename_i e hf
      cases h
      rw [hf] at ht
      simp only [restW, Tok.w, ht, orR, List.append_nil, List.append_assoc]
    · rename_i e g t' hf
      cases h
      rw [hf] at ht
      simp only [restW, Tok.w, ht, orR, addTok_ok, List.append_assoc]

/-- A 1-block or a background block is waiting: take a background block into the window. -/
def lend (y : W) (r : List Tok) : W × List Tok :=
  match y, r with
  | [], .gap 1 :: r => (Dw, r)
  | [], .gap (n + 2) :: r => (Dw, .gap (n + 1) :: r)
  | y, r => (y, r)

theorem lend_ok (y : W) (r : List Tok) : (lend y r).1 ++ restW (lend y r).2 = y ++ restW r := by
  unfold lend
  split
  · simp [restW, Tok.w, repL]
  · simp [restW, Tok.w, repL]
  · rfl

/-- Push `q` on the rows, with the walls touching it if need be. -/
def grow : Nat → Pre → W → W → List Tok → Bool × Vw
  | 0, p, q, y, r => (false, ⟨p, q ++ y, r⟩)
  | f + 1, p, q, y0, r0 =>
    match lend y0 r0 with
    | (y, r) => match push p q y with
      | some (p', x') => (true, ⟨p', x', r⟩)
      | none =>
        match block y 0 with
        | some (k, y') =>
          if k ≠ 3 ∧ k % 2 = 1 then grow f p (q ++ ones k [false]) y' r
          else (false, ⟨p, q ++ y, r⟩)
        | none =>
          match feed y r with
          | some (y, r) => grow f p q y r
          | none => (false, ⟨p, q ++ y, r⟩)

theorem grow_ok : ∀ (f : Nat) (p : Pre) (q y : W) (r : List Tok), (grow f p q y r).2.w = p.w ++ (q ++ (y ++ restW r))
  | 0, p, q, y, r => by simp [grow, Vw.w]
  | f + 1, p, q, y0, r0 => by
    have hl := lend_ok y0 r0
    unfold grow
    split
    rename_i y r he
    rw [he] at hl
    rw [← hl]
    split
    · rename_i p' x' hp
      have := push_ok hp
      show p'.w ++ (x' ++ restW r) = _
      rw [← List.append_assoc, this]; simp
    · split
      · rename_i k y' hb
        split
        · rw [grow_ok f, block_ok0 hb]; simp
        · simp [Vw.w]
      · split
        · rename_i y' r' hf
          rw [grow_ok f, feed_ok hf]
        · simp [Vw.w]

/-- From a block with an odd phase jump (the end of `q`) on to the next one, unless background comes first. -/
def pair : Nat → W → W → List Tok → Bool × W × W × List Tok
  | 0, q, y, r => (false, q, y, r)
  | f + 1, q, y, r =>
    match block y 0 with
    | some (k, y') =>
      if k = 3 then (false, q, y, r)
      else if k % 2 = 0 then (true, q ++ ones k [false], y', r)
      else pair f (q ++ ones k [false]) y' r
    | none =>
      match r with
      | [] => (false, q, y, r)
      | .gap _ :: _ => (false, q, y, r)
      | r => match feed y r with
        | some (y, r) => pair f q y r
        | none => (false, q, y, r)

theorem pair_ok : ∀ (f : Nat) (q y : W) (r : List Tok),
    (pair f q y r).2.1 ++ ((pair f q y r).2.2.1 ++ restW (pair f q y r).2.2.2) = q ++ (y ++ restW r)
  | 0, q, y, r => rfl
  | f + 1, q, y, r => by
    unfold pair
    split
    · rename_i k y' hb
      split
      · rfl
      · split
        · rw [block_ok0 hb]; simp
        · rw [pair_ok f, block_ok0 hb]; simp
    · split
      · rfl
      · rfl
      · split
        · rename_i hf
          rw [pair_ok f, feed_ok hf]
        · rfl

/-- Up to the next background block (`acc`: the cells before, last one first). -/
def piece : W → W → W × W
  | [], acc => (acc.reverse, [])
  | true :: true :: true :: false :: w, false :: acc => ((false :: acc).reverse, true :: true :: true :: false :: w)
  | a :: w, acc => piece w (a :: acc)

theorem piece_ok (w acc : W) : (piece w acc).1 ++ (piece w acc).2 = acc.reverse ++ w := by
  fun_induction piece w acc with
  | case1 => simp
  | case2 => rfl
  | case3 _ _ _ _ ih => rw [ih]; simp

/-- The words of `x` and the background before each (last one first), and what is left. -/
def pieces : Nat → W → List (Nat × W) → List (Nat × W) × W
  | 0, x, acc => (acc, x)
  | f + 1, x, acc =>
    match strip x 0 with
    | (a, []) => ((a, []) :: acc, [])
    | (a, y) => match piece y [] with
      | (w, z) => pieces f z ((a, w) :: acc)

def putBack : List (Nat × W) → List Tok → List Tok
  | [], r => r
  | (a, []) :: ps, r => putBack ps (addTok a r)
  | (a, w) :: ps, r => putBack ps (addTok a (.word w :: r))

def pieceW : List (Nat × W) → W → W
  | [], y => y
  | (a, w) :: ps, y => pieceW ps (repL a ++ (w ++ y))

theorem putBack_ok : ∀ (ps : List (Nat × W)) (r : List Tok), restW (putBack ps r) = pieceW ps (restW r)
  | [], _ => rfl
  | (a, []) :: ps, r => by rw [putBack, putBack_ok ps, addTok_ok]; rfl
  | (a, b :: w) :: ps, r => by
    rw [putBack, putBack_ok ps, addTok_ok]
    · rfl
    · simp

theorem pieces_ok : ∀ (f : Nat) (x : W) (acc : List (Nat × W)) (y : W),
    pieceW (pieces f x acc).1 ((pieces f x acc).2 ++ y) = pieceW acc (x ++ y)
  | 0, _, _, _ => rfl
  | f + 1, x, acc, y => by
    have hs := strip_ok x 0
    rw [repL0, List.nil_append] at hs
    unfold pieces
    split
    · rename_i a h
      rw [h] at hs
      rw [← hs]; simp [pieceW]
    · rename_i a z _ h
      rw [h] at hs
      split
      rename_i w u hp
      have := piece_ok z []
      rw [hp] at this
      simp only [List.reverse_nil, List.nil_append] at this
      rw [pieces_ok f, ← hs, ← this]; simp [pieceW]

/-- A word goes back to the frozen part, cut at its background blocks. -/
def freeze (f : Nat) (x : W) (rest : List Tok) : List Tok :=
  match pieces f x [] with
  | (ps, []) => putBack ps rest
  | (ps, y) => putBack ps (.word y :: rest)

theorem freeze_ok (f : Nat) (x : W) (rest : List Tok) : restW (freeze f x rest) = x ++ restW rest := by
  have h := pieces_ok f x [] (restW rest)
  unfold freeze
  split
  · rename_i hp; rw [hp] at h; rw [putBack_ok]; exact h
  · rename_i hp; rw [hp] at h; rw [putBack_ok]; exact h

/-- Move what the head has passed to the rows, what lies behind the runner to the frozen part. -/
def norm : Nat → Vw → Vw
  | 0, v => v
  | f + 1, ⟨p0, x0, rest⟩ =>
    match strip x0 0 with
    | (a, []) =>
      match rest with
      | [] => ⟨p0.add a, [], []⟩
      | .gap n :: r => norm f ⟨(p0.add a).add n, [], r⟩
      | .word w :: r => norm f ⟨p0.add a, w, r⟩
      | .row b t :: r =>
        match p0.add a with
        | ⟨fw, k, []⟩ => norm f ⟨⟨fw, k, [⟨b, t, 0⟩]⟩, [], r⟩
        | ⟨fw, k, ⟨b', t', g⟩ :: gs⟩ =>
          if b' = b then norm f ⟨⟨fw, k, ⟨b, t'.join g t, 0⟩ :: gs⟩, [], r⟩
          else if b && g == 0 then
            match feed [] (.row b t :: r) with
            | some (x, r) => norm f ⟨⟨fw, k, ⟨b', t', g⟩ :: gs⟩, x, r⟩
            | none => ⟨⟨fw, k, ⟨b', t', g⟩ :: gs⟩, [], .row b t :: r⟩
          else norm f ⟨⟨fw, k, ⟨b, t, 0⟩ :: ⟨b', t', g⟩ :: gs⟩, [], r⟩
    | (a, x) =>
      match block x 0 with
      | none =>
        match feed x rest with
        | some (x, r) => norm f ⟨p0.add a, x, r⟩
        | none => ⟨p0.add a, x, rest⟩
      | some (k, y) =>
        if k % 2 = 1 then
          match grow 40 (p0.add a) (ones k [false]) y rest with
          | (true, v) => norm f v
          | (false, v) => v
        else match pair 100 (ones k [false]) y rest with
          | (true, q, y, r) => match grow 40 (p0.add a) q y r with
            | (true, v) => norm f v
            | (false, v) => v
          | (false, q, [], r) => ⟨p0.add a, q, r⟩
          | (false, q, y, r) => ⟨p0.add a, q, freeze y.length y r⟩

theorem norm_ok : ∀ (f : Nat) (v : Vw), (norm f v).w = v.w
  | 0, v => rfl
  | f + 1, ⟨p0, x0, rest⟩ => by
    have ih := norm_ok f
    have hs := strip_ok x0 0
    rw [repL0, List.nil_append] at hs
    have ha := p0.add_ok
    unfold norm
    split
    · rename_i a h
      rw [h] at hs
      have hv : Vw.w ⟨p0, x0, rest⟩ = (p0.add a).w ++ restW rest := by
        rw [ha]; simp only [Vw.w, ← hs, List.append_nil, List.append_assoc]
      rw [hv]
      split
      · simp [Vw.w, restW]
      · rw [ih]; simp only [Vw.w, Pre.add_ok, restW, Tok.w, List.nil_append, List.append_assoc]
      · rw [ih]; simp only [Vw.w, restW, Tok.w]
      · split
        · rename_i hp
          rw [ih, hp]; simp only [Vw.w, Pre.w_cons, Pre.w_nil, restW, Tok.w, repL0, List.append_nil, List.nil_append, List.append_assoc]
        · rename_i b t r _ fw k b' t' g gs hp
          rw [hp]
          split
          · rename_i hb
            subst hb
            rw [ih]; simp only [Vw.w, Pre.w_cons, join_w, restW, Tok.w, repL0, List.append_nil, List.nil_append, List.append_assoc]
          · split
            · split
              · rename_i hf
                have := feed_ok hf
                rw [ih]; simp only [Vw.w, this, List.nil_append]
              · simp [Vw.w]
            · rw [ih]; simp only [Vw.w, Pre.w_cons, restW, Tok.w, repL0, List.append_nil, List.nil_append, List.append_assoc]
    · rename_i a x _ h
      rw [h] at hs
      have hv : Vw.w ⟨p0, x0, rest⟩ = (p0.add a).w ++ (x ++ restW rest) := by
        rw [ha]; simp only [Vw.w, ← hs, List.append_assoc]
      rw [hv]
      split
      · split
        · rename_i hf
          rw [ih]; simp only [Vw.w, feed_ok hf]
        · rfl
      · rename_i k y hb
        have hb := block_ok0 hb
        rw [hb]
        split
        · have hg := grow_ok 40 (p0.add a) (ones k [false]) y rest
          split
          · rename_i hv; rw [hv] at hg; rw [ih, hg]; simp
          · rename_i hv; rw [hv] at hg; rw [hg]; simp
        · have hp := pair_ok 100 (ones k [false]) y rest
          split
          · rename_i q y r he
            rw [he] at hp
            have hg := grow_ok 40 (p0.add a) q y r
            simp only at hp
            split
            · rename_i hv; rw [hv] at hg; rw [ih, hg, hp]; simp
            · rename_i hv; rw [hv] at hg; rw [hg, hp]; simp
          · rename_i he
            rw [he] at hp
            simp only [List.nil_append] at hp
            simp only [Vw.w, hp]; simp
          · rename_i he
            rw [he] at hp
            simp only at hp
            simp only [Vw.w, freeze_ok, hp]; simp

/-! ## The turn, the front, one cycle -/

/-- How a turn or a pass of the front word ends. -/
inductive R3 where
  | ok (w : W) (n : Nat)
  | left | right | bad

/-- From the start of `x` in F to its start in D, turning inside `x`: the word afterwards. -/
def turn (x : W) : R3 :=
  match x with
  | true :: true :: false :: true :: z => .ok (true :: true :: true :: false :: z) 8
  | true :: true :: true :: true :: false :: true :: z => .ok (true :: false :: true :: true :: true :: false :: z) 14
  | true :: true :: true :: false :: false :: true :: z => .ok (true :: true :: true :: true :: true :: false :: z) 12
  | [true, true, false] => .right
  | false :: _ => .left
  | x => match run .lD false false FUEL [] x .F 0 with
    | .done _ (_ :: y) n => .ok (true :: y) n
    | .left => .left
    | .right => .right
    | _ => .bad

/-- The same at the right end of the tape. -/
def turnE (x : W) : R3 :=
  match run .lD false true FUEL [] x .F 0 with
  | .done _ (_ :: y) n => .ok (true :: y) n
  | .left => .left
  | .right => .right
  | _ => .bad

/-- `X` becomes `Z` in one turn of `n` steps. -/
def Turn (X Z : Tape) (n : Nat) : Prop :=
  ∃ Y : Tape, cons true Y = Z ∧ ∀ L, steps tr n ⟨L, X, .F⟩ = some ⟨L, cons false Y, .D⟩

theorem turn_ok {x x' : W} {n : Nat} (h : turn x = .ok x' n) (R : Tape) : Turn (app x R) (app x' R) n := by
  unfold turn at h
  split at h
  · cases h; exact ⟨_, rfl, fun _ => rfl⟩
  · cases h; exact ⟨_, rfl, fun _ => rfl⟩
  · cases h; exact ⟨_, rfl, fun _ => rfl⟩
  · cases h
  · cases h
  · split at h
    · rename_i a y m hr
      cases h
      refine ⟨app y R, rfl, fun L => ?_⟩
      obtain ⟨j, q, f1, f2, f3⟩ := run_ok (L := L) (R := R) nofalse nofalse _ _ _ _ _ _ _ _ hr
      obtain ⟨rfl, rfl, z, hz⟩ := hit_lD f2
      cases hz
      rw [f1, Nat.zero_add]; exact f3
    · cases h
    · cases h
    · cases h

theorem turnE_ok {x x' : W} {n : Nat} (h : turnE x = .ok x' n) : Turn (app x blank) (app x' blank) n := by
  unfold turnE at h
  split at h
  · rename_i a y m hr
    cases h
    refine ⟨app y blank, rfl, fun L => ?_⟩
    obtain ⟨j, q, f1, f2, f3⟩ := run_ok (L := L) (R := blank) nofalse (fun _ => rfl) _ _ _ _ _ _ _ _ hr
    obtain ⟨rfl, rfl, z, hz⟩ := hit_lD f2
    cases hz
    rw [f1, Nat.zero_add]; exact f3
  · cases h
  · cases h
  · cases h

/-- `n` more pieces for the window (`acc`: the pieces so far, last one first). -/
def feeds : Nat → List Tok → List W → List W × List Tok
  | 0, r, acc => (acc, r)
  | n + 1, r, acc =>
    match feed [] r with
    | some (w, r) => feeds n r (w :: acc)
    | none => (acc, r)

/-- `x` and the pieces. -/
def glue (x : W) : List W → W → W
  | [], y => x ++ y
  | w :: ws, y => glue x ws (w ++ y)

theorem glue_ok (x : W) : ∀ (ws : List W) (y : W), glue x ws y = glue x ws [] ++ y
  | [], y => by simp [glue]
  | w :: ws, y => by rw [glue, glue_ok x ws, glue, glue_ok x ws (w ++ [])]; simp

theorem feeds_ok (x : W) : ∀ (n : Nat) (r : List Tok) (acc : List W),
    glue x (feeds n r acc).1 [] ++ restW (feeds n r acc).2 = glue x acc [] ++ restW r
  | 0, _, _ => rfl
  | n + 1, r, acc => by
    unfold feeds
    split
    · rename_i w r' hf
      rw [feeds_ok x n, glue, glue_ok x acc (w ++ [])]
      have := feed_ok hf
      simp only [List.nil_append] at this
      rw [← this]; simp
    · rfl

/-- The turn, with as much of the frozen part as it needs. -/
def doTurn : Nat → Nat → W → List Tok → Option (W × List Tok × Nat)
  | 0, _, _, _ => none
  | f + 1, m, x, rest =>
    match turn x with
    | .ok y n => some (y, rest, n)
    | .right =>
      match rest with
      | [] => match turnE x with
        | .ok y n => some (y, [], n)
        | _ => none
      | rest => match feeds m rest [] with
        | (ws, r) => doTurn f (2 * m) (glue x ws []) r
    | _ => none

theorem doTurn_ok : ∀ (f m : Nat) (x : W) (rest : List Tok) (x' : W) (r' : List Tok) (n : Nat),
    doTurn f m x rest = some (x', r', n) → Turn (app (x ++ restW rest) blank) (app (x' ++ restW r') blank) n
  | 0, _, _, _, _, _, _, h => by simp [doTurn] at h
  | f + 1, m, x, rest, x', r', n, h => by
    unfold doTurn at h
    split at h
    · rename_i ht
      cases h
      rw [app_append, app_append]; exact turn_ok ht _
    · split at h
      · split at h
        · rename_i ht
          cases h
          simp only [restW, List.append_nil]
          exact turnE_ok ht
        · cases h
      · split at h
        rename_i ws r hf
        have := feeds_ok x m rest []
        rw [hf] at this
        have h := doTurn_ok f _ _ _ _ _ _ h
        rw [this] at h
        simpa [glue] using h
    · cases h

/-- The front word passed through. -/
def cyc0 (w : W) : R3 :=
  match w with
  | [] => .ok [] 6
  | [true, false] => .ok [true, true, false] 1
  | w => match run .rF true false FUEL [true] w .F 0 with
    | .done l _ n => match run .gF true false FUEL l [false] .D n with
      | .done _ r m => match dl1 r with
        | some u => .ok u m
        | none => .bad
      | _ => .bad
    | .right => .right
    | _ => .bad

/-- The front word `w` becomes `v` in a cycle that passes through it. -/
def Front (w v : W) (n : Nat) : Prop := ∃ (L1 : Tape) (a b : Nat), n ≤ a + b ∧
  (∀ X, steps tr a ⟨G0, app w X, .F⟩ = some ⟨L1, X, .F⟩) ∧
  ∀ Y, steps tr b ⟨L1, cons false Y, .D⟩ = some ⟨G0, app v (cons true Y), .F⟩

theorem G0_eq : G0 = cons true (cons false (cons false blank)) := by
  unfold G0; rw [cons_false_blank, cons_false_blank]

theorem front_nil : Front [] [] 6 :=
  ⟨G0, 0, 6, by omega, fun _ => rfl, fun Y => by rw [G0_eq]; rfl⟩

theorem cyc0_ok {w v : W} {n : Nat} (h : cyc0 w = .ok v n) : Front w v n := by
  have key : ∀ {l r : W} {n m : Nat} {r' u : W} {l' : W}, run .rF true false FUEL [true] w .F 0 = .done l r n →
      run .gF true false FUEL l [false] .D n = .done l' r' m → dl1 r' = some u → Front w u m := by
    intro l r n m r' u l' h1 h2 h3
    have k1 := fun X => run_ok (L := blank) (R := X) (fun _ => rfl) nofalse _ _ _ _ _ _ _ _ h1
    have k2 := fun X => run_ok (L := blank) (R := X) (fun _ => rfl) nofalse _ _ _ _ _ _ _ _ h2
    obtain ⟨j1, q1, e1, e2, -⟩ := k1 blank
    obtain ⟨j2, q2, e3, e4, -⟩ := k2 blank
    refine ⟨app l blank, j1, j2, by omega, fun X => ?_, fun Y => ?_⟩
    · obtain ⟨j, q, f1, f2, f3⟩ := k1 X
      have : j = j1 := by omega
      subst this
      obtain ⟨rfl, rfl⟩ := hit_rF f2
      exact f3
    · obtain ⟨j, q, f1, f2, f3⟩ := k2 Y
      have : j = j2 := by omega
      subst this
      obtain ⟨hl, rfl⟩ := hit_gF f2
      rw [hl, dl1_ok h3, app_append] at f3
      exact f3
  unfold cyc0 at h
  split at h
  · cases h; exact front_nil
  · cases h
    refine ⟨cons true (cons true G0), 2, 15, by omega, fun _ => rfl, fun Y => ?_⟩
    have hb : blank 0 = false := rfl
    simp [steps, TM.step, tr, G0, app, hb, tail_blank, cons_false_blank]
  · split at h
    · rename_i h1
      split at h
      · rename_i h2
        split at h
        · rename_i h3
          cases h
          exact key h1 h2 h3
        · cases h
      · cases h
    · cases h
    · cases h

/-- A cycle that turns inside the front word. -/
def turn0 (w : W) : R3 :=
  match w with
  | [] => .right
  | [true, false] => .right
  | w => match run .gF true false FUEL [true] w .F 0 with
    | .done _ r n => .ok r n
    | .right => .right
    | _ => .bad

theorem turn0_ok {w v : W} {n : Nat} (h : turn0 w = .ok v n) (X : Tape) :
    steps tr n ⟨G0, app w X, .F⟩ = some ⟨G0, app v X, .F⟩ := by
  unfold turn0 at h
  split at h
  · cases h
  · cases h
  · split at h
    · rename_i hr
      cases h
      obtain ⟨j, q, f1, f2, f3⟩ := run_ok (L := blank) (R := X) (fun _ => rfl) nofalse _ _ _ _ _ _ _ _ hr
      obtain ⟨hl, rfl⟩ := hit_gF f2
      rw [f1, Nat.zero_add]
      rw [hl] at f3; exact f3
    · cases h
    · cases h

/-- The machine at a sweep start with the finite tape `w` right of the leftmost 1. -/
def den (w : W) : Cfg S := ⟨G0, app w blank, .F⟩

/-- **One cycle**: front word, rows, turn. -/
theorem cycle {fw v v' : W} {a k k' n m : Nat} {ss ss' : List Seg} {x x' : W} (hf : Front fw v n) (hv : v = v' ++ repL a)
    (hr : rows (k + a) ss = some (k', ss')) (ht : Turn (app x blank) (app x' blank) m) :
    Go (n + 2 * cellsR k ss + m) (den (fw ++ wordR k ss ++ x)) (den (v' ++ wordR k' ss' ++ x')) := by
  obtain ⟨u, ⟨f, g, a1, b1, hn1, r1, r2, r3⟩, hu⟩ := rows_ok ss k a k' ss' hr
  obtain ⟨L1, a0, b0, hn0, s1, s2⟩ := hf
  obtain ⟨Y, t1, t2⟩ := ht
  refine ⟨a0 + a1 + m + b1 + b0, by omega, ?_⟩
  have e1 : app (fw ++ wordR k ss ++ x) blank = app fw (app (wordR k ss) (app x blank)) := by simp only [app_append]
  have e2 : app (v' ++ wordR k' ss' ++ x') blank = app v (cons true (g Y)) := by
    rw [r3, t1, hv, ← hu]; simp only [app_append]
  show steps tr _ ⟨G0, _, .F⟩ = some ⟨G0, _, .F⟩
  rw [e1, e2]
  exact steps_seq tr (steps_seq tr (steps_seq tr (steps_seq tr (s1 _) (r1 L1 _)) (t2 _)) (r2 L1 Y)) (s2 _)

/-- Trailing background blocks of a reversed word. -/
def trailR : W → Nat → Nat × W
  | false :: true :: true :: true :: v, a => trailR v (a + 1)
  | v, a => (a, v.reverse)

theorem trailR_ok (v : W) (a : Nat) : (trailR v a).2 ++ repL (trailR v a).1 = v.reverse ++ repL a := by
  fun_induction trailR v a with
  | case1 a v ih => rw [ih]; simp [repL, Dw]
  | case2 => rfl

def trail (v : W) : Nat × W :=
  match v with
  | [] => (0, [])
  | v => trailR v.reverse 0

theorem trail_ok (v : W) : v = (trail v).2 ++ repL (trail v).1 := by
  unfold trail
  split
  · rfl
  · rw [trailR_ok]; simp [repL]

/-- Move the first group of the rows to the front word. -/
def popFront (fw : W) (k : Nat) : List Seg → Option (W × Nat × List Seg)
  | [] => none
  | s :: ss =>
    match s.r.first with
    | (e, none) => some (fw ++ (repL k ++ e.w s.b), s.g, ss)
    | (e, some (g, t)) => some (fw ++ (repL k ++ e.w s.b), g, { s with r := t } :: ss)

theorem popFront_ok {fw fw' : W} {k k' : Nat} {ss ss' : List Seg} (h : popFront fw k ss = some (fw', k', ss')) :
    fw' ++ wordR k' ss' = fw ++ wordR k ss := by
  unfold popFront at h
  split at h
  · cases h
  · rename_i s ss
    have ht := s.r.first_ok s.b
    split at h
    · rename_i e hf
      cases h
      rw [hf] at ht
      simp [wordR, ht, orR]
    · rename_i e g t hf
      cases h
      rw [hf] at ht
      simp [wordR, ht, orR]

/-- The rows and the window go to the frozen part. -/
def thaw : List Seg → List Tok → List Tok
  | [], r => r
  | s :: gs, r => thaw gs (.row s.b s.r :: addTok s.g r)

theorem thaw_ok : ∀ (gs : List Seg) (fw : W) (k : Nat) (r : List Tok),
    Pre.w ⟨fw, k, []⟩ ++ restW (thaw gs r) = Pre.w ⟨fw, k, gs⟩ ++ restW r
  | [], _, _, _ => rfl
  | ⟨b, t, g⟩ :: gs, fw, k, r => by
    rw [thaw, thaw_ok gs, Pre.w_cons]
    simp only [restW, Tok.w, addTok_ok, List.append_assoc]

/-- The last group of the rows goes back to the window. -/
def back (v : Vw) : Option Vw :=
  match v.p.take with
  | some p => some ⟨p, Dw ++ v.x, v.rest⟩
  | none =>
    match v.p with
    | ⟨fw, k, ⟨b, r, g⟩ :: gs⟩ =>
      match r.last with
      | (none, e) => some ⟨⟨fw, k, gs⟩, e.w b ++ (repL g ++ v.x), v.rest⟩
      | (some (h, r'), e) => some ⟨⟨fw, k, ⟨b, r', h⟩ :: gs⟩, e.w b ++ (repL g ++ v.x), v.rest⟩
    | ⟨fw, k, []⟩ =>
      match v.x with
      | [] => match feed [] v.rest with
        | some (x, r) => some ⟨⟨fw ++ (repL k ++ x), 0, []⟩, [], r⟩
        | none => none
      | x => some ⟨⟨fw ++ (repL k ++ x), 0, []⟩, [], v.rest⟩

theorem back_ok {v v' : Vw} (h : back v = some v') : v'.w = v.w := by
  obtain ⟨p, x, rest⟩ := v
  unfold back at h
  split at h
  · rename_i ht
    cases h
    simp only at ht
    simp only [Vw.w, Pre.take_ok ht, List.append_assoc]
  · split at h
    · rename_i fw k b r g gs hp
      simp only at hp
      subst hp
      have hl := r.last_ok b
      split at h
      · rename_i e he
        cases h
        rw [he] at hl
        simp only [Vw.w, Pre.w_cons, hl, orL, List.nil_append, List.append_assoc]
      · rename_i o r' e he
        cases h
        rw [he] at hl
        simp only [Vw.w, Pre.w_cons, hl, orL, List.append_assoc]
    · rename_i fw k hp
      simp only at hp
      subst hp
      split at h
      · rename_i hx
        simp only at hx
        subst hx
        split at h
        · rename_i hf
          cases h
          have := feed_ok hf
          simp only [List.nil_append] at this
          simp only [Vw.w, Pre.w_nil, repL0, List.append_nil, List.nil_append, List.append_assoc, this]
        · cases h
      · cases h
        simp only [Vw.w, Pre.w_nil, repL0, List.append_nil, List.nil_append, List.append_assoc]

/-- More of the tape for the front word. -/
def ahead (v : Vw) : Option Vw :=
  match v.p with
  | ⟨fw, k + 1, gs⟩ => some ⟨⟨fw ++ Dw, k, gs⟩, v.x, v.rest⟩
  | ⟨fw, 0, []⟩ =>
    match feed v.x v.rest with
    | some (x, r) => some ⟨⟨fw ++ x, 0, []⟩, [], r⟩
    | none => none
  | ⟨fw, 0, gs⟩ =>
    match popFront fw 0 gs.reverse with
    | some (fw, k, ss) => some ⟨⟨fw, k, ss.reverse⟩, v.x, v.rest⟩
    | none => none

theorem ahead_ok {v v' : Vw} (h : ahead v = some v') : v'.w = v.w := by
  obtain ⟨p, x, rest⟩ := v
  unfold ahead at h
  split at h
  · rename_i fw k gs hp
    simp only at hp
    subst hp
    cases h
    have hw : ∀ ss : List Seg, wordR (k + 1) ss = Dw ++ wordR k ss := by intro ss; cases ss <;> simp [wordR, repL]
    simp [Vw.w, Pre.w, hw]
  · rename_i fw hp
    simp only at hp
    subst hp
    split at h
    · rename_i hf
      cases h
      simp only [Vw.w, Pre.w_nil, repL0, List.append_nil, List.nil_append, List.append_assoc, feed_ok hf]
    · cases h
  · rename_i fw gs _ hp
    simp only at hp
    subst hp
    split at h
    · rename_i hf
      cases h
      have := popFront_ok hf
      simp only [Vw.w, Pre.w, List.reverse_reverse, this]
    · cases h

/-- One cycle; when a piece is too short for it, the tape is cut again and the cycle tried once more. -/
def one : Nat → Vw → Option (Vw × Nat)
  | 0, _ => none
  | f + 1, v =>
    match turn0 v.p.fw with
    | .ok w m => some (norm 1000000000 ⟨⟨[], 0, []⟩, w, addTok v.p.k (thaw v.p.segs (freeze v.x.length v.x v.rest))⟩, m)
    | _ =>
      match cyc0 v.p.fw with
      | .ok w n =>
        match trail w with
        | (a, w') =>
          let ss := v.p.segs.reverse
          match rows (v.p.k + a) ss with
          | none =>
            match popFront v.p.fw v.p.k ss with
            | none => none
            | some (fw, k, ss) => one f ⟨⟨fw, k, ss.reverse⟩, v.x, v.rest⟩
          | some (k, ss') =>
            match doTurn 30 1 v.x v.rest with
            | none => match back v with
              | none => none
              | some v => one f v
            | some (x, r, m) => some (norm 1000000000 ⟨⟨w', k, ss'.reverse⟩, x, r⟩, n + 2 * cellsR v.p.k ss + m)
      | _ => match ahead v with
        | none => none
        | some v => one f v

theorem one_ok : ∀ (f : Nat) (v v' : Vw) (n : Nat), one f v = some (v', n) → Go n (den v.w) (den v'.w)
  | 0, _, _, _, h => by simp [one] at h
  | f + 1, v, v', n, h => by
    have ih := one_ok f
    unfold one at h
    split at h
    · rename_i w m ht
      cases h
      refine ⟨_, Nat.le_refl _, ?_⟩
      rw [norm_ok]
      have e1 : v.w = v.p.fw ++ (repL v.p.k ++ restW (thaw v.p.segs (freeze v.x.length v.x v.rest))) := by
        have := thaw_ok v.p.segs v.p.fw v.p.k (freeze v.x.length v.x v.rest)
        rw [freeze_ok, Pre.w_nil, List.append_assoc] at this
        exact this.symm
      have := turn0_ok ht (app (repL v.p.k ++ restW (thaw v.p.segs (freeze v.x.length v.x v.rest))) blank)
      have e2 : Vw.w ⟨⟨[], 0, []⟩, w, addTok v.p.k (thaw v.p.segs (freeze v.x.length v.x v.rest))⟩ =
          w ++ (repL v.p.k ++ restW (thaw v.p.segs (freeze v.x.length v.x v.rest))) := by
        simp only [Vw.w, Pre.w_nil, repL0, List.nil_append, addTok_ok]
      rw [e1, e2]
      unfold den
      rw [app_append, app_append w]
      exact this
    · split at h
      · rename_i w n0 hc
        split at h
        rename_i a w' hw
        have hw' := trail_ok w
        rw [hw] at hw'
        dsimp only at h
        split at h
        · split at h
          · cases h
          · rename_i fw1 k1 ss1 hp
            have := ih _ _ _ h
            have e : Vw.w ⟨⟨fw1, k1, ss1.reverse⟩, v.x, v.rest⟩ = v.w := by
              have := popFront_ok hp
              simp only [Vw.w, Pre.w, List.reverse_reverse, this]
            rw [e] at this; exact this
        · rename_i k ss' hr
          split at h
          · split at h
            · cases h
            · rename_i hb
              rw [← back_ok hb]; exact ih _ _ _ h
          · rename_i x r m hd
            cases h
            have := cycle (cyc0_ok hc) hw' hr (doTurn_ok _ _ _ _ _ _ _ hd)
            rw [norm_ok]
            simpa only [Vw.w, Pre.w, List.reverse_reverse, List.append_assoc] using this
      · split at h
        · cases h
        · rename_i ha
          rw [← ahead_ok ha]; exact ih _ _ _ h

/-! ## Flights of the runner -/

/-- The runner's word. -/
def Rw : W := [true, true, false]

theorem turn_run (Z : W) : Turn (app (Rw ++ (Dw ++ Z)) blank) (app (Dw ++ (Rw ++ Z)) blank) 8 := by
  rw [app_append Rw]
  exact ⟨_, rfl, fun _ => rfl⟩

/-- One cycle of the runner. -/
theorem fly_one {k k' : Nat} {ss ss' : List Seg} (hr : rows k ss = some (k', ss')) (Z : W) :
    Go (2 * cellsR k ss) (den (wordR k ss ++ (Rw ++ (Dw ++ Z)))) (den (wordR k' ss' ++ (Dw ++ (Rw ++ Z)))) := by
  have := cycle (a := 0) (v := []) (v' := []) front_nil rfl hr (turn_run Z)
  exact this.mono (by omega)

/-- With no rows. -/
theorem fly0 : ∀ (n k : Nat) (Z : W),
    Go (n * (8 * k + 4 * (n - 1))) (den (repL k ++ (Rw ++ (repL n ++ Z)))) (den (repL (k + n) ++ (Rw ++ Z)))
  | 0, k, Z => ⟨0, by omega, by simp [repL, steps]⟩
  | n + 1, k, Z => by
    have h1 := fly_one (k := k) (ss := []) rfl (repL n ++ Z)
    have h2 := fly0 n (k + 1) Z
    have e : repL (k + 1) ++ (Rw ++ (repL n ++ Z)) = wordR k [] ++ (Dw ++ (Rw ++ (repL n ++ Z))) := by
      rw [repL_succ']; simp [wordR]
    rw [e] at h2
    have h3 := h1.trans h2
    rw [show k + (n + 1) = k + 1 + n by omega]
    refine Go.mono (by simpa [repL, wordR] using h3) ?_
    simp only [cellsR]
    cases n with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel]; grind

theorem rows_cells : ∀ (ss : List Seg) (k k' : Nat) (ss' : List Seg), rows k ss = some (k', ss') → cellsR k' ss' = cellsR k ss
  | [], k, k', ss', h => by cases h; rfl
  | s :: ss, k, k', ss', h => by
    unfold rows at h
    split at h
    · split at h
      · cases h
      · split at h
        · rename_i hr
          cases h
          have := rows_cells ss _ _ _ hr
          have e : cellsR (s.g + 1) ss = cellsR s.g ss + 4 := by cases ss <;> simp only [cellsR] <;> omega
          simp only [cellsR]; omega
        · cases h
    · split at h
      · rename_i hr
        cases h
        have := rows_cells ss _ _ _ hr
        simp only [cellsR]; omega
      · cases h

theorem cellsR_add (k a : Nat) (ss : List Seg) : cellsR (k + a) ss = cellsR k ss + 4 * a := by
  cases ss <;> simp only [cellsR] <;> omega

theorem bump_snoc (a : Nat) : ∀ (l : List Seg) (s : Seg), bump a (l ++ [s]) = l ++ [{ s with g := s.g + a }]
  | [], s => rfl
  | [t], s => rfl
  | t :: u :: l, s => by
    show t :: bump a (u :: l ++ [s]) = _
    rw [bump_snoc a (u :: l)]; rfl

theorem cells_snoc : ∀ (l : List Seg) (k : Nat) (s : Seg), cellsR k (l ++ [s]) = cellsR k l + s.r.len + 4 * s.g
  | [], k, s => rfl
  | t :: l, k, s => by
    show 4 * k + t.r.len + cellsR t.g (l ++ [s]) = _
    rw [cells_snoc l]; simp only [cellsR]; omega

theorem okR_snoc (a : Nat) : ∀ (l : List Seg) (s : Seg), okR (l ++ [{ s with g := s.g + a }]) = okR (l ++ [s])
  | [], s => rfl
  | [t], s => rfl
  | t :: u :: l, s => by
    show (_ && okR (u :: l ++ [_])) = (_ && okR (u :: l ++ [s]))
    rw [okR_snoc a (u :: l)]; rfl

/-- Two cycles with rows. -/
theorem fly_two {l : List Seg} {s : Seg} {k : Nat} (hok : okR (l ++ [s]) = true) (Z : W) :
    Go (4 * cellsR (k + 1) (l ++ [s])) (den (wordR (k + 1) (l ++ [s]) ++ (Rw ++ (repL 2 ++ Z))))
      (den (wordR k (l ++ [{ s with g := s.g + 3 }]) ++ (Rw ++ Z))) := by
  obtain ⟨g1, ss1, h1, h2⟩ := rows_two (l ++ [s]) k 1 (Nat.le_refl _) hok (by simp) (fun _ _ _ => by omega)
  have c1 := rows_cells _ _ _ _ h1
  have f1 := fly_one h1 (Dw ++ Z)
  -- the second cycle starts with the block left by the first behind the rows
  have key : ∀ (ss : List Seg), ss ≠ [] → wordR g1 ss ++ Dw = wordR g1 (bump 1 ss) := by
    intro ss hs
    obtain ⟨l', s', rfl⟩ : ∃ l' s', ss = l' ++ [s'] := ⟨ss.dropLast, ss.getLast hs, (List.dropLast_concat_getLast hs).symm⟩
    rw [bump_snoc, wordR_snoc, wordR_snoc]
    simp only [repL_add, List.append_assoc]; rfl
  have g2 : rows g1 ss1 = some (k, l ++ [{ s with g := s.g + 1 }]) := by rw [← bump_snoc]; exact h2
  obtain ⟨Y, t1, t2⟩ := turn_run Z
  have ht : Turn (app (Dw ++ (Rw ++ (Dw ++ Z))) blank) (app (Dw ++ (Dw ++ (Rw ++ Z))) blank) 18 := by
    refine ⟨app [true, true, false, true] Y, by rw [app_append, ← t1]; rfl, fun L => ?_⟩
    rw [app_append]
    have a1 : steps tr 6 ⟨L, app Dw (app (Rw ++ (Dw ++ Z)) blank), .F⟩ = some ⟨app Dw L, app (Rw ++ (Dw ++ Z)) blank, .F⟩ := rfl
    have a3 : steps tr 4 ⟨app Dw L, cons false Y, .D⟩ = some ⟨L, cons false (app [true, true, false, true] Y), .D⟩ := rfl
    exact steps_seq tr (steps_seq tr a1 (t2 _)) a3
  have f2 := cycle (a := 0) (v := []) (v' := []) front_nil rfl g2 ht
  have f3 := (f1.trans (f2.mono (b := 2 * cellsR g1 ss1) (by omega)))
  rw [c1] at f3
  have e1 : wordR k (l ++ [{ s with g := s.g + 3 }]) ++ (Rw ++ Z) =
      wordR k (l ++ [{ s with g := s.g + 1 }]) ++ (Dw ++ (Dw ++ (Rw ++ Z))) := by
    simp only [wordR_snoc, repL_add s.g, List.append_assoc]; rfl
  rw [e1]
  exact f3.mono (by omega)

/-- `2 m` cycles with rows. -/
theorem fly : ∀ (m : Nat) (l : List Seg) (s : Seg) (k : Nat) (Z : W), okR (l ++ [s]) = true →
    Go (m * (4 * cellsR (k + m) (l ++ [s]) + 16 * (m - 1))) (den (wordR (k + m) (l ++ [s]) ++ (Rw ++ (repL (2 * m) ++ Z))))
      (den (wordR k (l ++ [{ s with g := s.g + 3 * m }]) ++ (Rw ++ Z)))
  | 0, l, s, k, Z, _ => ⟨0, by omega, by simp [repL, steps]⟩
  | m + 1, l, s, k, Z, hok => by
    have f1 := fly_two (k := k + m) hok (repL (2 * m) ++ Z)
    have f2 := fly m l { s with g := s.g + 3 } k Z (by rw [okR_snoc]; exact hok)
    have f3 := f1.trans f2
    have e1 : repL (2 * (m + 1)) = repL 2 ++ repL (2 * m) := by rw [← repL_add]; congr 1; omega
    have e2 : ({ s with g := s.g + 3 * (m + 1) } : Seg) = { s with g := s.g + 3 + 3 * m } := by congr 1; omega
    rw [e1, e2, List.append_assoc]
    refine Go.mono f3 ?_
    have c1 : cellsR (k + m) (l ++ [{ s with g := s.g + 3 }]) = cellsR (k + m) (l ++ [s]) + 12 := by
      simp only [cells_snoc]; omega
    have c2 : cellsR (k + (m + 1)) (l ++ [s]) = cellsR (k + m) (l ++ [s]) + 4 := by
      rw [show k + (m + 1) = k + m + 1 by omega, cellsR_add]
    rw [c1, show k + m + 1 = k + (m + 1) by omega, c2]
    generalize cellsR (k + m) (l ++ [s]) = c
    cases m with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; grind

/-- One move: a flight if there is room for one, else one cycle. -/
def move (v : Vw) : Option (Vw × Nat) :=
  match v with
  | ⟨⟨[], k, segs⟩, [true, true, false], .gap n :: rest⟩ =>
    match segs with
    | [] => some (⟨⟨[], k + n, []⟩, Rw, rest⟩, n * (8 * k + 4 * (n - 1)))
    | s :: gs =>
      let m := min k (n / 2)
      let ss := (s :: gs).reverse
      if m ≠ 0 ∧ okR ss = true then
        some (⟨⟨[], k - m, { s with g := s.g + 3 * m } :: gs⟩, Rw, addTok (n - 2 * m) rest⟩, m * (4 * cellsR k ss + 16 * (m - 1)))
      else one 50 v
  | v => one 50 v

theorem move_ok {v v' : Vw} {n : Nat} (h : move v = some (v', n)) : Go n (den v.w) (den v'.w) := by
  unfold move at h
  split at h
  · rename_i k segs n rest
    split at h
    · cases h
      have := fly0 n k (restW rest)
      simpa only [Vw.w, Pre.w_nil, List.nil_append, restW, Tok.w, Rw] using this
    · rename_i s gs
      dsimp only at h
      split at h
      · rename_i hm
        obtain ⟨-, hok⟩ := hm
        cases h
        rw [List.reverse_cons] at hok
        have hk : k - min k (n / 2) + min k (n / 2) = k := by omega
        have := fly (min k (n / 2)) gs.reverse s (k - min k (n / 2)) (repL (n - 2 * min k (n / 2)) ++ restW rest) hok
        rw [hk, ← List.append_assoc (repL (2 * _)), ← repL_add, show 2 * min k (n / 2) + (n - 2 * min k (n / 2)) = n by omega] at this
        simpa only [Vw.w, Pre.w, List.nil_append, restW, Tok.w, addTok_ok, List.reverse_cons, Rw] using this
      · exact one_ok _ _ _ _ h
  · exact one_ok _ _ _ _ h

/-! ## The run -/

/-- Moves until `N` steps are reached. -/
def far (N : Nat) : Nat → Vw → Nat → Bool
  | 0, _, _ => false
  | f + 1, v, n =>
    if N ≤ n then true else
    match move v with
    | some (v, m) => far N f v (n + m)
    | none => false

theorem far_ok (N : Nat) {c : Cfg S} : ∀ (f : Nat) (v : Vw) (n : Nat), Go n c (den v.w) → far N f v n = true → ∃ c', steps tr N c = some c'
  | 0, _, _, _, h => by simp [far] at h
  | f + 1, v, n, hg, h => by
    unfold far at h
    split at h
    · rename_i hn
      obtain ⟨m, hm, hs⟩ := hg
      obtain ⟨d, rfl⟩ : ∃ d, m = N + d := ⟨m - N, by omega⟩
      exact steps_le tr hs
    · split at h
      · rename_i hm
        exact far_ok N f _ _ (hg.trans (move_ok hm)) h
      · cases h

/-- `j` sweep starts further. -/
def sweeps : Nat → W → Nat → Option (W × Nat)
  | 0, w, n => some (w, n)
  | j + 1, w, n =>
    match run .gF true true FUEL [true] w .F n with
    | .done _ r m => sweeps j r m
    | _ => none

theorem sweeps_ok {c : Cfg S} : ∀ (j : Nat) (w : W) (n : Nat) (w' : W) (n' : Nat), Go n c (den w) → sweeps j w n = some (w', n') → Go n' c (den w')
  | 0, w, n, w', n', hg, h => by cases h; exact hg
  | j + 1, w, n, w', n', hg, h => by
    unfold sweeps at h
    split at h
    · rename_i hr
      refine sweeps_ok j _ _ _ _ ?_ h
      obtain ⟨i, q, f1, f2, f3⟩ := run_ok (L := blank) (R := blank) (fun _ => rfl) (fun _ => rfl) _ _ _ _ _ _ _ _ hr
      obtain ⟨hl, rfl⟩ := hit_gF f2
      rw [hl] at f3
      exact (hg.trans ⟨i, Nat.le_refl _, f3⟩).mono (by omega)
    · cases h

/-- From blank tape in state `q`: `j` sweep starts on the machine, then the moves above. -/
def runs (q : S) (j N : Nat) : Bool :=
  match run .gF true true FUEL [] [] q 0 with
  | .done _ r n => match sweeps j r n with
    | some (w, n) => far N 1000000000000000 (norm 1000000 ⟨⟨[], 0, []⟩, w, []⟩) n
    | none => false
  | _ => false

theorem runs_ok {q : S} {j N : Nat} (h : runs q j N = true) : ∃ c, steps tr N (blankCfg q) = some c := by
  unfold runs at h
  split at h
  · rename_i l r n hr
    split at h
    · rename_i w m hs
      refine far_ok N _ _ _ ?_ h
      rw [norm_ok]
      have h0 : Go n (blankCfg q) (den r) := by
        obtain ⟨i, q', f1, f2, f3⟩ := run_ok (L := blank) (R := blank) (fun _ => rfl) (fun _ => rfl) _ _ _ _ _ _ _ _ hr
        obtain ⟨hl, rfl⟩ := hit_gF f2
        rw [hl] at f3
        exact ⟨i, by omega, f3⟩
      have := sweeps_ok j r n w m h0 hs
      simpa only [Vw.w, Pre.w_nil, repL0, restW, List.nil_append, List.append_nil] using this
    · cases h
  · cases h

end TM.WallRows
