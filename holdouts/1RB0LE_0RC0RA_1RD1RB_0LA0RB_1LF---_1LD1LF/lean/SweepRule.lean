import Machine
import TM.Tiling

/-!
# One sweep of 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF as a rule on units, proved for the machine

The tape, at a moment when the head stands in state A on a blank cell left of everything, is described by a list of
units `Item m u`: the text `(10)^u` followed by the end mark `m`.  The text is what the next sweep to the right
would write (`dec`), with `S` and `T` at the places where it would stop.  `sweep` is the rule: it sends a list of units
to the next one, or to `none` where it has no case.  `sweep_ok` says that the machine follows it, for all lists of
all lengths and units of all sizes.  `runs_of_invariant` and `not_halts` say what follows for halting.

The proof cuts the tape two cells after each mark. There the way back crosses with a fixed list of states (`Z.cr`)
and the next sweep to the right passes in a fixed state (`Z.q`), so each unit is a tile (`Step`, `Left`), and tiles
of size u and u + 3 differ by one more turn of a loop. The tiles were found by a search and are checked by `decide`.
-/

namespace H72026.Sweep

open TM TM.Tiling

/-! ## The word a right sweep writes -/

/-- Letters: the digits, and the two marks at which a right sweep stops (A on a 1, D on a 0). -/
inductive Sy where
  | o | i | S | T
  deriving DecidableEq, Repr

/-- States of the reader: the machine's states of a right sweep. `s0`-`s3` follow an `S` and insist on the cells
0011; `t0`, `t1` follow a `T`. -/
inductive Dq where
  | A | B | C | D | s0 | s1 | s2 | s3 | t0 | t1
  deriving DecidableEq, Repr

def dstep : Dq → Bool → Option (Sy × Dq)
  | .A, false => some (.i, .B)
  | .A, true => some (.S, .s0)
  | .B, false => some (.o, .C)
  | .B, true => some (.o, .A)
  | .C, false => some (.i, .D)
  | .C, true => some (.i, .B)
  | .D, false => some (.T, .t0)
  | .D, true => some (.o, .B)
  | .s0, false => some (.i, .s1)
  | .s1, false => some (.o, .s2)
  | .s2, true => some (.i, .s3)
  | .s3, true => some (.o, .A)
  | .t0, true => some (.S, .t1)
  | .t0, false => some (.i, .B)
  | .t1, true => some (.S, .A)
  | _, _ => none

def dec : Dq → List Bool → Option (List Sy × Dq)
  | q, [] => some ([], q)
  | q, a :: w =>
    match dstep q a with
    | none => none
    | some (c, q₁) =>
      match dec q₁ w with
      | none => none
      | some (o, q₂) => some (c :: o, q₂)

/-- One letter of output comes from one cell. -/
theorem dec_uncons {q q' : Dq} {w : List Bool} {c : Sy} {o : List Sy} (h : dec q w = some (c :: o, q')) :
    ∃ a v q₁, w = a :: v ∧ dstep q a = some (c, q₁) ∧ dec q₁ v = some (o, q') := by
  cases w with
  | nil => simp [dec] at h
  | cons a w =>
    cases hs : dstep q a with
    | none => simp [dec, hs] at h
    | some x =>
      obtain ⟨c', q₁⟩ := x
      cases hd : dec q₁ w with
      | none => simp [dec, hs, hd] at h
      | some y =>
        obtain ⟨o', q''⟩ := y
        simp [dec, hs, hd] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨a, w, q₁, rfl, hs, hd⟩

theorem dec_nil {q q' : Dq} {w : List Bool} (h : dec q w = some ([], q')) : w = [] ∧ q = q' := by
  cases w with
  | nil => simp [dec] at h; exact ⟨rfl, h⟩
  | cons a w =>
    cases hs : dstep q a with
    | none => simp [dec, hs] at h
    | some x => cases hd : dec x.2 w <;> simp [dec, hs, hd] at h

theorem dec_append {q q₁ q₂ : Dq} {v w : List Bool} {o₁ o₂ : List Sy} (h₁ : dec q v = some (o₁, q₁))
    (h₂ : dec q₁ w = some (o₂, q₂)) : dec q (v ++ w) = some (o₁ ++ o₂, q₂) := by
  induction v generalizing q o₁ with
  | nil => simp [dec] at h₁; obtain ⟨rfl, rfl⟩ := h₁; simpa using h₂
  | cons a v ih =>
    simp only [dec] at h₁
    cases hs : dstep q a with
    | none => simp [hs] at h₁
    | some x =>
      obtain ⟨c, q'⟩ := x
      cases hd : dec q' v with
      | none => simp [hs, hd] at h₁
      | some y =>
        obtain ⟨o, q''⟩ := y
        simp [hs, hd] at h₁
        obtain ⟨rfl, rfl⟩ := h₁
        simp [dec, hs, ih hd]

/-- Cutting the output cuts the input. -/
theorem dec_split {q q₂ : Dq} {w : List Bool} {o₁ o₂ : List Sy} (h : dec q w = some (o₁ ++ o₂, q₂)) :
    ∃ v v' q₁, w = v ++ v' ∧ v.length = o₁.length ∧ dec q v = some (o₁, q₁) ∧ dec q₁ v' = some (o₂, q₂) := by
  induction o₁ generalizing q w with
  | nil => exact ⟨[], w, q, rfl, rfl, rfl, h⟩
  | cons c o₁ ih =>
    obtain ⟨a, w, q', rfl, hs, hd⟩ := dec_uncons h
    obtain ⟨v, v', q₁, rfl, hl, h1, h2⟩ := ih hd
    exact ⟨a :: v, v', q₁, rfl, by simp [hl], by simp [dec, hs, h1], h2⟩

/-- The machine state behind a reader state. -/
def Dq.st : Dq → St
  | .A | .s0 | .t0 | .t1 => .A
  | .B | .s1 | .s3 => .B
  | .C | .s2 => .C
  | .D => .D

def Sy.bit : Sy → Bool
  | .i => true
  | _ => false

def plain (o : List Sy) : Bool := o.all fun c => c == .o || c == .i

/-- As long as no mark comes, the reader is the machine: it moves right over `w` and writes the output. -/
theorem right_sweep {q q' : Dq} {w : List Bool} {o : List Sy} (hp : plain o = true)
    (h : dec q w = some (o, q')) (l R : Tape) :
    steps o.length ⟨l, app w R, q.st⟩ = some ⟨app (o.map Sy.bit).reverse l, R, q'.st⟩ := by
  induction o generalizing q w l with
  | nil => obtain ⟨rfl, rfl⟩ := dec_nil h; rfl
  | cons c o ih =>
    obtain ⟨a, w, q₁, rfl, hs, hd⟩ := dec_uncons h
    simp only [plain, List.all_cons, Bool.and_eq_true] at hp
    have h1 : steps 1 ⟨l, app (a :: w) R, q.st⟩ = some ⟨cons c.bit l, app w R, q₁.st⟩ := by
      cases q <;> cases a <;> simp [dstep] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;>
        first
        | (exfalso; revert hp; simp; done)
        | (simp [steps, TM.steps, TM.step, trans, Dq.st, Sy.bit])
    have h3 := steps_seq trans h1 (ih (by simpa [plain] using hp.2) hd (cons c.bit l))
    rw [List.length_cons, Nat.add_comm]
    simpa [steps, ← app_app] using h3

/-! ## Powers of a pair -/

def alt {α : Type} (x y : α) : Nat → List α
  | 0 => []
  | n + 1 => x :: y :: alt x y n

theorem alt_add {α : Type} (x y : α) (m n : Nat) : alt x y (m + n) = alt x y m ++ alt x y n := by
  induction m with
  | zero => simp [alt]
  | succ m ih => rw [Nat.succ_add]; simp [alt, ih]

def rpt {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n + 1 => w ++ rpt w n

theorem rpt_alt {α : Type} (x y : α) (k : Nat) : rpt (alt x y 3) k = alt x y (3 * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rpt, ih, ← alt_add]; congr 1; omega

abbrev bits := alt true false
abbrev pairs := alt Sy.i Sy.o

/-! ## Tiles of the way back -/

/-- One cell on the way back (near side = right): crossing states on its right, cell before, cell after, crossing
states on its left. -/
def tbl : List (Trans St) := [
  ([.A], true, false, [.E]),
  ([.A, .B, .D, .B, .F], false, true, [.D]),
  ([.A, .B, .D, .B, .F], true, true, [.E, .A, .D]),
  ([.A, .B, .D, .B, .F, .A, .E], false, true, [.D, .B, .F]),
  ([.A, .B, .F], false, true, [.F]),
  ([.A, .B, .F], true, false, [.E, .A, .F, .A, .E]),
  ([.D], false, false, [.A]),
  ([.D, .B, .F], true, true, [.D]),
  ([.D, .B, .F, .B, .A], true, false, [.D, .C, .E]),
  ([.D, .B, .F, .B, .F], true, false, [.D, .C, .F, .A, .E]),
  ([.D, .C, .E], false, true, [.A, .B, .F]),
  ([.D, .C, .F, .A, .E], false, false, [.A, .B, .D, .B, .F, .A, .E]),
  ([.D, .C, .F, .A, .E], false, true, [.A, .B, .D, .B, .F]),
  ([.E], false, false, [.F, .A, .E]),
  ([.E], false, true, [.F]),
  ([.E, .A, .D], false, false, [.F, .B, .A]),
  ([.E, .A, .F, .A, .E], false, true, [.F, .B, .D, .B, .F]),
  ([.F], false, true, [.D]),
  ([.F], true, false, [.F, .A, .E]),
  ([.F], true, true, [.F]),
  ([.F, .A, .E], false, true, [.D, .B, .F]),
  ([.F, .A, .E], true, true, [.F, .B, .F]),
  ([.F, .A, .E, .A, .D], false, false, [.D, .B, .F, .B, .A]),
  ([.F, .A, .E, .A, .E], false, true, [.D, .B, .F, .B, .F]),
  ([.F, .B, .A], true, false, [.F, .A, .E, .A, .E]),
  ([.F, .B, .D, .B, .F], true, true, [.F, .A, .E, .A, .D]),
  ([.F, .B, .F], false, false, [.D, .C, .F, .A, .E])]

theorem tbl_ok : checkAllL trans tbl = true := by decide

/-- `Seg c q v w o c' q'`: the way back turns the text `v` into `w`, crossing its right end with the states `c` and
its left end with `c'`; the next right sweep, coming into `w` in state `q'`, writes `o` and leaves in state `q`. -/
def Seg (c : List St) (q : Dq) (v w : List Bool) (o : List Sy) (c' : List St) (q' : Dq) : Prop :=
  Path tbl c v.reverse w.reverse c' ∧ dec q' w = some (o, q)

theorem Seg.append {c c₁ c₂ : List St} {q q₁ q₂ : Dq} {u u' v v' : List Bool} {o o' : List Sy}
    (h₂ : Seg c q v v' o' c₁ q₁) (h₁ : Seg c₁ q₁ u u' o c₂ q₂) : Seg c q (u ++ v) (u' ++ v') (o ++ o') c₂ q₂ :=
  ⟨by simpa using h₂.1.append h₁.1, dec_append h₁.2 h₂.2⟩

theorem Seg.nil (c : List St) (q : Dq) : Seg c q [] [] [] c q := ⟨.nil _, rfl⟩

theorem Seg.loop {c : List St} {q : Dq} {v w : List Bool} {o : List Sy} (h : Seg c q v w o c q) :
    ∀ k, Seg c q (rpt v k) (rpt w k) (rpt o k) c q
  | 0 => .nil c q
  | k + 1 => (Seg.loop h k).append h

/-- Follow the table over given cells. -/
def walk : List St → List Bool → List Bool → Option (List St)
  | c, [], [] => some c
  | c, a :: v, b :: w =>
    match tbl.find? fun t => t.1 == c && t.2.1 == a && t.2.2.1 == b with
    | none => none
    | some t => walk t.2.2.2 v w
  | _, _, _ => none

theorem walk_path : ∀ {v w : List Bool} {c c' : List St}, walk c v w = some c' → Path tbl c v w c'
  | [], [], c, c', h => by simp [walk] at h; subst h; exact .nil _
  | [], _ :: _, _, _, h => by simp [walk] at h
  | _ :: _, [], _, _, h => by simp [walk] at h
  | a :: v, b :: w, c, c', h => by
    simp only [walk] at h
    cases hf : tbl.find? fun t => t.1 == c && t.2.1 == a && t.2.2.1 == b with
    | none => simp [hf] at h
    | some t =>
      simp only [hf] at h
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      obtain ⟨t1, t2, t3, t4⟩ := t
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
      exact .cons hm (walk_path h)

def segB (c : List St) (q : Dq) (v w : List Bool) (o : List Sy) (c' : List St) (q' : Dq) : Bool :=
  walk c v.reverse w.reverse == some c' && dec q' w == some (o, q)

theorem Seg.of {c c' : List St} {q q' : Dq} {v w : List Bool} {o : List Sy} (h : segB c q v w o c' q' = true) :
    Seg c q v w o c' q' := by
  simp only [segB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨walk_path h.1, h.2⟩

/-- A tile with a loop in the middle: all sizes u₀ + 3k at once. -/
theorem Seg.family {c c' cl : List St} {q q' ql : Dq} {a b i j : Nat} {pre tl wa wl wb : List Bool} {p r : List Sy}
    (h₁ : segB cl ql (pre ++ bits a) wa (p ++ pairs i) c' q' = true)
    (h₂ : segB cl ql (bits 3) wl (pairs 3) cl ql = true)
    (h₃ : segB c q (bits b ++ tl) wb (pairs j ++ r) cl ql = true) (k : Nat) :
    ∃ w, Seg c q (pre ++ bits (a + b + 3 * k) ++ tl) w (p ++ pairs (i + j + 3 * k) ++ r) c' q' := by
  have h := ((Seg.of h₃).append ((Seg.of h₂).loop k)).append (Seg.of h₁)
  rw [rpt_alt, rpt_alt] at h
  refine ⟨wa ++ (rpt wl k ++ wb), ?_⟩
  have e1 : pre ++ bits (a + b + 3 * k) ++ tl = pre ++ bits a ++ (bits (3 * k) ++ (bits b ++ tl)) := by
    rw [show a + b + 3 * k = a + (3 * k + b) by omega]; simp [alt_add]
  have e2 : p ++ pairs (i + j + 3 * k) ++ r = p ++ pairs i ++ (pairs (3 * k) ++ (pairs j ++ r)) := by
    rw [show i + j + 3 * k = i + (3 * k + j) by omega]; simp [alt_add]
  rw [e1, e2]; exact h

/-! ## Units and the rule -/

/-- End marks of a unit: boundary, `S`, `T S S`, and the `T` at the right end of the tape. -/
inductive Mark where
  | I | S | T | E
  deriving DecidableEq, Repr

structure Item where
  m : Mark
  u : Nat
  deriving DecidableEq, Repr

def Mark.txt : Mark → List Sy
  | .I => [.o]
  | .S => [.S]
  | .T => [.i, .T, .S, .S]
  | .E => [.i, .T]

/-- The word of a list of units. -/
def enc : List Item → List Sy
  | [] => []
  | ⟨m, u⟩ :: r => pairs u ++ m.txt ++ enc r

/-- What the way back can be doing two cells after a mark: P (the mark becomes `S`: `P3`; or stays: `P6`), Q, R, F;
or just left of the stop: `S`, `T`, or `E` at the right end. -/
inductive Z where
  | P3 | P6 | Q | R | F | S | T | E
  deriving DecidableEq, Repr

namespace Z

/-- Crossing states of the way back. -/
def cr : Z → List St
  | P3 => [.F] | P6 => [.F, .B, .F] | Q => [.D, .C, .F, .A, .E] | R => [.E] | F => [.D, .C, .E]
  | S => [.E] | T => [.A] | E => [.A, .B, .F]
/-- State of the next right sweep. -/
def q : Z → Dq
  | S => .A | F => .s0 | _ => .B
/-- End of the text left of the cut. -/
def tl : Z → List Bool
  | S => [] | T => [true] | E => [true] | _ => [false]
def r : Z → List Sy
  | F => [.S] | S => [] | _ => [.i]
def pre : Z → List Sy
  | P3 => [.o, .S] | P6 => [.o, .i, .o, .i, .o, .o] | Q => [.o, .i, .o, .i, .o, .o] | R => [.o, .i, .o, .o] | _ => []
/-- How far the mark moves, in units. -/
def g : Z → Nat
  | P3 => 1 | P6 => 3 | Q => 3 | R => 2 | _ => 0
def mk : Z → Mark
  | P3 => .S | F => .S | _ => .I
/-- The five that stand at a mark. -/
def inner : Z → Bool
  | S => false | T => false | E => false | _ => true

end Z

/-- P at a mark: it stays a boundary if the next unit is 0 mod 3 and not the last; else it becomes `S`. -/
def turn (us : List Nat) : Z :=
  match us with
  | u :: _ :: _ => if u % 3 = 0 ∧ 3 ≤ u then .P6 else .P3
  | _ => .P3

/-- The state at the left mark of a unit `u`, from the state at its right mark; `us` are the units further left. -/
def next (z : Z) (u : Nat) (us : List Nat) : Option Z :=
  match z, u % 3 with
  | .P3, 2 => some (turn us)
  | .P6, 0 => if 3 ≤ u then some .Q else none
  | .Q, 2 => some .R
  | .R, 2 => some .R
  | .Q, 0 => if 3 ≤ u then some (turn us) else none
  | .R, 0 => if 3 ≤ u then some (turn us) else none
  | .F, 0 => if 3 ≤ u then some .R else none
  | .S, 0 => if 3 ≤ u then some .R else none
  | .S, 1 => if 4 ≤ u then some (turn us) else none
  | .T, 1 => if 4 ≤ u then some (turn us) else none
  | .E, 2 => some .F
  | _, _ => none

/-- The last unit at the left end: it grows by the returned number; for 0 it shrinks by 3 and a new unit 5 is
written before it. -/
def atLeft (z : Z) (u : Nat) : Option Nat :=
  if u < 3 then none else
  match z, u % 3 with
  | .P3, 1 => some 2
  | .P3, 2 => some 0
  | .P3, 0 => some 1
  | .Q, 1 => some 1
  | .Q, 2 => some 2
  | .Q, 0 => some 0
  | .R, 1 => some 1
  | .R, 2 => some 2
  | .R, 0 => some 0
  | .S, 2 => some 1
  | .S, 0 => some 2
  | .S, 1 => some 0
  | .T, 2 => some 1
  | .T, 0 => some 2
  | .T, 1 => some 0
  | _, _ => none

/-- The way back over the units `us` (right to left). `z` is the state at the right end of the first of them; that
unit will get the mark `m` and grows by `g` on its right side. `acc` are the finished units to the right. -/
def back : Z → List Nat → Mark → Nat → List Item → Option (List Item)
  | _, [], _, _, _ => none
  | z, [u], m, g, acc =>
    match atLeft z u with
    | none => none
    | some 0 => some (⟨.I, 5⟩ :: ⟨m, u - 3 + g⟩ :: acc)
    | some (e + 1) => some (⟨m, u + e + 1 + g⟩ :: acc)
  | z, u :: v :: us, m, g, acc =>
    match next z u (v :: us) with
    | none => none
    | some z' => if z'.g ≤ u + g then back z' (v :: us) z'.mk z'.g (⟨m, u + g - z'.g⟩ :: acc) else none

/-- One sweep. The first argument collects the boundary units left of the stop. -/
def go : List Nat → List Item → Option (List Item)
  | us, ⟨.I, u⟩ :: r => go (u :: us) r
  | us, ⟨.S, u⟩ :: ⟨m, v⟩ :: r =>
    if v < 2 then none
    else if u = 0 then back .R us .T 1 (⟨m, v - 2⟩ :: r)
    else back .S (u :: us) .I 2 (⟨m, v - 2⟩ :: r)
  | us, ⟨.T, u⟩ :: ⟨m, v⟩ :: r =>
    if u = 1 then
      if turn us = .P6 then back .P6 us .I 3 (⟨m, v⟩ :: r) else back .P3 us .S 1 (⟨m, v + 2⟩ :: r)
    else back .T (u :: us) m (v + 2) r
  | us, [⟨.E, u⟩] => back .E (u :: us) .E 2 []
  | _, _ => none

def sweep (its : List Item) : Option (List Item) := go [] its

/-! ## The tiles, for all sizes -/

/-- The way back over a unit `u` from state `z` to state `z'`. (After `P3` the text always starts with 0 and `S`.) -/
def Step (z : Z) (u : Nat) (z' : Z) : Prop :=
  ∃ w, Path tbl z.cr (bits u ++ z.tl).reverse w.reverse z'.cr ∧
    ∀ wR O X g, (z = .P3 → ∃ O', O = .o :: .S :: O') → dec z.q wR = some (O, .t0) → z.r ++ O = pairs g ++ X →
      z'.g ≤ u + g → dec z'.q (w ++ wR) = some (z'.pre ++ pairs (u + g - z'.g) ++ X, .t0)

theorem step_of {z z' : Z} {u i : Nat} {w : List Bool}
    (h : Seg z.cr z.q (bits u ++ z.tl) w (z'.pre ++ pairs i ++ z.r) z'.cr z'.q) (hi : i + z'.g = u) : Step z u z' := by
  refine ⟨w, h.1, fun wR O X g _ hd e _ => ?_⟩
  have hn : u + g - z'.g = i + g := by omega
  rw [dec_append h.2 hd, hn, show pairs (i + g) = pairs i ++ pairs g from alt_add _ _ _ _]
  simp only [List.append_assoc, e]

theorem Step.one {z z' : Z} {u i : Nat} {w : List Bool}
    (h : segB z.cr z.q (bits u ++ z.tl) w (z'.pre ++ pairs i ++ z.r) z'.cr z'.q = true) (hi : i + z'.g = u) :
    Step z u z' := step_of (Seg.of h) hi

theorem Step.mk {z z' : Z} {a b i j u : Nat} {cl : List St} {ql : Dq} {wa wl wb : List Bool}
    (h₁ : segB cl ql (bits a) wa (z'.pre ++ pairs i) z'.cr z'.q = true)
    (h₂ : segB cl ql (bits 3) wl (pairs 3) cl ql = true)
    (h₃ : segB z.cr z.q (bits b ++ z.tl) wb (pairs j ++ z.r) cl ql = true) (k : Nat)
    (hu : a + b + 3 * k = u) (hi : i + j + 3 * k + z'.g = u) : Step z u z' := by
  obtain ⟨w, h⟩ := Seg.family (pre := []) h₁ h₂ h₃ k
  rw [hu] at h
  exact step_of (by simpa using h) hi

/-- P over a unit of size 2, first to `P6`, then to `P3`. -/
theorem sP3_P6_2 : Step .P3 2 .P6 := by
  refine ⟨[true, false, false, false, true], walk_path (by decide), ?_⟩
  intro wR O X g _ hd e hg
  simp only [Z.g] at hg
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  simp only [Z.r, alt, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
  subst e
  have h1 : dec Z.P6.q [true, false, false, false, true] = some ([.o, .i, .o, .i, .o], .B) := by decide
  rw [dec_append h1 hd]
  simp [Z.pre, Z.g, show 2 + (g + 1) - 3 = g by omega]

theorem sP3_P3_2 : Step .P3 2 .P3 := by
  refine ⟨[true, true, false, false, true], walk_path (by decide), ?_⟩
  intro wR O X g hP hd e _
  obtain ⟨O', rfl⟩ := hP rfl
  obtain ⟨a, v, q, rfl, h1, h2⟩ := dec_uncons hd
  have ha : a = true := by
    cases a with
    | true => rfl
    | false =>
      simp [Z.q, dstep] at h1; subst h1
      obtain ⟨b, v, q, rfl, h3, -⟩ := dec_uncons h2
      cases b <;> simp [dstep] at h3
  subst ha
  simp [Z.q, dstep] at h1; subst h1
  have h3 : dec .s3 (true :: v) = some (.o :: .S :: O', .t0) := by simp only [dec, dstep, h2]
  have h4 : dec Z.P3.q [true, true, false, false, true] = some ([.o, .S, .i, .o, .i], .s3) := by decide
  rw [dec_append h4 h3, show 2 + g - Z.P3.g = 1 + g by simp only [Z.g]; omega,
    show pairs (1 + g) = pairs 1 ++ pairs g from alt_add _ _ _ _]
  simp only [List.append_assoc, ← e]
  rfl

/-- The way back over the last unit `u`: it leaves on the left in state A, and the text then starts with
1, `p`, and `j` pairs. -/
def Left (z : Z) (u : Nat) (p : List Sy) (j : Nat) : Prop :=
  ∃ n w, Seg z.cr z.q (List.replicate n false ++ bits u ++ z.tl) w (p ++ pairs j ++ z.r) [.A] .B

theorem Left.mk {z : Z} {n a b i j u j' : Nat} {p : List Sy} {cl : List St} {ql : Dq} {wa wl wb : List Bool}
    (h₁ : segB cl ql (List.replicate n false ++ bits a) wa (p ++ pairs i) [.A] .B = true)
    (h₂ : segB cl ql (bits 3) wl (pairs 3) cl ql = true)
    (h₃ : segB z.cr z.q (bits b ++ z.tl) wb (pairs j ++ z.r) cl ql = true) (k : Nat)
    (hu : a + b + 3 * k = u) (hi : i + j + 3 * k = j') : Left z u p j' := by
  obtain ⟨w, h⟩ := Seg.family h₁ h₂ h₃ k
  rw [hu, hi] at h
  exact ⟨n, w, h⟩

theorem tP3_P3 (k : Nat) : Step .P3 (5 + 3 * k) .P3 :=
  Step.mk (a := 5) (b := 0) (i := 4) (j := 0) (cl := [.D]) (ql := .C)
    (wa := [true, true, false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tP3_P6 (k : Nat) : Step .P3 (5 + 3 * k) .P6 :=
  Step.mk (a := 5) (b := 0) (i := 2) (j := 0) (cl := [.D]) (ql := .C)
    (wa := [true, false, false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tP6_Q (k : Nat) : Step .P6 (3 + 3 * k) .Q :=
  Step.mk (a := 3) (b := 0) (i := 0) (j := 0) (cl := [.D, .C, .F, .A, .E]) (ql := .A)
    (wa := [false, true, false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem sQ_R_2 : Step .Q 2 .R :=
  Step.one (i := 0) (w := [false, false, true, true, false]) (by decide) (by decide)

theorem tQ_R (k : Nat) : Step .Q (5 + 3 * k) .R :=
  Step.mk (a := 4) (b := 1) (i := 2) (j := 1) (cl := [.D]) (ql := .C)
    (wa := [false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true, true, false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem sQ_P3_3 : Step .Q 3 .P3 :=
  Step.one (i := 2) (w := [true, true, false, false, true, true, false]) (by decide) (by decide)

theorem tQ_P3 (k : Nat) : Step .Q (6 + 3 * k) .P3 :=
  Step.mk (a := 5) (b := 1) (i := 4) (j := 1) (cl := [.D]) (ql := .C)
    (wa := [true, true, false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true, true, false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem sQ_P6_3 : Step .Q 3 .P6 :=
  Step.one (i := 0) (w := [true, false, false, false, true, true, false]) (by decide) (by decide)

theorem tQ_P6 (k : Nat) : Step .Q (6 + 3 * k) .P6 :=
  Step.mk (a := 5) (b := 1) (i := 2) (j := 1) (cl := [.D]) (ql := .C)
    (wa := [true, false, false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true, true, false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tR_R (k : Nat) : Step .R (2 + 3 * k) .R :=
  Step.mk (a := 2) (b := 0) (i := 0) (j := 0) (cl := [.F, .A, .E]) (ql := .A)
    (wa := [false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tR_P3 (k : Nat) : Step .R (3 + 3 * k) .P3 :=
  Step.mk (a := 3) (b := 0) (i := 2) (j := 0) (cl := [.F, .A, .E]) (ql := .A)
    (wa := [true, true, false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tR_P6 (k : Nat) : Step .R (3 + 3 * k) .P6 :=
  Step.mk (a := 3) (b := 0) (i := 0) (j := 0) (cl := [.F, .A, .E]) (ql := .A)
    (wa := [true, false, false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tF_R (k : Nat) : Step .F (3 + 3 * k) .R :=
  Step.mk (a := 2) (b := 1) (i := 0) (j := 1) (cl := [.F, .A, .E]) (ql := .A)
    (wa := [false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false, true, true])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tS_R (k : Nat) : Step .S (3 + 3 * k) .R :=
  Step.mk (a := 3) (b := 0) (i := 1) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tS_P3 (k : Nat) : Step .S (4 + 3 * k) .P3 :=
  Step.mk (a := 4) (b := 0) (i := 3) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [true, true, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tS_P6 (k : Nat) : Step .S (4 + 3 * k) .P6 :=
  Step.mk (a := 4) (b := 0) (i := 1) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [true, false, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tT_P3 (k : Nat) : Step .T (4 + 3 * k) .P3 :=
  Step.mk (a := 4) (b := 0) (i := 3) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [true, true, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tT_P6 (k : Nat) : Step .T (4 + 3 * k) .P6 :=
  Step.mk (a := 4) (b := 0) (i := 1) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [true, false, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem tE_F (k : Nat) : Step .E (2 + 3 * k) .F :=
  Step.mk (a := 2) (b := 0) (i := 2) (j := 0) (cl := [.E, .A, .F, .A, .E]) (ql := .A)
    (wa := [false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by simp only [Z.g]; omega)

theorem lP3_2 (k : Nat) : Left .P3 (4 + 3 * k) [.o] (5 + 3 * k) :=
  Left.mk (n := 3) (a := 4) (b := 0) (i := 5) (j := 0) (cl := [.D]) (ql := .C)
    (wa := [false, true, true, false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lP3_0 (k : Nat) : Left .P3 (5 + 3 * k) [.o, .i, .o, .i, .o, .i, .o, .i, .o, .o] (2 + 3 * k) :=
  Left.mk (n := 4) (a := 5) (b := 0) (i := 2) (j := 0) (cl := [.D]) (ql := .C)
    (wa := [false, true, true, false, true, false, false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lP3_1 (k : Nat) : Left .P3 (3 + 3 * k) [.o] (3 + 3 * k) :=
  Left.mk (n := 1) (a := 3) (b := 0) (i := 3) (j := 0) (cl := [.D]) (ql := .C)
    (wa := [false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lQ_1 (k : Nat) : Left .Q (4 + 3 * k) [.o] (4 + 3 * k) :=
  Left.mk (n := 1) (a := 3) (b := 1) (i := 3) (j := 1) (cl := [.D]) (ql := .C)
    (wa := [false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true, true, false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lQ_2 (k : Nat) : Left .Q (5 + 3 * k) [.o] (6 + 3 * k) :=
  Left.mk (n := 3) (a := 4) (b := 1) (i := 5) (j := 1) (cl := [.D]) (ql := .C)
    (wa := [false, true, true, false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true, true, false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem mQ_3 : Left .Q 3 [.o, .i, .o, .i, .o, .i, .o, .i, .o, .o] 0 :=
  ⟨4, [false, true, true, false, true, false, false, false, true, true, false], Seg.of (by decide)⟩

theorem lQ_0 (k : Nat) : Left .Q (6 + 3 * k) [.o, .i, .o, .i, .o, .i, .o, .i, .o, .o] (3 + 3 * k) :=
  Left.mk (n := 4) (a := 5) (b := 1) (i := 2) (j := 1) (cl := [.D]) (ql := .C)
    (wa := [false, true, true, false, true, false, false, false, true, true, false, true, false, false]) (wl := [true, true, false, true, false, false]) (wb := [true, true, false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lR_1 (k : Nat) : Left .R (4 + 3 * k) [.o] (4 + 3 * k) :=
  Left.mk (n := 1) (a := 4) (b := 0) (i := 4) (j := 0) (cl := [.F, .A, .E]) (ql := .A)
    (wa := [false, true, true, false, true, false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lR_2 (k : Nat) : Left .R (5 + 3 * k) [.o] (6 + 3 * k) :=
  Left.mk (n := 3) (a := 5) (b := 0) (i := 6) (j := 0) (cl := [.F, .A, .E]) (ql := .A)
    (wa := [false, true, true, false, false, true, true, false, true, false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lR_0 (k : Nat) : Left .R (3 + 3 * k) [.o, .i, .o, .i, .o, .i, .o, .i, .o, .o] (0 + 3 * k) :=
  Left.mk (n := 4) (a := 3) (b := 0) (i := 0) (j := 0) (cl := [.F, .A, .E]) (ql := .A)
    (wa := [false, true, true, false, true, false, false, false, true, true]) (wl := [false, true, false, false, true, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lS_1 (k : Nat) : Left .S (5 + 3 * k) [.o] (5 + 3 * k) :=
  Left.mk (n := 1) (a := 5) (b := 0) (i := 5) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [false, true, true, false, true, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lS_2 (k : Nat) : Left .S (3 + 3 * k) [.o] (4 + 3 * k) :=
  Left.mk (n := 3) (a := 3) (b := 0) (i := 4) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [false, true, true, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lS_0 (k : Nat) : Left .S (4 + 3 * k) [.o, .i, .o, .i, .o, .i, .o, .i, .o, .o] (1 + 3 * k) :=
  Left.mk (n := 4) (a := 4) (b := 0) (i := 1) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [false, true, true, false, true, false, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lT_1 (k : Nat) : Left .T (5 + 3 * k) [.o] (5 + 3 * k) :=
  Left.mk (n := 1) (a := 5) (b := 0) (i := 5) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [false, true, true, false, true, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lT_2 (k : Nat) : Left .T (3 + 3 * k) [.o] (4 + 3 * k) :=
  Left.mk (n := 3) (a := 3) (b := 0) (i := 4) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [false, true, true, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

theorem lT_0 (k : Nat) : Left .T (4 + 3 * k) [.o, .i, .o, .i, .o, .i, .o, .i, .o, .o] (1 + 3 * k) :=
  Left.mk (n := 4) (a := 4) (b := 0) (i := 1) (j := 0) (cl := [.E]) (ql := .A)
    (wa := [false, true, true, false, true, false, false, false, true, true, false, true]) (wl := [false, false, true, true, false, true]) (wb := [false])
    (by decide) (by decide) (by decide) k (by omega) (by omega)

/-! ## The way back over any number of units -/

theorem turn_cases (us : List Nat) : turn us = .P3 ∨ turn us = .P6 := by
  unfold turn; split
  · split <;> simp
  · simp

/-- Use a family of tiles at size `u`. -/
macro "size" t:ident u0:num "," u:ident : tactic =>
  `(tactic| (have h := $t (($u - $u0) / 3); rwa [show $u0 + 3 * (($u - $u0) / 3) = $u by omega] at h))

theorem next_ok {z z' : Z} {u : Nat} {us : List Nat} (h : next z u us = some z') : Step z u z' ∧ z'.inner = true := by
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases turn_cases us with ht | ht <;> rcases hu with e | e | e <;> cases z <;>
    simp only [next, e, ht, reduceCtorEq] at h <;> (try split at h) <;>
    (try (simp at h; done)) <;> simp only [Option.some.injEq] at h <;> subst h <;> refine ⟨?_, rfl⟩
  all_goals first
    | (by_cases h2 : u = 2
       · subst h2; exact sP3_P3_2
       · size tP3_P3 5, u)
    | (by_cases h2 : u = 2
       · subst h2; exact sP3_P6_2
       · size tP3_P6 5, u)
    | size tP6_Q 3, u
    | (by_cases h2 : u = 2
       · subst h2; exact sQ_R_2
       · size tQ_R 5, u)
    | (by_cases h2 : u = 3
       · subst h2; exact sQ_P3_3
       · size tQ_P3 6, u)
    | (by_cases h2 : u = 3
       · subst h2; exact sQ_P6_3
       · size tQ_P6 6, u)
    | size tR_R 2, u
    | size tR_P3 3, u
    | size tR_P6 3, u
    | size tF_R 3, u
    | size tS_R 3, u
    | size tS_P3 4, u
    | size tS_P6 4, u
    | size tT_P3 4, u
    | size tT_P6 4, u
    | size tE_F 2, u

theorem Left.cast {z : Z} {u u' j j' : Nat} {p : List Sy} (h : Left z u p j) (hu : u = u') (hj : j = j') :
    Left z u' p j' := hu ▸ hj ▸ h

/-- Use a family of tiles at the left end. -/
macro "lsize" t:ident u0:num "," u:ident : tactic =>
  `(tactic| exact Left.cast ($t (($u - $u0) / 3)) (by omega) (by omega))

theorem atLeft_ok {z : Z} {u e : Nat} (h : atLeft z u = some e) : 3 ≤ u ∧
    (e = 0 → Left z u [.o, .i, .o, .i, .o, .i, .o, .i, .o, .o] (u - 3)) ∧
    (∀ e', e = e' + 1 → Left z u [.o] (u + e')) := by
  unfold atLeft at h
  split at h
  · simp at h
  refine ⟨by omega, ?_⟩
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hu with r | r | r <;> cases z <;> simp only [r, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    refine ⟨fun h0 => ?_, fun e' h1 => ?_⟩ <;> (try (exfalso; omega)) <;>
    (try simp at h1) <;> (try subst h1)
  all_goals first
    | lsize lP3_2 4, u
    | lsize lP3_0 5, u
    | lsize lP3_1 3, u
    | lsize lQ_1 4, u
    | lsize lQ_2 5, u
    | (by_cases h2 : u = 3
       · subst h2; exact mQ_3
       · lsize lQ_0 6, u)
    | lsize lR_1 4, u
    | lsize lR_2 5, u
    | lsize lR_0 3, u
    | lsize lS_1 5, u
    | lsize lS_2 3, u
    | lsize lS_0 4, u
    | lsize lT_1 5, u
    | lsize lT_2 3, u
    | lsize lT_0 4, u

/-- The text of boundary units, given right to left. -/
def lft : List Nat → List Bool
  | [] => []
  | u :: us => lft us ++ bits u ++ [false]

def lfs : List Nat → List Sy
  | [] => []
  | u :: us => lfs us ++ pairs u ++ [.o]

/-- What is known right of the cut: the text `w` there reads, together with the end of the unit, as `g` more
pairs, the mark `m` and the finished units. -/
def Right (z : Z) (m : Mark) (g : Nat) (acc : List Item) (w : List Bool) : Prop :=
  ∃ O, dec z.q w = some (O, .t0) ∧ z.r ++ O = pairs g ++ (m.txt ++ enc acc) ∧ (z = .P3 → ∃ O', O = .o :: .S :: O')

theorem inner_tl {z : Z} (h : z.inner = true) : z.tl = [false] := by cases z <;> simp_all [Z.inner, Z.tl]

theorem inner_pre {z : Z} (h : z.inner = true) : z.r ++ z.pre = pairs z.g ++ z.mk.txt := by
  cases z <;> first | rfl | simp [Z.inner] at h

theorem back_ok : ∀ {us : List Nat} {z : Z} {u : Nat} {m : Mark} {g : Nat} {acc its : List Item} {wR : List Bool},
    back z (u :: us) m g acc = some its → Right z m g acc wR →
    ∃ n w o, Path tbl z.cr (List.replicate n false ++ (lft us ++ bits u ++ z.tl)).reverse w.reverse [.A] ∧
      dec .B (w ++ wR) = some (o, .t0) ∧ enc its = .i :: o
  | [], z, u, m, g, acc, its, wR, h, ⟨O, hO, eO, hP⟩ => by
    simp only [back] at h
    cases ha : atLeft z u with
    | none => simp [ha] at h
    | some e =>
      obtain ⟨hu, h0, h1⟩ := atLeft_ok ha
      cases e with
      | zero =>
        simp only [ha, Option.some.injEq] at h
        obtain ⟨n, w, hp, hd⟩ := h0 rfl
        refine ⟨n, w, _, by simpa [lft] using hp, dec_append hd hO, ?_⟩
        subst h
        have : pairs (u - 3 + g) = pairs (u - 3) ++ pairs g := alt_add _ _ _ _
        simp only [List.append_assoc, eO, enc, this]
        simp [alt, Mark.txt]
      | succ e =>
        simp only [ha, Option.some.injEq] at h
        obtain ⟨n, w, hp, hd⟩ := h1 e rfl
        refine ⟨n, w, _, by simpa [lft] using hp, dec_append hd hO, ?_⟩
        subst h
        have : pairs (u + e + 1 + g) = .i :: .o :: (pairs (u + e) ++ pairs g) := by
          rw [show u + e + 1 + g = (u + e + g) + 1 by omega]
          simp only [alt]; rw [alt_add]
        simp only [List.append_assoc, eO, enc, this]
        simp
  | v :: us, z, u, m, g, acc, its, wR, h, ⟨O, hO, eO, hP⟩ => by
    simp only [back] at h
    cases hn : next z u (v :: us) with
    | none => simp [hn] at h
    | some z' =>
      simp only [hn] at h
      split at h
      case isFalse => simp at h
      case isTrue hg =>
      obtain ⟨⟨w, hp, hs⟩, hi⟩ := next_ok hn
      have hR : Right z' z'.mk z'.g (⟨m, u + g - z'.g⟩ :: acc) (w ++ wR) := by
        refine ⟨_, hs wR O _ g hP hO eO hg, ?_, ?_⟩
        · rw [List.append_assoc, ← List.append_assoc, inner_pre hi]; simp [enc]
        · rintro rfl; exact ⟨_, rfl⟩
      obtain ⟨n, w', o', hp', hd', he⟩ := back_ok h hR
      refine ⟨n, w' ++ w, o', ?_, by simpa using hd', he⟩
      rw [inner_tl hi] at hp'
      have := hp.append hp'
      simpa [lft] using this

/-! ## The stop, and the whole sweep -/

theorem app_blank (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]; funext i; cases i <;> rfl

/-- From the stop: a tile around the stop and the way back over the text to its left. -/
theorem excursion {ms : List St} {n : Nat} {vb w rp rp' : List Bool} {q : St}
    (h : Path tbl ms (List.replicate n false ++ vb).reverse w.reverse [.A]) (ht : Tile trans .L (q :: ms) rp [] rp')
    (R : Tape) : ∃ N, steps N ⟨app vb.reverse blank, app rp R, q⟩ = some (lcfg blank (app (w ++ rp') R) .A) := by
  have h1 : Tile trans .R [.A] (List.replicate n false ++ vb) ms w := by simpa using path_tileL tbl_ok h
  have h2 := Tile.enterRight (Go.refl trans _) h1 (inside_of_tileL ht)
  rcases h2 with ⟨_, _, _, h, _⟩ | ⟨q', w₁, ls', e, ⟨N, hN⟩, hd⟩
  · cases h
  · simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    cases hd
    refine ⟨N, ?_⟩
    have := hN blank R
    simpa [ent, ext, ← app_app, app_blank] using this

theorem lcfg_blank (R : Tape) (q : St) : lcfg blank R q = ⟨blank, cons false R, q⟩ := by
  simp only [lcfg]; congr 1

/-- The head stands in state A at the left end of the tape text `w`, and `w` reads as `its`. -/
def Rep (its : List Item) (c : Config) : Prop :=
  ∃ w, c = ⟨blank, app w blank, .A⟩ ∧ dec .A w = some (enc its, .t0)

theorem back_run {z : Z} {us : List Nat} {m : Mark} {g : Nat} {acc its : List Item} {rp rp' v vb x x' : List Bool} {q : St}
    {ms : List St}
    (h : back z us m g acc = some its) (hx : Path tbl ms x.reverse x'.reverse z.cr)
    (ht : Tile trans .L (q :: ms) rp [] rp') (hR : Right z m g acc (x' ++ rp' ++ v))
    (hv : ∀ u us', us = u :: us' → vb = lft us' ++ bits u ++ z.tl ++ x) :
    ∃ N c, steps N ⟨app vb.reverse blank, app rp (app v blank), q⟩ = some c ∧ Rep its c := by
  cases us with
  | nil => simp [back] at h
  | cons u us =>
    obtain ⟨n, w, o, hp, hd, he⟩ := back_ok h hR
    have hp' := hx.append hp
    have e : (List.replicate n false ++ vb).reverse = x.reverse ++ (List.replicate n false ++ (lft us ++ bits u ++ z.tl)).reverse := by
      rw [hv u us rfl]; simp
    rw [← e, ← List.reverse_append] at hp'
    obtain ⟨N, hN⟩ := excursion hp' ht (app v blank)
    refine ⟨N, _, hN, false :: (w ++ x' ++ rp' ++ v), ?_, ?_⟩
    · rw [lcfg_blank]; simp [app_app]
    · rw [he]
      have : dec .B (w ++ x' ++ rp' ++ v) = some (o, .t0) := by simpa using hd
      simp only [dec, dstep, this]

theorem plain_st {q q' : Dq} {w : List Bool} {o : List Sy} (hp : plain o = true) (h : dec q w = some (o, q'))
    (hq : q ≠ .t0 ∧ q ≠ .t1) : q' ≠ .t0 ∧ q' ≠ .t1 := by
  induction o generalizing q w with
  | nil => obtain ⟨rfl, rfl⟩ := dec_nil h; exact hq
  | cons c o ih =>
    obtain ⟨a, w, q₁, rfl, hs, hd⟩ := dec_uncons h
    simp only [plain, List.all_cons, Bool.and_eq_true] at hp
    refine ih (by simpa [plain] using hp.2) hd ?_
    cases q <;> cases a <;> simp [dstep] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;> simp_all

/-- The right sweep up to the first mark `c`: it takes at least one step if there is text before the mark. -/
theorem to_stop {w : List Bool} {o₁ o₂ : List Sy} {c : Sy} (hp : plain o₁ = true)
    (h : dec .A w = some (o₁ ++ c :: o₂, .t0)) :
    ∃ q a q₂ v, dstep q a = some (c, q₂) ∧ (q ≠ .t0 ∧ q ≠ .t1) ∧ dec q₂ v = some (o₂, .t0) ∧
      steps o₁.length ⟨blank, app w blank, .A⟩ = some ⟨app (o₁.map Sy.bit).reverse blank, app (a :: v) blank, q.st⟩ := by
  obtain ⟨v₁, v₂, q, rfl, _, h1, h2⟩ := dec_split h
  obtain ⟨a, v, q₂, rfl, hs, hd⟩ := dec_uncons h2
  refine ⟨q, a, q₂, v, hs, plain_st hp h1 (by simp), hd, ?_⟩
  simpa [Dq.st, ← app_app] using right_sweep hp h1 blank (app (a :: v) blank)

theorem bit_pairs (u : Nat) : (pairs u).map Sy.bit = bits u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [alt, Sy.bit, ih]

theorem bit_lfs (us : List Nat) : (lfs us).map Sy.bit = lft us := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [lfs, lft, ih, bit_pairs, Sy.bit]

theorem plain_append (a b : List Sy) : plain (a ++ b) = (plain a && plain b) := by simp [plain]

theorem plain_pairs (u : Nat) : plain (pairs u) = true := by
  induction u with
  | zero => rfl
  | succ u ih => simpa [plain, alt] using ih

theorem plain_lfs (us : List Nat) : plain (lfs us) = true := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [lfs, plain_append, plain_append, ih, plain_pairs]; rfl

/-- After an `S` the cells 0011 follow, and four letters later the reader is in state A. -/
theorem after_S {v : List Bool} {o : List Sy} {n : Nat} (hn : 2 ≤ n) (h : dec .s0 v = some (pairs n ++ o, .t0)) :
    ∃ v', v = [false, false, true, true] ++ v' ∧ dec .A v' = some (pairs (n - 2) ++ o, .t0) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e : pairs (n + 2) ++ o = [.i, .o, .i, .o] ++ (pairs n ++ o) := by simp [alt]
  rw [e] at h
  obtain ⟨a, v, q, rfl, h1, h⟩ := dec_uncons h
  cases a <;> simp [dstep] at h1 <;> subst h1
  obtain ⟨a, v, q, rfl, h1, h⟩ := dec_uncons h
  cases a <;> simp [dstep] at h1 <;> subst h1
  obtain ⟨a, v, q, rfl, h1, h⟩ := dec_uncons h
  cases a <;> simp [dstep] at h1 <;> subst h1
  obtain ⟨a, v, q, rfl, h1, h⟩ := dec_uncons h
  cases a <;> simp [dstep] at h1 <;> subst h1
  exact ⟨v, rfl, by simpa using h⟩

theorem after_T {v : List Bool} {o : List Sy} (h : dec .t0 v = some (.S :: .S :: o, .t0)) :
    ∃ v', v = [true, true] ++ v' ∧ dec .A v' = some (o, .t0) := by
  obtain ⟨a, v, q, rfl, h1, h⟩ := dec_uncons h
  cases a <;> simp [dstep] at h1 <;> subst h1
  obtain ⟨a, v, q, rfl, h1, h⟩ := dec_uncons h
  cases a <;> simp [dstep] at h1 <;> subst h1
  exact ⟨v, rfl, h⟩

theorem tileS : Tile trans .L [.A, .E] [true] [] [false] := check_sound 5 .L _ _ _ _ (by decide)
theorem tileT : Tile trans .L [.D, .A] [false] [] [false] := check_sound 5 .L _ _ _ _ (by decide)
theorem tileE : Tile trans .L [.D, .A, .B, .F] [false, false, false] [] [true, false, false] :=
  Tile.append (u := [false]) (u' := [true]) (ms := [.C, .E]) (check_sound 9 .L _ _ _ _ (by decide))
    (Tile.append (u := [false]) (u' := [false]) (ms := [.D, .A]) (check_sound 9 .L _ _ _ _ (by decide))
      (check_sound 9 .L _ _ _ _ (by decide)))

theorem dstep_S {q q₂ : Dq} {a : Bool} (h : dstep q a = some (.S, q₂)) (hq : q ≠ .t0 ∧ q ≠ .t1) :
    q = .A ∧ a = true ∧ q₂ = .s0 := by
  cases q <;> cases a <;> simp_all [dstep]

theorem dstep_T {q q₂ : Dq} {a : Bool} (h : dstep q a = some (.T, q₂)) : q = .D ∧ a = false ∧ q₂ = .t0 := by
  cases q <;> cases a <;> simp_all [dstep]

/-- The cells that the right part of a sweep crosses in its leading units with boundaries. -/
def idist : List Item → Nat
  | ⟨.I, u⟩ :: r => 2 * u + 1 + idist r
  | _ => 0

theorem alt_length {α : Type} (x y : α) (n : Nat) : (alt x y n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alt, ih]; omega

theorem go_ok (us : List Nat) (its : List Item) {its' : List Item} {w : List Bool} (h : go us its = some its')
    (hd : dec .A w = some (lfs us ++ enc its, .t0)) :
    ∃ N c, 0 < N ∧ (lfs us).length + idist its ≤ N ∧ steps N ⟨blank, app w blank, .A⟩ = some c ∧ Rep its' c := by
  fun_induction go us its with
  | case1 us u r ih =>
    obtain ⟨N, c, h0, h1, h2, h3⟩ := ih h (by simpa [lfs, enc, Mark.txt] using hd)
    refine ⟨N, c, h0, ?_, h2, h3⟩
    simp only [lfs, List.length_append, List.length_cons, List.length_nil] at h1
    simp only [idist]; rw [alt_length] at h1; omega
  | case2 => simp at h
  | case3 us m v r hv =>
    have e : lfs us ++ enc (⟨.S, 0⟩ :: ⟨m, v⟩ :: r) = lfs us ++ .S :: (pairs v ++ (m.txt ++ enc r)) := by
      simp [enc, alt, Mark.txt]
    rw [e] at hd
    obtain ⟨q, a, q₂, v₀, hs, hq, hr, hN⟩ := to_stop (plain_lfs us) hd
    obtain ⟨rfl, rfl, rfl⟩ := dstep_S hs hq
    obtain ⟨v', rfl, hv'⟩ := after_S (by omega) hr
    obtain ⟨N, c, h1, h2⟩ := back_run (x := []) (x' := []) (vb := lft us) (v := [false, false, true, true] ++ v') h (.nil _) tileS
      ⟨_, by simp only [List.nil_append, List.cons_append, dec, dstep, Z.q, hv']; rfl, by simp [Z.r, alt, Mark.txt, enc], by simp⟩
      (by rintro u us' rfl; simp [lft, Z.tl])
    refine ⟨_, c, ?_, by simp only [idist]; omega, steps_seq trans hN (b := N) ?_, h2⟩
    · exact (by cases us <;> simp [back, lfs] at h ⊢ <;> omega)
    simpa [bit_lfs, Dq.st] using h1
  | case4 us u m v r hv hu =>
    have e : lfs us ++ enc (⟨.S, u⟩ :: ⟨m, v⟩ :: r) = (lfs us ++ pairs u) ++ .S :: (pairs v ++ (m.txt ++ enc r)) := by
      simp [enc, Mark.txt]
    rw [e] at hd
    obtain ⟨q, a, q₂, v₀, hs, hq, hr, hN⟩ := to_stop (by rw [plain_append, plain_lfs, plain_pairs]; rfl) hd
    obtain ⟨rfl, rfl, rfl⟩ := dstep_S hs hq
    obtain ⟨v', rfl, hv'⟩ := after_S (by omega) hr
    obtain ⟨N, c, h1, h2⟩ := back_run (x := []) (x' := []) (vb := lft us ++ bits u) (v := [false, false, true, true] ++ v') h (.nil _) tileS
      ⟨_, by simp only [List.nil_append, List.cons_append, dec, dstep, Z.q, hv']; rfl, by simp [Z.r, alt, Mark.txt, enc], by simp⟩
      (by rintro u' us' e; cases e; simp [Z.tl])
    refine ⟨_, c, ?_, by simp only [idist, List.length_append]; omega, steps_seq trans hN (b := N) ?_, h2⟩
    · exact (by cases u <;> simp [alt] at hu ⊢ <;> omega)
    simpa [bit_lfs, bit_pairs, Dq.st] using h1
  | case5 us m v r ht =>
    have e : lfs us ++ enc (⟨.T, 1⟩ :: ⟨m, v⟩ :: r) = (lfs us ++ [.i, .o, .i]) ++ .T :: .S :: .S :: (pairs v ++ (m.txt ++ enc r)) := by
      simp [enc, alt, Mark.txt]
    rw [e] at hd
    obtain ⟨q, a, q₂, v₀, hs, hq, hr, hN⟩ := to_stop (by rw [plain_append, plain_lfs]; rfl) hd
    obtain ⟨rfl, rfl, rfl⟩ := dstep_T hs
    obtain ⟨v', rfl, hv'⟩ := after_T hr
    obtain ⟨N, c, h1, h2⟩ := back_run (x := [true, false, true]) (x' := [true, false, false]) (vb := lft us ++ [true, false, true])
      (v := [true, true] ++ v') h (walk_path (by decide)) tileT
      ⟨_, by simp only [List.nil_append, List.cons_append, dec, dstep, Z.q, hv']; rfl, by simp [Z.r, alt, Mark.txt, enc], by simp⟩
      (by rintro u us' rfl; simp [lft, Z.tl])
    refine ⟨_, c, ?_, by simp only [idist, List.length_append]; omega, steps_seq trans hN (b := N) ?_, h2⟩
    · exact (by simp <;> omega)
    simpa [bit_lfs, Sy.bit, Dq.st] using h1
  | case6 us m v r ht =>
    have e : lfs us ++ enc (⟨.T, 1⟩ :: ⟨m, v⟩ :: r) = (lfs us ++ [.i, .o, .i]) ++ .T :: .S :: .S :: (pairs v ++ (m.txt ++ enc r)) := by
      simp [enc, alt, Mark.txt]
    rw [e] at hd
    obtain ⟨q, a, q₂, v₀, hs, hq, hr, hN⟩ := to_stop (by rw [plain_append, plain_lfs]; rfl) hd
    obtain ⟨rfl, rfl, rfl⟩ := dstep_T hs
    obtain ⟨v', rfl, hv'⟩ := after_T hr
    obtain ⟨N, c, h1, h2⟩ := back_run (x := [true, false, true]) (x' := [true, true, false]) (vb := lft us ++ [true, false, true])
      (v := [true, true] ++ v') h (walk_path (by decide)) tileT
      ⟨_, by simp only [List.nil_append, List.cons_append, dec, dstep, Z.q, hv']; rfl, by simp [Z.r, alt, Mark.txt, enc], fun _ => ⟨_, rfl⟩⟩
      (by rintro u us' rfl; simp [lft, Z.tl])
    refine ⟨_, c, ?_, by simp only [idist, List.length_append]; omega, steps_seq trans hN (b := N) ?_, h2⟩
    · exact (by simp <;> omega)
    simpa [bit_lfs, Sy.bit, Dq.st] using h1
  | case7 us u m v r hu =>
    have e : lfs us ++ enc (⟨.T, u⟩ :: ⟨m, v⟩ :: r) = (lfs us ++ pairs u ++ [.i]) ++ .T :: .S :: .S :: (pairs v ++ (m.txt ++ enc r)) := by
      simp [enc, Mark.txt]
    rw [e] at hd
    obtain ⟨q, a, q₂, v₀, hs, hq, hr, hN⟩ := to_stop (by rw [plain_append, plain_append, plain_lfs, plain_pairs]; rfl) hd
    obtain ⟨rfl, rfl, rfl⟩ := dstep_T hs
    obtain ⟨v', rfl, hv'⟩ := after_T hr
    obtain ⟨N, c, h1, h2⟩ := back_run (x := []) (x' := []) (vb := lft us ++ bits u ++ [true])
      (v := [true, true] ++ v') h (.nil _) tileT
      ⟨_, by simp only [List.nil_append, List.cons_append, dec, dstep, Z.q, hv']; rfl, by simp [Z.r, alt], by simp⟩
      (by rintro u' us' e; cases e; simp [Z.tl])
    refine ⟨_, c, ?_, by simp only [idist, List.length_append]; omega, steps_seq trans hN (b := N) ?_, h2⟩
    · exact (by simp <;> omega)
    simpa [bit_lfs, bit_pairs, Sy.bit, Dq.st] using h1
  | case8 us u =>
    have e : lfs us ++ enc [⟨.E, u⟩] = (lfs us ++ pairs u ++ [.i]) ++ .T :: [] := by simp [enc, Mark.txt]
    rw [e] at hd
    obtain ⟨q, a, q₂, v₀, hs, hq, hr, hN⟩ := to_stop (by rw [plain_append, plain_append, plain_lfs, plain_pairs]; rfl) hd
    obtain ⟨rfl, rfl, rfl⟩ := dstep_T hs
    obtain ⟨rfl, -⟩ := dec_nil hr
    obtain ⟨N, c, h1, h2⟩ := back_run (x := []) (x' := []) (vb := lft us ++ bits u ++ [true])
      (v := [false, false]) h (.nil _) tileE ⟨_, rfl, rfl, by simp⟩ (by rintro u' us' e; cases e; simp [Z.tl])
    refine ⟨_, c, ?_, by simp only [idist, List.length_append]; omega, steps_seq trans hN (b := N) ?_, h2⟩
    · exact (by simp <;> omega)
    have hb : app [false, false, false] (app [false, false] blank) = app [false] blank := by
      rw [app_app]; exact (app_blank 5).trans (app_blank 1).symm
    rw [hb] at h1
    simpa [bit_lfs, bit_pairs, Sy.bit, Dq.st] using h1
  | case9 => simp at h

/-- **The sweep rule.** If the tape reads as the units `its` and the rule sends `its` to `its'`, the machine gets,
after some positive number of steps and without halting, to a tape that reads as `its'`. -/
theorem sweep_ok {its its' : List Item} {c : Config} (h : sweep its = some its') (hc : Rep its c) :
    ∃ N c', 0 < N ∧ steps N c = some c' ∧ Rep its' c' := by
  obtain ⟨w, rfl, hd⟩ := hc
  obtain ⟨N, c, h0, -, h2, h3⟩ := go_ok [] its h (by simpa [lfs] using hd)
  exact ⟨N, c, h0, h2, h3⟩

/-- The sweep rule with a step count: a sweep takes at least as many steps as the cells it crosses on its way right
through units that end with a boundary. -/
theorem sweep_steps {its its' : List Item} {c : Config} (h : sweep its = some its') (hc : Rep its c) :
    ∃ N c', idist its ≤ N ∧ steps N c = some c' ∧ Rep its' c' := by
  obtain ⟨w, rfl, hd⟩ := hc
  obtain ⟨N, c, -, h1, h2, h3⟩ := go_ok [] its h (by simpa [lfs] using hd)
  exact ⟨N, c, by simpa [lfs] using h1, h2, h3⟩

/-! ## From blank tape, and halting -/

/-- `k` sweeps by the rule. -/
def iter : Nat → List Item → Option (List Item)
  | 0, its => some its
  | k + 1, its => (sweep its).bind (iter k)

theorem iter_ok {k : Nat} : ∀ {its its' : List Item} {c : Config}, iter k its = some its' → Rep its c →
    ∃ N c', k ≤ N ∧ steps N c = some c' ∧ Rep its' c' := by
  induction k with
  | zero => intro its its' c h hc; cases h; exact ⟨0, c, Nat.le_refl _, rfl, hc⟩
  | succ k ih =>
    intro its its' c h hc
    simp only [iter] at h
    cases hs : sweep its with
    | none => simp [hs] at h
    | some x =>
      obtain ⟨N, c₁, h0, h1, h2⟩ := sweep_ok hs hc
      obtain ⟨M, c₂, h3, h4, h5⟩ := ih (by simpa [hs] using h) h2
      exact ⟨N + M, c₂, by omega, steps_seq trans h1 h4, h5⟩

/-- The tape of the run from blank tape at step 18,219. -/
def start : List Item :=
  [⟨.I, 5⟩, ⟨.S, 12⟩, ⟨.S, 2⟩, ⟨.I, 14⟩, ⟨.I, 12⟩, ⟨.I, 9⟩, ⟨.I, 9⟩, ⟨.S, 15⟩, ⟨.I, 8⟩, ⟨.I, 12⟩, ⟨.I, 2⟩,
   ⟨.I, 3⟩, ⟨.I, 2⟩, ⟨.S, 28⟩, ⟨.E, 16⟩]

/-- The check of `start`: state A, blank left of the head, and the cells read as `start`. -/
def isStart (c : FCfg St) : Bool :=
  c.st == .A && c.l == List.replicate c.l.length false &&
    (dec .A (c.r ++ [false]) == some (enc start, .t0) || dec .A (c.r ++ [false, false]) == some (enc start, .t0))

theorem blank_app (w : List Bool) (n : Nat) : app (w ++ List.replicate n false) blank = app w blank := by
  rw [← app_app, app_blank]

theorem start_ok : ∃ c, steps 18219 init = some c ∧ Rep start c := by
  have h : (match fsteps 18219 (FCfg.blank .A) with | some c => isStart c | none => false) = true := by
    decide +kernel
  cases e : fsteps 18219 (FCfg.blank .A) with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    refine ⟨c.toCfg, blank_reaches trans e, ?_⟩
    simp only [isStart, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hs, hl⟩, hr⟩ := h
    have hb : app c.l blank = blank := by rw [hl]; exact app_blank _
    rcases hr with hr | hr
    · exact ⟨_, by simp only [FCfg.toCfg, hb, hs]; rw [show [false] = List.replicate 1 false from rfl, blank_app], hr⟩
    · exact ⟨_, by simp only [FCfg.toCfg, hb, hs]; rw [show [false, false] = List.replicate 2 false from rfl, blank_app], hr⟩

/-- If the rule never runs out of cases from `start`, the machine does not halt from blank tape. -/
theorem not_halts_of_iter (h : ∀ k, ∃ its, iter k start = some its) : ¬ HaltsFromBlank := by
  obtain ⟨c, hc, hr⟩ := start_ok
  refine not_halts_of_forall trans fun n => ?_
  obtain ⟨its, hi⟩ := h n
  obtain ⟨N, c', hN, h1, _⟩ := iter_ok hi hr
  have h2 := steps_seq trans hc h1
  rw [show 18219 + N = n + (18219 + N - n) by omega] at h2
  exact steps_le trans h2

/-- A halt from blank tape needs a list of units for which the rule has no case. -/
theorem halt_needs_missing_case (h : HaltsFromBlank) : ∃ k, iter k start = none := by
  apply Classical.byContradiction
  intro hn
  refine not_halts_of_iter (fun k => ?_) h
  cases e : iter k start with
  | none => exact absurd ⟨k, e⟩ hn
  | some its => exact ⟨its, rfl⟩

/-- It is enough to find a property of lists of units that holds for `start` and that every sweep keeps. -/
theorem not_halts_of_invariant (P : List Item → Prop) (h0 : P start)
    (hs : ∀ its, P its → ∃ its', sweep its = some its' ∧ P its') : ¬ HaltsFromBlank := by
  refine not_halts_of_iter fun k => ?_
  have : ∀ k its, P its → ∃ its', iter k its = some its' := by
    intro k
    induction k with
    | zero => exact fun its _ => ⟨its, rfl⟩
    | succ k ih =>
      intro its hp
      obtain ⟨its', h1, h2⟩ := hs its hp
      obtain ⟨x, hx⟩ := ih its' h2
      exact ⟨x, by simp [iter, h1, hx]⟩
  exact this k start h0

end H72026.Sweep
