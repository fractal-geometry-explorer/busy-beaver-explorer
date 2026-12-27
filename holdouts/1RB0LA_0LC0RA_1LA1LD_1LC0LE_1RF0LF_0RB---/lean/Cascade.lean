import Machine

/-!
# 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---: the tape to the left is a one-way cascade

Whenever the head enters a cell from the right, it comes back to the right, and the state it comes back in is fixed by the
state it went in with (for E also by the cell it reads).  So the left side of the tape only ever receives *letters* (the
states A, C, D, E, F in which it is entered), and one cell turns the letters it receives into the letters it passes on to
its left neighbour, by the eleven rules `Rel.leaf…` below.  `E0` is an E that finds a 0 (it comes back in F), `E1` an E
that finds a 1 (it comes back in B).

`Rel t w t' u`: the block of cells `t`, given the letters `w` from the right, becomes `t'` and passes `u` on to the left.
Nothing here is specific to a run: the statements hold for every tape.
-/

namespace H69753.Cascade

open TM

/-- The letters a cell can receive from the right. -/
inductive Lt where
  | A | C | D | F | E0 | E1
  deriving DecidableEq, Repr

/-- The state in which the cell is entered. -/
def Lt.st : Lt → St
  | .A => .A | .C => .C | .D => .D | .F => .F | .E0 => .E | .E1 => .E

/-- The state in which the head comes back. -/
def Lt.back : Lt → St
  | .A => .B | .C => .A | .D => .B | .F => .B | .E0 => .F | .E1 => .B

/-- The left tape `L`, entered with the letter `x`, answers and becomes `L'`, whatever is to the right. -/
def Proc (L : Tape) (x : Lt) (L' : Tape) : Prop :=
  ∀ R : Tape, ∃ n, steps n ⟨tail L, cons (L 0) R, x.st⟩ = some ⟨L', R, x.back⟩

/-- The same for a word of letters, one after the other. -/
def ProcW : Tape → List Lt → Tape → Prop
  | L, [], L' => L = L'
  | L, x :: w, L' => ∃ M, Proc L x M ∧ ProcW M w L'

theorem ProcW.append {u v : List Lt} {L M N : Tape} (h : ProcW L u M) (h' : ProcW M v N) : ProcW L (u ++ v) N := by
  induction u generalizing L with
  | nil => cases h; exact h'
  | cons x u ih => obtain ⟨K, hx, hu⟩ := h; exact ⟨K, hx, ih hu⟩

theorem ProcW.split {u v : List Lt} {L N : Tape} (h : ProcW L (u ++ v) N) : ∃ M, ProcW L u M ∧ ProcW M v N := by
  induction u generalizing L with
  | nil => exact ⟨L, rfl, h⟩
  | cons x u ih =>
    obtain ⟨K, hx, hu⟩ := h
    obtain ⟨M, h₁, h₂⟩ := ih hu
    exact ⟨M, ⟨K, hx, h₁⟩, h₂⟩

theorem ProcW.one {L M : Tape} {x : Lt} (h : Proc L x M) : ProcW L [x] M := ⟨M, h, rfl⟩

/-- A block of cells as a binary tree; the right half comes first.  The number is a hash, without meaning. -/
inductive T where
  | leaf (c : Bool)
  | node (h : UInt64) (r l : T)

/-- The block written on the right end of a left tape. -/
def T.on : T → Tape → Tape
  | .leaf c, L => cons c L
  | .node _ r l, L => r.on (l.on L)

/-- The machine halts when the left tape `L` is entered with the letter `x`. -/
def HaltP (L : Tape) (x : Lt) : Prop := ∀ R : Tape, Halts trans ⟨tail L, cons (L 0) R, x.st⟩

/-- The machine halts while `L` is given the word. -/
def HaltW : Tape → List Lt → Prop
  | _, [] => False
  | L, x :: w => HaltP L x ∨ ∃ M, Proc L x M ∧ HaltW M w

theorem HaltW.left {u v : List Lt} {L : Tape} (h : HaltW L u) : HaltW L (u ++ v) := by
  induction u generalizing L with
  | nil => exact h.elim
  | cons x u ih =>
    rcases h with h | ⟨M, h₁, h₂⟩
    · exact .inl h
    · exact .inr ⟨M, h₁, ih h₂⟩

theorem HaltW.right {u v : List Lt} {L M : Tape} (h : ProcW L u M) (h' : HaltW M v) : HaltW L (u ++ v) := by
  induction u generalizing L with
  | nil => cases h; exact h'
  | cons x u ih => obtain ⟨K, hx, hu⟩ := h; exact .inr ⟨K, hx, ih hu⟩

theorem HaltW.split {u v : List Lt} {L : Tape} (h : HaltW L (u ++ v)) :
    HaltW L u ∨ ∃ M, ProcW L u M ∧ HaltW M v := by
  induction u generalizing L with
  | nil => exact .inr ⟨L, rfl, h⟩
  | cons x u ih =>
    rcases h with h | ⟨K, h₁, h₂⟩
    · exact .inl (.inl h)
    · rcases ih h₂ with h | ⟨M, h₃, h₄⟩
      · exact .inl (.inr ⟨K, h₁, h⟩)
      · exact .inr ⟨M, ⟨K, h₁, h₃⟩, h₄⟩

/-- The block `t`, given the word `w`, becomes `t'` and passes on the word `u`; and if the machine halts further left
while `u` is passed on, it halts while `w` is given. -/
structure Rel (t : T) (w : List Lt) (t' : T) (u : List Lt) : Prop where
  proc : ∀ L L' : Tape, ProcW L u L' → ProcW (t.on L) w (t'.on L')
  halt : ∀ L : Tape, HaltW L u → HaltW (t.on L) w

/-- The machine halts inside the block `t` while `w` is given, after `u` has been passed on (or already further left). -/
structure HRel (t : T) (w : List Lt) (u : List Lt) : Prop where
  proc : ∀ L L' : Tape, ProcW L u L' → HaltW (t.on L) w
  halt : ∀ L : Tape, HaltW L u → HaltW (t.on L) w

theorem Rel.nil (t : T) : Rel t [] t [] :=
  ⟨by intro L L' h; cases h; rfl, fun _ h => h⟩

theorem Rel.append {t t' t'' : T} {w w' u u' : List Lt} (h : Rel t w t' u) (h' : Rel t' w' t'' u') :
    Rel t (w ++ w') t'' (u ++ u') := by
  constructor
  · intro L L' hu
    obtain ⟨M, h₁, h₂⟩ := hu.split
    exact (h.proc L M h₁).append (h'.proc M L' h₂)
  · intro L hu
    rcases hu.split with h₁ | ⟨M, h₁, h₂⟩
    · exact (h.halt L h₁).left
    · exact .right (h.proc L M h₁) (h'.halt M h₂)

theorem Rel.appendH {t t' : T} {w w' u u' : List Lt} (h : Rel t w t' u) (h' : HRel t' w' u') :
    HRel t (w ++ w') (u ++ u') := by
  constructor
  · intro L L' hu
    obtain ⟨M, h₁, h₂⟩ := hu.split
    exact .right (h.proc L M h₁) (h'.proc M L' h₂)
  · intro L hu
    rcases hu.split with h₁ | ⟨M, h₁, h₂⟩
    · exact (h.halt L h₁).left
    · exact .right (h.proc L M h₁) (h'.halt M h₂)

theorem HRel.more {t : T} {w u : List Lt} (w' : List Lt) (h : HRel t w u) : HRel t (w ++ w') u :=
  ⟨fun L L' hu => (h.proc L L' hu).left, fun L hu => (h.halt L hu).left⟩

theorem Rel.node {a a' b b' : T} {w u v : List Lt} (h h' : UInt64) (ha : Rel a w a' u) (hb : Rel b u b' v) :
    Rel (.node h a b) w (.node h' a' b') v :=
  ⟨fun L L' hv => ha.proc _ _ (hb.proc L L' hv), fun L hv => ha.halt _ (hb.halt L hv)⟩

/-- The right half works through its word, the left half halts. -/
theorem Rel.nodeH {a a' b : T} {w u v : List Lt} (h : UInt64) (ha : Rel a w a' u) (hb : HRel b u v) :
    HRel (.node h a b) w v :=
  ⟨fun L L' hv => ha.halt _ (hb.proc L L' hv), fun L hv => ha.halt _ (hb.halt L hv)⟩

/-- The right half halts, the left half has worked through what it got. -/
theorem HRel.node {a b b' : T} {w u v : List Lt} (h : UInt64) (ha : HRel a w u) (hb : Rel b u b' v) :
    HRel (.node h a b) w v :=
  ⟨fun L L' hv => ha.proc _ _ (hb.proc L L' hv), fun L hv => ha.halt _ (hb.halt L hv)⟩

/-- The left half halts first. -/
theorem HRel.nodeH {a b : T} {w u v : List Lt} (h : UInt64) (ha : HRel a w u) (hb : HRel b u v) :
    HRel (.node h a b) w v :=
  ⟨fun L L' hv => ha.halt _ (hb.proc L L' hv), fun L hv => ha.halt _ (hb.halt L hv)⟩

/-- A run that comes to a halting configuration halts. -/
theorem halts_after {n : Nat} {c d : Config} (h : steps n c = some d) (hd : Halts trans d) : Halts trans c := by
  obtain ⟨k, e, h₁, h₂⟩ := hd
  exact ⟨n + k, e, steps_seq trans h h₁, h₂⟩

theorem proc_of {L L' : Tape} {x : Lt}
    (h : ∀ R, ∃ n, steps n ⟨tail L, cons (L 0) R, x.st⟩ = some ⟨L', R, x.back⟩) : ProcW L [x] L' := .one h

theorem halt_of {L : Tape} {x : Lt} (h : ∀ R, Halts trans ⟨tail L, cons (L 0) R, x.st⟩) : HaltW L [x] := .inl h

/-- A cell that passes on one letter. -/
theorem Rel.leaf1 {c c' m : Bool} {x y : Lt}
    (h₁ : ∀ L R, steps 1 ⟨L, cons c R, x.st⟩ = some ⟨tail L, cons (L 0) (cons m R), y.st⟩)
    (h₂ : ∀ L R, steps 1 ⟨L, cons m R, y.back⟩ = some ⟨cons c' L, R, x.back⟩) :
    Rel (.leaf c) [x] (.leaf c') [y] := by
  constructor
  · rintro L L' ⟨M, h, rfl⟩
    refine proc_of fun R => ?_
    obtain ⟨n, e⟩ := h (cons m R)
    exact ⟨_, steps_seq trans (steps_seq trans (h₁ L R) e) (h₂ M R)⟩
  · rintro L (h | ⟨M, _, h⟩)
    · exact halt_of fun R => halts_after (h₁ L R) (h _)
    · exact h.elim

/-- A cell that passes on two letters. -/
theorem Rel.leaf2 {c c' m m' : Bool} {x y z : Lt}
    (h₁ : ∀ L R, steps 1 ⟨L, cons c R, x.st⟩ = some ⟨tail L, cons (L 0) (cons m R), y.st⟩)
    (h₂ : ∀ L R, steps 1 ⟨L, cons m R, y.back⟩ = some ⟨tail L, cons (L 0) (cons m' R), z.st⟩)
    (h₃ : ∀ L R, steps 1 ⟨L, cons m' R, z.back⟩ = some ⟨cons c' L, R, x.back⟩) :
    Rel (.leaf c) [x] (.leaf c') [y, z] := by
  constructor
  · rintro L L' ⟨M, h, N, h', rfl⟩
    refine proc_of fun R => ?_
    obtain ⟨n, e⟩ := h (cons m R)
    obtain ⟨n', e'⟩ := h' (cons m' R)
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (h₁ L R) e) (h₂ M R)) e') (h₃ N R)⟩
  · rintro L (h | ⟨M, h, h' | ⟨N, _, h'⟩⟩)
    · exact halt_of fun R => halts_after (h₁ L R) (h _)
    · refine halt_of fun R => ?_
      obtain ⟨n, e⟩ := h (cons m R)
      exact halts_after (steps_seq trans (steps_seq trans (h₁ L R) e) (h₂ M R)) (h' _)
    · exact h'.elim

/-- A cell that passes on three letters. -/
theorem Rel.leaf3 {c c' m m' m'' : Bool} {x y z v : Lt}
    (h₁ : ∀ L R, steps 1 ⟨L, cons c R, x.st⟩ = some ⟨tail L, cons (L 0) (cons m R), y.st⟩)
    (h₂ : ∀ L R, steps 1 ⟨L, cons m R, y.back⟩ = some ⟨tail L, cons (L 0) (cons m' R), z.st⟩)
    (h₃ : ∀ L R, steps 1 ⟨L, cons m' R, z.back⟩ = some ⟨tail L, cons (L 0) (cons m'' R), v.st⟩)
    (h₄ : ∀ L R, steps 1 ⟨L, cons m'' R, v.back⟩ = some ⟨cons c' L, R, x.back⟩) :
    Rel (.leaf c) [x] (.leaf c') [y, z, v] := by
  constructor
  · rintro L L' ⟨M, h, N, h', K, h'', rfl⟩
    refine proc_of fun R => ?_
    obtain ⟨n, e⟩ := h (cons m R)
    obtain ⟨n', e'⟩ := h' (cons m' R)
    obtain ⟨n'', e''⟩ := h'' (cons m'' R)
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans
      (h₁ L R) e) (h₂ M R)) e') (h₃ N R)) e'') (h₄ K R)⟩
  · rintro L (h | ⟨M, h, h' | ⟨N, h', h'' | ⟨K, _, h''⟩⟩⟩)
    · exact halt_of fun R => halts_after (h₁ L R) (h _)
    · refine halt_of fun R => ?_
      obtain ⟨n, e⟩ := h (cons m R)
      exact halts_after (steps_seq trans (steps_seq trans (h₁ L R) e) (h₂ M R)) (h' _)
    · refine halt_of fun R => ?_
      obtain ⟨n, e⟩ := h (cons m R)
      obtain ⟨n', e'⟩ := h' (cons m' R)
      exact halts_after (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (h₁ L R) e) (h₂ M R)) e')
        (h₃ N R)) (h'' _)
    · exact h''.elim

/-- A cell that answers at once. -/
theorem Rel.leaf0 {c c' : Bool} {x : Lt}
    (h : ∀ L R, steps 1 ⟨L, cons c R, x.st⟩ = some ⟨cons c' L, R, x.back⟩) : Rel (.leaf c) [x] (.leaf c') [] := by
  constructor
  · rintro L L' rfl
    exact proc_of fun R => ⟨1, h L R⟩
  · exact fun _ h => h.elim

/-! The rules. -/

theorem r0A : Rel (.leaf false) [.A] (.leaf true) [] := .leaf0 fun _ _ => rfl
theorem r0C : Rel (.leaf false) [.C] (.leaf false) [.A] := .leaf1 (m := true) (fun _ _ => rfl) (fun _ _ => rfl)
theorem r0D : Rel (.leaf false) [.D] (.leaf true) [.C, .A, .C] :=
  .leaf3 (m := true) (m' := false) (m'' := false) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
theorem r0F : Rel (.leaf false) [.F] (.leaf false) [] := .leaf0 fun _ _ => rfl
theorem r0E : Rel (.leaf false) [.E0] (.leaf true) [] := .leaf0 fun _ _ => rfl
theorem r1A : Rel (.leaf true) [.A] (.leaf true) [.A, .C] :=
  .leaf2 (m := false) (m' := false) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
theorem r1C : Rel (.leaf true) [.C] (.leaf false) [.D] := .leaf1 (m := true) (fun _ _ => rfl) (fun _ _ => rfl)
/-- D on a 1, when the neighbour holds a 0. -/
theorem r1D0 : Rel (.leaf true) [.D] (.leaf false) [.E0] := .leaf1 (m := false) (fun _ _ => rfl) (fun _ _ => rfl)
/-- D on a 1, when the neighbour holds a 1. -/
theorem r1D1 : Rel (.leaf true) [.D] (.leaf true) [.E1, .C] :=
  .leaf2 (m := false) (m' := false) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
theorem r1E : Rel (.leaf true) [.E1] (.leaf true) [.F, .C] :=
  .leaf2 (m := false) (m' := false) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
/-- F on a 1: the machine halts. -/
theorem r1F : HRel (.leaf true) [.F] [] :=
  ⟨fun _ _ _ => halt_of fun _ => ⟨0, _, rfl, rfl⟩, fun _ h => h.elim⟩

end H69753.Cascade
