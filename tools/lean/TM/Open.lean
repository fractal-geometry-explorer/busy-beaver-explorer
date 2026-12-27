import TM.Cut

/-!
# A checked run-length simulator for a tape with an unknown side

`TM/RLE.lean` simulates a whole tape (runs, then blank).  Here both sides end in an **unknown** tape: a side is a
list of runs `(w, n)` in front of a tape `T` that the simulator never reads, and every move is proved for every `T`
(`OC.cfg c L R`).  A move that would read past the known runs fails.  This is what the far end of a cut needs
(`TM/Cut.lean`): its run is the same whatever the near side holds.

Moves:

* one ordinary step (`ostep`);
* a crossing of a run `w^n` (`crossR`, `crossL`), with a few literal cells `x` between the head and the run
  (`x w^n = w'^n x`, a rotation) and `j` literal cells carried behind the head; the one-copy rule is checked by a
  bounded simulation (`bsteps` of `TM/RLE.lean`) and lifted by `cross_r` / `cross_l`.

`excursion` runs moves by itself (crossings from a table of hints, else a step) until the right side is used up
(`.out`: the head is about to read the unknown tape), the machine halts (`.halt`) or it cannot go on (`.stuck`).
`farNext` adds the hand-back: a table that says, for each way the head leaves, how it is handed back
(`handback`), and so gives the far end's map for `Cut.halts_of_far`.  Only soundness is proved; the hints and the
fuel are unverified and can only make a run stuck.
-/

namespace TM

namespace Open

open MR (Reach)

variable {Q : Type}

/-! ## Sides in front of an unknown tape -/

/-- The tape a side stands for, in front of the tape `T`. -/
def den : Side → Tape → Tape
  | [], T => T
  | (w, n) :: s, T => rep n w (den s T)

@[simp] theorem den_nil (T : Tape) : den [] T = T := rfl
@[simp] theorem den_cons (w : List Bool) (n : Nat) (s : Side) (T : Tape) :
    den ((w, n) :: s) T = rep n w (den s T) := rfl

/-- Blank cells at the end of a side are part of blank tape. -/
theorem den_pad_blank (k : Nat) : ∀ s : Side, den (s ++ [([false], k)]) blank = den s blank
  | [] => by
    show rep k [false] blank = blank
    exact MR.rep_allF_blank (by rfl) k
  | (w, n) :: s => by
    show rep n w (den (s ++ [([false], k)]) blank) = rep n w (den s blank)
    rw [den_pad_blank k s]

/-- A literal word in front. -/
def lit (u : List Bool) (s : Side) : Side := if u = [] then s else (u, 1) :: s

theorem den_lit (u : List Bool) (s : Side) (T : Tape) : den (lit u s) T = app u (den s T) := by
  unfold lit
  split
  · rename_i h; subst h; rfl
  · rfl

/-- A run in front, dropped when empty. -/
def run (w : List Bool) (n : Nat) (s : Side) : Side := if n = 0 then s else (w, n) :: s

theorem den_run (w : List Bool) (n : Nat) (s : Side) (T : Tape) : den (run w n s) T = rep n w (den s T) := by
  unfold run
  split
  · rename_i h; subst h; rfl
  · rfl

/-- A run in front, merged with the first run when that is the same word. -/
def runM (w : List Bool) (n : Nat) (s : Side) : Side :=
  match s with
  | (w', m) :: s' => if w' = w then (w, n + m) :: s' else run w n s
  | [] => run w n []

theorem den_runM (w : List Bool) (n : Nat) (s : Side) (T : Tape) : den (runM w n s) T = rep n w (den s T) := by
  unfold runM
  match s with
  | [] => exact den_run w n [] T
  | (w', m) :: s' =>
    simp only
    split
    · rename_i h; subst h; simp [rep_add]
    · exact den_run w n _ T

/-- The first cell and the rest; `none` when the known runs are used up. -/
def pop : Side → Option (Bool × Side)
  | [] => none
  | ([], _) :: s => pop s
  | (a :: w, n) :: s => if n = 0 then pop s else some (a, lit w (run (a :: w) (n - 1) s))

theorem pop_spec : ∀ (s : Side) (a : Bool) (s' : Side), pop s = some (a, s') →
    ∀ T : Tape, den s T = cons a (den s' T)
  | [], a, s', h, T => by simp [pop] at h
  | ([], n) :: s, a, s', h, T => by
    simp only [pop] at h
    rw [den_cons, rep_nil_word]
    exact pop_spec s a s' h T
  | (b :: w, n) :: s, a, s', h, T => by
    simp only [pop] at h
    split at h
    · rename_i hn; subst hn
      exact pop_spec s a s' h T
    · rename_i hn
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have e : n = (n - 1) + 1 := by omega
      rw [den_cons, den_lit, den_run]
      conv => lhs; rw [e, rep_succ]
      rfl

/-- One cell in front; it joins a literal word. -/
def push (b : Bool) : Side → Side
  | (w, n) :: s => if n = 1 then (b :: w, 1) :: s else ([b], 1) :: (w, n) :: s
  | [] => [([b], 1)]

theorem den_push (b : Bool) (s : Side) (T : Tape) : den (push b s) T = cons b (den s T) := by
  match s with
  | [] => rfl
  | (w, n) :: s =>
    simp only [push]
    split
    · rename_i h; subst h; rfl
    · rfl

/-- The first `j` cells. -/
def peel : Nat → Side → Option (List Bool × Side)
  | 0, s => some ([], s)
  | j + 1, s =>
    match pop s with
    | none => none
    | some (a, s') =>
      match peel j s' with
      | none => none
      | some (u, s'') => some (a :: u, s'')

theorem peel_spec : ∀ (j : Nat) (s : Side) (u : List Bool) (s' : Side), peel j s = some (u, s') →
    ∀ T : Tape, den s T = app u (den s' T)
  | 0, s, u, s', h, T => by
    simp [peel] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | j + 1, s, u, s', h, T => by
    simp only [peel] at h
    cases e : pop s with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨a, s₁⟩ := p
      rw [e] at h
      simp only at h
      cases e2 : peel j s₁ with
      | none => rw [e2] at h; cases h
      | some p2 =>
        obtain ⟨u₁, s₂⟩ := p2
        rw [e2] at h
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        rw [pop_spec s a s₁ e T, peel_spec j s₁ u₁ s₂ e2 T]
        rfl

/-- A run to cross, with the literal cells `x` in front of it when `hx`. -/
def splitX (hx : Bool) (s : Side) : Option (List Bool × List Bool × Nat × Side) :=
  match hx, s with
  | true, (x, m) :: (w, n) :: s' => if m = 1 then some (x, w, n, s') else none
  | false, (w, n) :: s' => some ([], w, n, s')
  | _, _ => none

theorem splitX_spec {hx : Bool} {s : Side} {x w : List Bool} {n : Nat} {s' : Side}
    (h : splitX hx s = some (x, w, n, s')) (T : Tape) : den s T = app x (rep n w (den s' T)) := by
  unfold splitX at h
  split at h
  · split at h
    · rename_i hm; subst hm
      simp at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · cases h
  · simp at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  · cases h

/-! ## Configurations and moves -/

/-- A configuration with both sides as runs in front of unknown tape. -/
structure OC (Q : Type) where
  l : Side
  r : Side
  st : Q
  deriving DecidableEq

/-- The configuration `c` stands for, with `L` and `R` beyond its runs. -/
def OC.cfg (c : OC Q) (L R : Tape) : Cfg Q := ⟨den c.l L, den c.r R, c.st⟩

section
variable [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The outcome of one step. -/
inductive SR (Q : Type) where
  | cont (c : OC Q)
  | halt
  | outR
  | outL

/-- One ordinary step. -/
def ostep (c : OC Q) : SR Q :=
  match pop c.r with
  | none => .outR
  | some (a, r') =>
    match δ c.st a with
    | none => .halt
    | some (w, .R, s) => .cont ⟨push w c.l, r', s⟩
    | some (w, .L, s) =>
      match pop c.l with
      | none => .outL
      | some (b, l') => .cont ⟨l', push b (push w r'), s⟩

omit [DecidableEq Q] in
theorem ostep_cont {c c' : OC Q} (h : ostep δ c = .cont c') (L R : Tape) :
    step δ (c.cfg L R) = some (c'.cfg L R) := by
  unfold ostep at h
  cases e : pop c.r with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨a, r'⟩ := p
    rw [e] at h
    simp only at h
    have hr := pop_spec c.r a r' e R
    unfold step OC.cfg
    simp only
    rw [hr, cons_zero]
    cases e2 : δ c.st a with
    | none => rw [e2] at h; cases h
    | some t =>
      obtain ⟨w, d, s⟩ := t
      rw [e2] at h
      cases d with
      | R =>
        simp only at h
        injection h with h
        subst h
        simp only [den_push, tail_cons]
      | L =>
        simp only at h
        cases e3 : pop c.l with
        | none => rw [e3] at h; cases h
        | some p3 =>
          obtain ⟨b, l'⟩ := p3
          rw [e3] at h
          simp only at h
          injection h with h
          subst h
          have hl := pop_spec c.l b l' e3 L
          simp only [den_push, tail_cons]
          rw [hl]
          rfl

omit [DecidableEq Q] in
theorem ostep_halt {c : OC Q} (h : ostep δ c = .halt) (L R : Tape) : step δ (c.cfg L R) = none := by
  unfold ostep at h
  cases e : pop c.r with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨a, r'⟩ := p
    rw [e] at h
    simp only at h
    have hr := pop_spec c.r a r' e R
    unfold step OC.cfg
    simp only
    rw [hr, cons_zero]
    cases e2 : δ c.st a with
    | none => rfl
    | some t =>
      obtain ⟨w, d, s⟩ := t
      rw [e2] at h
      cases d with
      | R => cases h
      | L =>
        simp only at h
        cases e3 : pop c.l with
        | none => rw [e3] at h; cases h
        | some p3 => rw [e3] at h; cases h

/-- Cross a run `w^n` on the right (`x` in front of it when `hx`), `j` cells on the left carried along, one copy in
`s` steps. -/
def crossR (hx : Bool) (j s : Nat) (c : OC Q) : Option (OC Q) :=
  match splitX hx c.r with
  | none => none
  | some (x, w, n, r') =>
    if x ++ w = (x ++ w).take w.length ++ x then
      match peel j c.l with
      | none => none
      | some (u, l'') =>
        match bsteps δ s (u, (x ++ w).take w.length, c.st) with
        | some (ll, [], q') =>
          if q' = c.st ∧ ll.take u.length = u then
            some ⟨lit u (runM (ll.drop u.length) n l''), lit x r', c.st⟩
          else none
        | _ => none
    else none

theorem crossR_spec {hx : Bool} {j s : Nat} {c c' : OC Q} (h : crossR δ hx j s c = some c') (L R : Tape) :
    Reach δ (c.cfg L R) (c'.cfg L R) := by
  obtain ⟨l, r, q⟩ := c
  unfold crossR at h
  simp only at h
  cases es : splitX hx r with
  | none => rw [es] at h; cases h
  | some p =>
    obtain ⟨x, w, n, r'⟩ := p
    rw [es] at h
    simp only at h
    split at h
    · rename_i hrot
      cases ep : peel j l with
      | none => rw [ep] at h; cases h
      | some p2 =>
        obtain ⟨u, l''⟩ := p2
        rw [ep] at h
        simp only at h
        cases eb : bsteps δ s (u, (x ++ w).take w.length, q) with
        | none => rw [eb] at h; cases h
        | some t =>
          obtain ⟨ll, rr, q'⟩ := t
          rw [eb] at h
          match rr, h with
          | [], h =>
            simp only at h
            split at h
            · rename_i hc
              obtain ⟨hq, hu⟩ := hc
              subst hq
              injection h with h
              subst h
              have one : ∀ L R : Tape, steps δ s ⟨app u L, app ((x ++ w).take w.length) R, q'⟩ =
                  some ⟨app u (app (ll.drop u.length) L), R, q'⟩ := by
                intro L R
                have := bsteps_spec δ s eb L R
                have e : u ++ ll.drop u.length = ll := by
                  conv => rhs; rw [← List.take_append_drop u.length ll]
                  rw [hu]
                rw [app_app, e]
                exact this
              have hc := cross_r δ one n (den l'' L) (app x (den r' R))
              refine ⟨n * s, ?_⟩
              unfold OC.cfg
              simp only [den_lit, den_runM]
              rw [peel_spec j l u l'' ep L, splitX_spec es R, rep_rotate n x w _ hrot]
              exact hc
            · cases h
    · cases h

/-- Cross a run `w^n` on the left (`x` in front of it when `hx`), `j` cells on the right carried along, one copy in
`s` steps. -/
def crossL (hx : Bool) (j s : Nat) (c : OC Q) : Option (OC Q) :=
  match splitX hx c.l with
  | none => none
  | some (x, w, n, l') =>
    if x ++ w = (x ++ w).take w.length ++ x then
      match peel j c.r with
      | none => none
      | some (u, r'') =>
        match bsteps δ s ((x ++ w).take w.length, u, c.st) with
        | some ([], rr, q') =>
          if q' = c.st ∧ rr.take u.length = u then
            some ⟨lit x l', lit u (runM (rr.drop u.length) n r''), c.st⟩
          else none
        | _ => none
    else none

theorem crossL_spec {hx : Bool} {j s : Nat} {c c' : OC Q} (h : crossL δ hx j s c = some c') (L R : Tape) :
    Reach δ (c.cfg L R) (c'.cfg L R) := by
  obtain ⟨l, r, q⟩ := c
  unfold crossL at h
  simp only at h
  cases es : splitX hx l with
  | none => rw [es] at h; cases h
  | some p =>
    obtain ⟨x, w, n, l'⟩ := p
    rw [es] at h
    simp only at h
    split at h
    · rename_i hrot
      cases ep : peel j r with
      | none => rw [ep] at h; cases h
      | some p2 =>
        obtain ⟨u, r''⟩ := p2
        rw [ep] at h
        simp only at h
        cases eb : bsteps δ s ((x ++ w).take w.length, u, q) with
        | none => rw [eb] at h; cases h
        | some t =>
          obtain ⟨ll, rr, q'⟩ := t
          rw [eb] at h
          match ll, h with
          | [], h =>
            simp only at h
            split at h
            · rename_i hc
              obtain ⟨hq, hu⟩ := hc
              subst hq
              injection h with h
              subst h
              have one : ∀ L R : Tape, steps δ s ⟨app ((x ++ w).take w.length) L, app u R, q'⟩ =
                  some ⟨L, app u (app (rr.drop u.length) R), q'⟩ := by
                intro L R
                have := bsteps_spec δ s eb L R
                have e : u ++ rr.drop u.length = rr := by
                  conv => rhs; rw [← List.take_append_drop u.length rr]
                  rw [hu]
                rw [app_app, e]
                exact this
              have hc := cross_l δ one n (app x (den l' L)) (den r'' R)
              refine ⟨n * s, ?_⟩
              unfold OC.cfg
              simp only [den_lit, den_runM]
              rw [peel_spec j r u r'' ep R, splitX_spec es L, rep_rotate n x w _ hrot]
              exact hc
            · cases h
    · cases h

/-! ## The excursion -/

/-- A crossing hint: in state `q`, facing a run of the word `w` with `x` in front of it, on the right (`right`) or on
the left, carry `j` cells and cross one copy in `s` steps. -/
structure Hint (Q : Type) where
  right : Bool
  q : Q
  x : List Bool
  w : List Bool
  j : Nat
  s : Nat

/-- The hint for this state and this side, if any; only runs of at least 3 copies are looked up. -/
def findHint (hs : List (Hint Q)) (right : Bool) (q : Q) (s : Side) : Option (Bool × Hint Q) :=
  match s with
  | (w, n) :: (w2, n2) :: _ =>
    if 3 ≤ n then (hs.find? fun h => h.right == right && decide (h.q = q) && h.x.isEmpty && h.w == w).map ((false, ·))
    else if n = 1 ∧ 3 ≤ n2 then
      (hs.find? fun h => h.right == right && decide (h.q = q) && h.x == w && h.w == w2).map ((true, ·))
    else none
  | [(w, n)] =>
    if 3 ≤ n then (hs.find? fun h => h.right == right && decide (h.q = q) && h.x.isEmpty && h.w == w).map ((false, ·))
    else none
  | [] => none

/-- A crossing from the hints, if one applies. -/
def tryCross (hs : List (Hint Q)) (c : OC Q) : Option (OC Q) :=
  match findHint hs true c.st c.r with
  | some (hx, h) => crossR δ hx h.j h.s c
  | none =>
    match findHint hs false c.st c.l with
    | some (hx, h) => crossL δ hx h.j h.s c
    | none => none

theorem tryCross_spec {hs : List (Hint Q)} {c c' : OC Q} (h : tryCross δ hs c = some c') (L R : Tape) :
    Reach δ (c.cfg L R) (c'.cfg L R) := by
  unfold tryCross at h
  split at h
  · exact crossR_spec δ h L R
  · split at h
    · exact crossL_spec δ h L R
    · cases h

/-- How an excursion ends. -/
inductive ER (Q : Type) where
  | out (c : OC Q)
  | halt
  | stuck

/-- Run until the right side is used up, a halt, or the end of the fuel. -/
def excursion (hs : List (Hint Q)) : Nat → OC Q → ER Q
  | 0, _ => .stuck
  | fuel + 1, c =>
    match tryCross δ hs c with
    | some c' => excursion hs fuel c'
    | none =>
      match ostep δ c with
      | .cont c' => excursion hs fuel c'
      | .halt => .halt
      | .outR => .out c
      | .outL => .stuck

theorem excursion_out (hs : List (Hint Q)) : ∀ (fuel : Nat) (c c' : OC Q), excursion δ hs fuel c = .out c' →
    ∀ L R : Tape, Reach δ (c.cfg L R) (c'.cfg L R)
  | 0, c, c', h, L, R => by simp [excursion] at h
  | fuel + 1, c, c', h, L, R => by
    simp only [excursion] at h
    cases e : tryCross δ hs c with
    | some d =>
      rw [e] at h
      exact (tryCross_spec δ e L R).trans δ (excursion_out hs fuel d c' h L R)
    | none =>
      rw [e] at h
      simp only at h
      cases e2 : ostep δ c with
      | cont d =>
        rw [e2] at h
        exact Reach.trans δ ⟨1, by simp [steps, ostep_cont δ e2 L R]⟩ (excursion_out hs fuel d c' h L R)
      | halt => rw [e2] at h; cases h
      | outR => rw [e2] at h; injection h with h; subst h; exact Reach.refl δ _
      | outL => rw [e2] at h; cases h

theorem excursion_halt (hs : List (Hint Q)) : ∀ (fuel : Nat) (c : OC Q), excursion δ hs fuel c = .halt →
    ∀ L R : Tape, Halts δ (c.cfg L R)
  | 0, c, h, L, R => by simp [excursion] at h
  | fuel + 1, c, h, L, R => by
    simp only [excursion] at h
    cases e : tryCross δ hs c with
    | some d =>
      rw [e] at h
      exact (tryCross_spec δ e L R).halts δ (excursion_halt hs fuel d h L R)
    | none =>
      rw [e] at h
      simp only at h
      cases e2 : ostep δ c with
      | cont d =>
        rw [e2] at h
        exact Reach.halts δ ⟨1, by simp [steps, ostep_cont δ e2 L R]⟩ (excursion_halt hs fuel d h L R)
      | halt => exact ⟨0, c.cfg L R, rfl, ostep_halt δ e2 L R⟩
      | outR => rw [e2] at h; cases h
      | outL => rw [e2] at h; cases h

/-! ## The far end of a cut -/

/-- One way the head leaves the far end and is handed back: it leaves in state `q` with the literal cells `u` behind
it (on the left) and a run of the word `v` after them; it is handed back in state `q2` on the cells `u2`, with `u`
gone and the run of `v` first on the left. -/
structure Port (Q : Type) where
  q : Q
  u : List Bool
  v : List Bool
  q2 : Q
  u2 : List Bool

/-- The configuration handed back for an out-configuration, by the first port that fits.  The cells behind the head
are the literal word on top of the left side (none when a run is on top). -/
def handback (ps : List (Port Q)) (o : OC Q) : Option (OC Q) :=
  match o.r, o.l with
  | [], (u, m) :: rest =>
    if m = 1 then
      match rest with
      | (v, _) :: _ =>
        if u = [] then none else
        (ps.find? fun p => decide (p.q = o.st) && p.u == u && p.v == v).map fun p => ⟨rest, [(p.u2, 1)], p.q2⟩
      | [] => none
    else
      (ps.find? fun p => decide (p.q = o.st) && p.u.isEmpty && p.v == u).map fun p => ⟨o.l, [(p.u2, 1)], p.q2⟩
  | _, _ => none

/-- A state of the far end: the configuration in which the head last left (`o`) and the one in which it is handed
back (`i`). -/
structure FS (Q : Type) where
  o : OC Q
  i : OC Q
  deriving DecidableEq

/-- The far end's map: run the excursion from the handed-back configuration, then hand back. -/
def farNext (hs : List (Hint Q)) (ps : List (Port Q)) (fuel : Nat) (φ : FS Q) : Cut.Res (FS Q) :=
  match excursion δ hs fuel φ.i with
  | .halt => .halt
  | .stuck => .stuck
  | .out o =>
    match handback ps o with
    | none => .stuck
    | some i => .next ⟨o, i⟩

/-- The far end's run from a handed-back configuration to the next out-configuration, for every near tape. -/
theorem farNext_run (hs : List (Hint Q)) (ps : List (Port Q)) (fuel : Nat) (φ φ' : FS Q)
    (h : farNext δ hs ps fuel φ = .next φ') (L T : Tape) : Reach δ (φ.i.cfg L T) (φ'.o.cfg L T) := by
  unfold farNext at h
  cases e : excursion δ hs fuel φ.i with
  | halt => rw [e] at h; cases h
  | stuck => rw [e] at h; cases h
  | out o =>
    rw [e] at h
    simp only at h
    cases e2 : handback ps o with
    | none => rw [e2] at h; cases h
    | some i =>
      rw [e2] at h
      injection h with h
      subst h
      exact excursion_out δ hs fuel φ.i o e L T

theorem farNext_halt (hs : List (Hint Q)) (ps : List (Port Q)) (fuel : Nat) (φ : FS Q)
    (h : farNext δ hs ps fuel φ = .halt) (L T : Tape) : Halts δ (φ.i.cfg L T) := by
  unfold farNext at h
  cases e : excursion δ hs fuel φ.i with
  | halt => exact excursion_halt δ hs fuel φ.i e L T
  | stuck => rw [e] at h; cases h
  | out o =>
    rw [e] at h
    simp only at h
    cases e2 : handback ps o with
    | none => rw [e2] at h; cases h
    | some i => rw [e2] at h; cases h

/-- What a hand-back is, for the proof of the near end: the out- and in-configurations of a state reached by
`farNext` differ exactly by a port.  The far side `F` starts with a run of the port's word `v`. -/
theorem farNext_port (hs : List (Hint Q)) (ps : List (Port Q)) (fuel : Nat) (φ φ' : FS Q)
    (h : farNext δ hs ps fuel φ = .next φ') :
    ∃ p, p ∈ ps ∧ ∃ (n : Nat) (rest : Side), φ'.o = ⟨lit p.u ((p.v, n) :: rest), [], p.q⟩ ∧
      φ'.i = ⟨(p.v, n) :: rest, [(p.u2, 1)], p.q2⟩ := by
  unfold farNext at h
  cases e : excursion δ hs fuel φ.i with
  | halt => rw [e] at h; cases h
  | stuck => rw [e] at h; cases h
  | out o =>
    rw [e] at h
    simp only at h
    cases e2 : handback ps o with
    | none => rw [e2] at h; cases h
    | some i =>
      rw [e2] at h
      injection h with h
      subst h
      obtain ⟨ol, or, oq⟩ := o
      match or, ol, e2 with
      | [], (u, m) :: rest, e2 =>
        simp only [handback] at e2
        split at e2
        · rename_i hm
          subst hm
          match rest, e2 with
          | (v, n) :: rest', e2 =>
            simp only at e2
            split at e2
            · cases e2
            · rename_i hne
              cases ef : ps.find? (fun p => decide (p.q = oq) && p.u == u && p.v == v) with
              | none => rw [ef] at e2; cases e2
              | some p =>
                rw [ef] at e2
                simp at e2
                subst e2
                have hp := List.find?_some ef
                have hmem := List.mem_of_find?_eq_some ef
                simp at hp
                obtain ⟨⟨hq, hu⟩, hv⟩ := hp
                subst hq; subst hu; subst hv
                exact ⟨p, hmem, n, rest', by simp [lit, hne], rfl⟩
          | [], e2 => cases e2
        · cases ef : ps.find? (fun p => decide (p.q = oq) && p.u.isEmpty && p.v == u) with
          | none => rw [ef] at e2; cases e2
          | some p =>
            rw [ef] at e2
            simp at e2
            subst e2
            have hp := List.find?_some ef
            have hmem := List.mem_of_find?_eq_some ef
            simp at hp
            obtain ⟨⟨hq, hu⟩, hv⟩ := hp
            subst hq; subst hv
            exact ⟨p, hmem, m, rest, by simp [lit, hu], rfl⟩
      | [], [], e2 => simp [handback] at e2
      | _ :: _, _, e2 => simp [handback] at e2

/-- **The far end of a cut halts the machine**, given the near end's hand-backs: `Cut.halts_of_far` for `farNext`,
with blank tape beyond the far end. -/
theorem halts_of_farNext (hs : List (Hint Q)) (ps : List (Port Q)) (fuel : Nat) {P : Nat → FS Q → Tape → Prop}
    (near : ∀ b φ φ' T, farNext δ hs ps fuel φ = .next φ' → P (b + 1) φ T →
      ∃ T', Reach δ (φ'.o.cfg blank T) (φ'.i.cfg blank T') ∧ P b φ' T')
    {b : Nat} {φ : FS Q} {T : Tape} (h : Cut.runsOut (farNext δ hs ps fuel) b φ = true) (hP : P b φ T) :
    Halts δ (φ.i.cfg blank T) :=
  Cut.halts_of_far δ (inC := fun φ T => φ.i.cfg blank T) (outC := fun φ T => φ.o.cfg blank T)
    (fun φ φ' e T => farNext_run δ hs ps fuel φ φ' e blank T)
    (fun φ e T => farNext_halt δ hs ps fuel φ e blank T) near b φ T h hP

end

end Open

end TM
