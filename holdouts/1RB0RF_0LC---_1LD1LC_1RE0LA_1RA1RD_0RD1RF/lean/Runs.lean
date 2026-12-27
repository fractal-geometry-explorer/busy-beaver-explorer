import Machine
import TM.MapOrbit

/-!
# The tape as two lists of run lengths

Read outwards from the head, each side of the tape is a list of numbers, the lengths of the runs of 1s between
neighbouring 0s: `[2, 0, 1]` is `11 0 0 1 0 0 0 ...` (`enc`; a run may have length 0, and beyond its end a list is all 0).
On such lists the machine is the map `next`, ten rules in four modes and one halting case, for lists of any length and runs of any size.

* `halts_iff_runs`: the machine halts from blank tape if and only if the orbit of `next` from the empty lists stops.
  `halts_iff_from` says so for any pair of lists, and with `cfg_blank` for blank tape in states A, C, D and E, which
  are the starts of this machine and of the three holdouts with the same table.
* `halt_needs_cut`: a halt needs a *cut in front of a 0* before it. A cut is mode D turning at a run of length 1 while the
  run behind it is empty; it is the only rule that can put two empty runs side by side inside the tape.

Kernel only.
-/

namespace H83242

open TM

/-- One side of the tape: runs of 1s, each closed by a 0. -/
def enc : List Nat → Tape
  | [] => blank
  | n :: t => rep n [true] (cons false (enc t))

/-- The first run (0 beyond the end). -/
def hd : List Nat → Nat
  | [] => 0
  | n :: _ => n

/-- The other runs. -/
def tl : List Nat → List Nat
  | [] => []
  | _ :: t => t

inductive Mode where
  | A | C | D | E
  deriving DecidableEq, Repr

structure RL where
  m : Mode
  l : List Nat
  r : List Nat
  deriving DecidableEq, Repr

/-- The rules. In modes A, D and E the head is on the first cell of `r`; in mode C it is on the 0 between `l` and `r`. -/
def next : RL → Option RL
  | ⟨.C, l, r⟩ =>
    match hd l with
    | 0 => some ⟨.D, (hd (tl l) + 2) :: tl (tl l), r⟩
    | 1 => some ⟨.C, tl (tl l), (hd (tl l) + 1) :: (hd r + 1) :: tl r⟩
    | n + 2 => some ⟨.C, n :: tl l, 1 :: r⟩
  | ⟨.D, l, r⟩ =>
    match hd r, hd l with
    | 0, p => some ⟨.E, (p + 1) :: tl l, tl r⟩
    | a + 1, 0 => some ⟨.C, tl (tl l), (hd (tl l) + 1) :: a :: tl r⟩
    | a + 1, p + 1 => some ⟨.D, 0 :: 0 :: p :: tl l, a :: tl r⟩
  | ⟨.E, l, r⟩ =>
    match hd r with
    | 0 => some ⟨.A, (hd l + 1) :: tl l, tl r⟩
    | a + 1 => some ⟨.D, (hd l + 1) :: tl l, a :: tl r⟩
  | ⟨.A, l, r⟩ =>
    match hd r, hd (tl r) with
    | a + 1, _ => some ⟨.D, 0 :: a :: hd l :: tl l, tl r⟩
    | 0, 0 => some ⟨.C, tl l, (hd l + 1) :: tl (tl r)⟩
    | 0, _ + 1 => none

/-- The configuration a pair of lists stands for. -/
def cfg : RL → Config
  | ⟨.C, l, r⟩ => ⟨enc l, cons false (enc r), .C⟩
  | ⟨.D, l, r⟩ => ⟨enc l, enc r, .D⟩
  | ⟨.E, l, r⟩ => ⟨enc l, enc r, .E⟩
  | ⟨.A, l, r⟩ => ⟨enc l, enc r, .A⟩

theorem enc_eq (l : List Nat) : enc l = rep (hd l) [true] (cons false (enc (tl l))) := by
  cases l with
  | nil => exact cons_false_blank.symm
  | cons n t => rfl

theorem steps_one {c c' : Config} (h : TM.step trans c = some c') : steps 1 c = some c' := by
  show TM.steps trans (0 + 1) c = _
  rw [steps_succ_of_step trans 0 h]; rfl

/-- C runs left over 1s. -/
theorem crossC (k : Nat) : ∀ L R : Tape,
    steps k ⟨tail (rep k [true] (cons false L)), cons (rep k [true] (cons false L) 0) R, .C⟩
      = some ⟨L, cons false (rep k [true] R), .C⟩ := by
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    show TM.steps trans (k + 1) _ = _
    rw [steps_succ_of_step trans k (c' := ⟨tail (rep k [true] (cons false L)),
      cons (rep k [true] (cons false L) 0) (cons true R), .C⟩) rfl]
    have := ih L (cons true R)
    rw [ones_snoc] at this
    exact this

/-- F runs right over 1s, and D follows behind the 0. -/
theorem crossF (k : Nat) : ∀ L R : Tape,
    steps (k + 1) ⟨L, rep k [true] (cons false R), .F⟩ = some ⟨cons false (rep k [true] L), R, .D⟩ := by
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    show TM.steps trans (k + 1 + 1) _ = _
    rw [steps_succ_of_step trans (k + 1) (c' := ⟨cons true L, rep k [true] (cons false R), .F⟩) rfl]
    have := ih (cons true L) R
    rw [ones_snoc] at this
    exact this

theorem plus_mk {n : Nat} {c c' : Config} (h : steps n c = some c') (hn : 0 < n) : Plus trans c c' :=
  plus_of h rfl rfl hn

/-- Every state of the map lands where `next` says. -/
theorem next_ok (s : RL) : Lands trans (fun s c => c = cfg s) (cfg s) (next s) := by
  obtain ⟨m, l, r⟩ := s
  cases m with
  | A =>
    simp only [next, cfg]
    split
    · next _ a hr =>
      refine ⟨_, plus_mk ?_ (Nat.succ_pos (a + 1)), rfl⟩
      rw [enc_eq r, hr, enc_eq l]
      have := crossF a (cons false (enc l)) (enc (tl r))
      rw [enc_eq l] at this
      show TM.steps trans (a + 1 + 1) _ = _
      rw [steps_succ_of_step trans (a + 1) rfl]
      exact this
    · next h0 h1 =>
      have := crossC (hd l + 1) (enc (tl l)) (cons false (enc (tl (tl r))))
      refine ⟨_, plus_mk (n := 2 + (hd l + 1)) ?_ (by omega), rfl⟩
      rw [enc_eq r, h0, enc_eq (tl r), h1, enc_eq l]
      exact steps_seq trans rfl this
    · next b h0 h1 =>
      show Halts trans _
      rw [enc_eq r, h0, enc_eq (tl r), h1]
      exact ⟨1, _, rfl, rfl⟩
  | C =>
    simp only [next, cfg]
    split
    · next h =>
      refine ⟨_, plus_mk (n := 3) ?_ (by omega), rfl⟩
      rw [enc_eq l, h, enc_eq (tl l)]; rfl
    · next h =>
      have := crossC (hd (tl l)) (enc (tl (tl l))) (cons true (cons false (cons true (enc r))))
      rw [ones_snoc, enc_eq r] at this
      refine ⟨_, plus_mk (n := 5 + hd (tl l)) ?_ (by omega), rfl⟩
      rw [enc_eq l, h, enc_eq (tl l), enc_eq r]
      exact steps_seq trans rfl this
    · next n h =>
      refine ⟨_, plus_mk (n := 8) ?_ (by omega), rfl⟩
      rw [enc_eq l, h]; rfl
  | D =>
    simp only [next, cfg]
    split
    · next h =>
      refine ⟨_, plus_mk (n := 1) ?_ (by omega), rfl⟩
      rw [enc_eq r, h, enc_eq l]; rfl
    · next a h0 h1 =>
      have := crossC (hd (tl l)) (enc (tl (tl l))) (cons true (cons false (rep a [true] (cons false (enc (tl r))))))
      rw [ones_snoc] at this
      refine ⟨_, plus_mk (n := 4 + hd (tl l)) ?_ (by omega), rfl⟩
      rw [enc_eq r, h0, enc_eq l, h1, enc_eq (tl l)]
      exact steps_seq trans rfl this
    · next a p h0 h1 =>
      refine ⟨_, plus_mk (n := 3) ?_ (by omega), rfl⟩
      rw [enc_eq r, h0, enc_eq l, h1]; rfl
  | E =>
    simp only [next, cfg]
    split
    · next h =>
      refine ⟨_, plus_mk (n := 1) ?_ (by omega), rfl⟩
      rw [enc_eq r, h, enc_eq l]; rfl
    · next a h =>
      refine ⟨_, plus_mk (n := 1) ?_ (by omega), rfl⟩
      rw [enc_eq r, h, enc_eq l]; rfl

/-- **The machine is the list system**, from any pair of lists. -/
theorem halts_iff_from (s : RL) : Halts trans (cfg s) ↔ ∃ n, orbit next s n = none :=
  halts_iff_orbit (Rel := fun s c => c = cfg s) ⟨0, _, rfl, rfl⟩ (by rintro s c rfl; exact next_ok s)

/-- Blank tape in state A, C, D or E is the pair of empty lists in that mode. -/
def Mode.st : Mode → St
  | .A => .A
  | .C => .C
  | .D => .D
  | .E => .E

theorem cfg_blank (m : Mode) : cfg ⟨m, [], []⟩ = TM.blankCfg m.st := by
  cases m <;> simp [cfg, enc, TM.blankCfg, Mode.st, cons_false_blank]

theorem halts_iff_runs : HaltsFromBlank ↔ ∃ n, orbit next ⟨.A, [], []⟩ n = none :=
  halts_iff_from ⟨.A, [], []⟩

/-! ## What a halt needs -/

/-- Only empty runs. -/
def Zero : List Nat → Prop
  | [] => True
  | n :: t => n = 0 ∧ Zero t

/-- No two neighbouring runs are both empty, except at the end of the tape. -/
def Sep : List Nat → Prop
  | [] => True
  | n :: t => (n = 0 → hd t = 0 → Zero t) ∧ Sep t

/-- Mode D turns at a run of length 1, with an empty run behind it, in front of an empty run that is not the end of the tape. -/
def BadCut (s : RL) : Prop := s.m = .D ∧ hd s.l = 0 ∧ hd s.r = 1 ∧ hd (tl s.r) = 0 ∧ ¬ Zero (tl s.r)

def Inv : RL → Prop
  | ⟨.C, _, r⟩ => Sep r
  | ⟨.D, _, r⟩ => Sep (tl r)
  | ⟨.E, _, r⟩ => Sep r
  | ⟨.A, _, r⟩ => (hd r = 0 → Zero r) ∧ Sep r

theorem Zero.hd {l : List Nat} (h : Zero l) : hd l = 0 := by cases l with | nil => rfl | cons n t => exact h.1
theorem Zero.tl {l : List Nat} (h : Zero l) : Zero (tl l) := by cases l with | nil => trivial | cons n t => exact h.2
theorem Sep.tl {l : List Nat} (h : Sep l) : Sep (tl l) := by cases l with | nil => trivial | cons n t => exact h.2
theorem Sep.hd {l : List Nat} (h : Sep l) (h0 : hd l = 0) (h1 : H83242.hd (H83242.tl l) = 0) : Zero (H83242.tl l) := by
  cases l with | nil => trivial | cons n t => exact h.1 h0 h1

/-- One rule keeps `Inv`, and does not halt, unless it is a cut in front of an empty run. -/
theorem inv_next (s : RL) (hi : Inv s) (hb : ¬ BadCut s) : ∃ s', next s = some s' ∧ Inv s' := by
  obtain ⟨m, l, r⟩ := s
  cases m with
  | A =>
    obtain ⟨hz, hs⟩ := hi
    simp only [next]
    split
    · exact ⟨_, rfl, hs.tl.tl⟩
    · next h0 h1 =>
      refine ⟨_, rfl, (fun h => by cases h), hs.tl.tl⟩
    · next b h0 h1 =>
      have := (hz h0).tl.hd
      omega
  | C =>
    simp only [next]
    split
    · exact ⟨_, rfl, Sep.tl hi⟩
    · exact ⟨_, rfl, (fun h => by cases h), (fun h => by cases h), Sep.tl hi⟩
    · exact ⟨_, rfl, (fun h => by cases h), hi⟩
  | D =>
    have hs : Sep (tl r) := hi
    simp only [next]
    split
    · exact ⟨_, rfl, hs⟩
    · next a h0 h1 =>
      refine ⟨_, rfl, (fun h => by cases h), ?_, hs⟩
      intro ha h2
      subst ha
      exact Classical.byContradiction fun hn => hb ⟨rfl, h1, h0, h2, hn⟩
    · exact ⟨_, rfl, hs⟩
  | E =>
    have hs : Sep r := hi
    simp only [next]
    split
    · next h => exact ⟨_, rfl, hs.hd h, hs.tl⟩
    · exact ⟨_, rfl, hs.tl⟩

/-- **A halt needs a cut in front of an empty run**, from every state that satisfies `Inv`. -/
theorem halt_needs_cut_from (s₀ : RL) (h₀ : Inv s₀) (h : Halts trans (cfg s₀)) :
    ∃ n s, orbit next s₀ n = some s ∧ BadCut s := by
  obtain ⟨n, hn⟩ := (halts_iff_from s₀).1 h
  apply Classical.byContradiction
  intro hc
  have all : ∀ k, ∃ s, orbit next s₀ k = some s ∧ Inv s := by
    intro k
    induction k with
    | zero => exact ⟨_, rfl, h₀⟩
    | succ k ih =>
      obtain ⟨s, hs, hi⟩ := ih
      obtain ⟨s', h1, h2⟩ := inv_next s hi fun hb => hc ⟨k, s, hs, hb⟩
      exact ⟨s', by simp only [orbit, hs, Option.bind, h1], h2⟩
  obtain ⟨s, hs, -⟩ := all n
  rw [hs] at hn
  cases hn

/-- The same from blank tape, for the four machines with this table: they start in modes A, C, D and E. -/
theorem halt_needs_cut_blank (m : Mode) (h : Halts trans (TM.blankCfg m.st)) :
    ∃ n s, orbit next ⟨m, [], []⟩ n = some s ∧ BadCut s := by
  rw [← cfg_blank] at h
  refine halt_needs_cut_from _ ?_ h
  cases m <;> simp [Inv, Sep, Zero, tl]

theorem halt_needs_cut (h : HaltsFromBlank) : ∃ n s, orbit next ⟨.A, [], []⟩ n = some s ∧ BadCut s :=
  halt_needs_cut_blank .A h

#print axioms halts_iff_runs
#print axioms halt_needs_cut

end H83242
