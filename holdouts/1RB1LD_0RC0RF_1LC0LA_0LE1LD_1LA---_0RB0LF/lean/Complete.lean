import EventMap

/-!
# The complete rule list of 1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF

Written by hand.  `EventMap.lean` describes one visit of the left end, but only while no block met on the way is too
small.  Here the tape is followed in smaller pieces that cover every case.  Left of the head stands a list of finished
blocks with any gaps between them, right of it a list of blocks with single 0s between them, and the head is in one
of three phases:

* `D g l m r`: state D on a 0, the block of m + 1 ones and the blocks `r` to its right, g zeros to its left and
  then the finished blocks `l`;
* `F g t m r`, `C g t m r`: state F or C on the first cell of m ones, g + 1 zeros to its left, then the finished
  blocks `t` (at least one).

`next` is the rule list.  It stops in exactly one case, `D 0 l m r` with `l` not empty: state D stands on the 0 between
two blocks with nothing but that 0 between them.  `halts_iff` says that the machine halts from blank tape exactly when
the orbit of `next` from `D 0 [] 6 [1]` (the blocks 7 and 2) stops. -/

namespace H68273

open TM

/-- n ones, n zeros. -/
abbrev on (n : Nat) (T : Tape) : Tape := rep n [true] T
abbrev ze (n : Nat) (T : Tape) : Tape := rep n [false] T

/-- The finished blocks, nearest first: `(a, h)` is a block of a + 1 ones with h + 1 zeros beyond it. -/
def LT : List (Nat × Nat) → Tape
  | [] => blank
  | (a, h) :: l => on (a + 1) (ze (h + 1) (LT l))

/-- The blocks to the right: `c` is a 0 and then c + 1 ones. -/
def RT : List Nat → Tape
  | [] => blank
  | c :: r => cons false (on (c + 1) (RT r))

/-- At least one finished block. -/
structure Top where
  a : Nat
  h : Nat
  l : List (Nat × Nat)

def Top.tape (t : Top) : Tape := LT ((t.a, t.h) :: t.l)

/-- One more 1 at distance g from the finished blocks. -/
def push : Nat → List (Nat × Nat) → Top
  | _, [] => ⟨0, 0, []⟩
  | 0, (a, h) :: l => ⟨a + 1, h, l⟩
  | g + 1, p :: l => ⟨0, g, p :: l⟩

inductive TS where
  | D (g : Nat) (l : List (Nat × Nat)) (m : Nat) (r : List Nat)
  | F (g : Nat) (t : Top) (m : Nat) (r : List Nat)
  | C (g : Nat) (t : Top) (m : Nat) (r : List Nat)

def cfg : TS → Config
  | .D g l m r => ⟨ze g (LT l), cons false (on (m + 1) (RT r)), .D⟩
  | .F g t m r => ⟨ze (g + 1) t.tape, on m (RT r), .F⟩
  | .C g t m r => ⟨ze (g + 1) t.tape, on m (RT r), .C⟩

/-- The next block, joined with n ones and the 0 in front of it that has become a 1: its size less one. -/
def join (n : Nat) : List Nat → Nat
  | [] => n
  | c :: _ => n + c + 1

/-- The complete rule list; `none` is the halt. -/
def next : TS → Option TS
  | .D _ [] m r => some (.F 2 (push 0 []) m r)
  | .D 0 (_ :: _) _ _ => none
  | .D 1 ((a, h) :: l) m r => some (.D h l (a + 1) (m :: r))
  | .D (g + 2) (p :: l) m r => some (.F 2 (push g (p :: l)) m r)
  | .F g t (m + 1) r => some (.C (g + 1) t m r)
  | .F g t 0 [] => some (.C (g + 2) t 0 [])
  | .F g t 0 (c :: r) => some (.F (g + 2) t c r)
  | .C g ⟨a + 1, h, l⟩ 0 r => some (.D h l a (join (g + 1) r :: r.tail))
  | .C g ⟨0, h, l⟩ 0 r => some (.C 0 (push h l) (join (g + 1) r + 1) r.tail)
  | .C 0 ⟨a, h, l⟩ (m + 1) r => some (.D h l (a + m) (join 1 r :: r.tail))
  | .C (g + 1) t 1 r => some (.C 0 (push g ((t.a, t.h) :: t.l)) (join 1 r + 1) r.tail)
  | .C (g + 1) t (m + 2) r => some (.D g ((t.a, t.h) :: t.l) m (join 1 r :: r.tail))

/-! ## Tapes -/

theorem ze_blank : ∀ n, ze n blank = blank
  | 0 => rfl
  | n + 1 => by rw [ze, rep_succ, app_cons, app_nil]; rw [show rep n [false] blank = blank from ze_blank n]; exact cons_false_blank

theorem on_cons (n : Nat) (T : Tape) : on n (cons true T) = on (n + 1) T := rep_app_comm n [true] T

theorem push_tape : ∀ (g : Nat) (l : List (Nat × Nat)), (push g l).tape = cons true (ze g (LT l))
  | g, [] => by
    show cons true (cons false blank) = cons true (ze g blank)
    rw [ze_blank, cons_false_blank]
  | 0, (_, _) :: _ => rfl
  | _ + 1, _ :: _ => rfl

/-- The cells right of the head after the separator 0: n ones written there join the next block. -/
theorem join_tape (n : Nat) (r : List Nat) : ∃ R, RT r = cons false R ∧ on (n + 1) R = on (join n r + 1) (RT r.tail) := by
  cases r with
  | nil => exact ⟨blank, cons_false_blank.symm, rfl⟩
  | cons c r =>
    refine ⟨on (c + 1) (RT r), rfl, ?_⟩
    show rep (n + 1) [true] (rep (c + 1) [true] (RT r)) = rep (n + c + 1 + 1) [true] (RT r)
    rw [← rep_add]; congr 1; omega

/-! ## The moves -/

/-- State D runs left over a block. -/
theorem dsweep : ∀ (n : Nat) (X R : Tape),
    steps (n + 1) ⟨on n (cons false X), cons true R, .D⟩ = some ⟨X, cons false (on (n + 1) R), .D⟩
  | 0, _, _ => rfl
  | n + 1, X, R => by
    have h := dsweep n X (cons true R)
    rw [on_cons] at h
    exact steps_seq trans (a := 1) (b := n + 1) (c' := ⟨on n (cons false X), cons true (cons true R), .D⟩) rfl h |>
      steps_congr trans (by omega)

/-- State A on a 1 does what D does. -/
theorem asweep (n : Nat) (X R : Tape) :
    steps (n + 1) ⟨on n (cons false X), cons true R, .A⟩ = some ⟨X, cons false (on (n + 1) R), .D⟩ := by
  have h := dsweep n X R
  rw [show n + 1 = 1 + n from by omega] at h ⊢
  cases n with
  | zero => rfl
  | succ n => exact h

/-- State C fills zeros with ones, up to the next block on the left. -/
theorem cfill : ∀ (g : Nat) (L R : Tape),
    steps (g + 1) ⟨ze g (cons true L), cons false R, .C⟩ = some ⟨L, cons true (on (g + 1) R), .C⟩
  | 0, _, _ => rfl
  | g + 1, L, R => by
    have h := cfill g L (cons true R)
    rw [on_cons] at h
    exact steps_seq trans (a := 1) (b := g + 1) (c' := ⟨ze g (cons true L), cons false (cons true R), .C⟩) rfl h |>
      steps_congr trans (by omega)

/-- One or more machine steps. -/
def Go (c c' : Config) : Prop := ∃ k, steps (k + 1) c = some c'

theorem Go.of {n : Nat} {c c' : Config} (h : steps (n + 1) c = some c') : Go c c' := ⟨n, h⟩

theorem Go.after {n : Nat} {c c' c'' : Config} (h : steps n c = some c') (h' : Go c' c'') : Go c c'' := by
  obtain ⟨k, hk⟩ := h'
  exact ⟨n + k, steps_congr trans (by omega) (steps_seq trans h hk)⟩

/-- C on the separator after m + 1 ones: two zeros become ones, the last of the m + 1 ones becomes a 0. -/
theorem cturn (m : Nat) (Z R : Tape) :
    steps (3 * (m + 1) + 3) ⟨cons false (on 0 Z), on (m + 1) (cons false R), .C⟩ =
      steps 1 ⟨on m Z, cons true (on 2 R), .C⟩ := by
  have h := steps_seq trans (c_shift (m + 1) Z (cons false R))
    (show steps 2 ⟨cons false (on (m + 1) Z), cons false R, .C⟩ = some ⟨on m Z, cons true (on 2 R), .C⟩ from rfl)
  rw [show 3 * (m + 1) + 3 = (3 * (m + 1) + 2) + 1 from rfl]
  cases h1 : steps 1 (⟨on m Z, cons true (on 2 R), .C⟩ : Config) with
  | some c => exact steps_seq trans h h1
  | none => simp [steps, TM.steps, TM.step, trans] at h1

/-! ## Every rule is a run of the machine -/

theorem next_sound {s s' : TS} (h : next s = some s') : Go (cfg s) (cfg s') := by
  unfold next at h
  split at h <;> first | cases h | skip
  · -- D, no finished block
    rename_i g m r
    refine .of (n := 5) ?_
    show steps 6 ⟨ze g blank, cons false (cons true (on m (RT r))), .D⟩ = some ⟨ze 3 (push 0 []).tape, _, _⟩
    rw [ze_blank, push_tape]
    conv => lhs; rw [← cons_false_blank, ← cons_false_blank]
    rfl
  · -- D, one 0 behind
    rename_i a h l m r
    exact .after (n := 2) (c' := ⟨on a (ze (h + 1) (LT l)), cons true (cons true (cons false (on (m + 1) (RT r)))), .A⟩)
      rfl (by
        have := asweep a (ze h (LT l)) (cons true (cons false (on (m + 1) (RT r))))
        rw [on_cons] at this
        exact .of this)
  · -- D, two or more
    rename_i g p l m r
    refine .of (n := 5) ?_
    show _ = some (⟨ze 3 (push g (p :: l)).tape, _, _⟩ : Config)
    rw [push_tape]
    rfl
  · exact .of (n := 2) rfl
  · -- F at the right end
    rename_i g t
    refine .of (n := 1) ?_
    show steps 2 ⟨_, blank, _⟩ = some ⟨_, blank, _⟩
    conv => lhs; rw [← cons_false_blank, ← cons_false_blank]
    rfl
  · exact .of (n := 1) rfl
  · -- C fills up to a block of two or more
    rename_i g a h l r
    obtain ⟨R, e, j⟩ := join_tape (g + 1) r
    refine .after (n := g + 2) (c' := ⟨on (a + 1) (ze (h + 1) (LT l)), cons true (on (g + 2) R), .C⟩) ?_ ?_
    · show steps _ ⟨_, RT r, _⟩ = _
      rw [e]; exact cfill (g + 1) _ R
    · rw [j]
      exact .after (n := 1) rfl (.of (asweep a (ze h (LT l)) _))
  · -- C fills up to a block of one
    rename_i g h l r
    obtain ⟨R, e, j⟩ := join_tape (g + 1) r
    refine .after (n := g + 2) (c' := ⟨ze (h + 1) (LT l), cons true (on (g + 2) R), .C⟩) ?_ ?_
    · show steps _ ⟨_, RT r, _⟩ = _
      rw [e]; exact cfill (g + 1) _ R
    · rw [j]
      refine .of (n := 2) ?_
      show _ = some (⟨cons false (push h l).tape, _, _⟩ : Config)
      rw [push_tape]; rfl
  · -- C, a single 0 behind
    rename_i a h l m r
    obtain ⟨R, e, j⟩ := join_tape 1 r
    refine .after (n := 3 * (m + 1) + 3)
      (c' := ⟨on (a + m) (ze (h + 1) (LT l)), cons true (cons false (on 2 R)), .A⟩) ?_ ?_
    · show steps _ ⟨_, on (m + 1) (RT r), _⟩ = _
      rw [e]; refine (cturn m _ R).trans ?_
      show steps 1 ⟨rep m [true] (rep (a + 1) [true] _), _, _⟩ = _
      rw [← rep_add, show m + (a + 1) = (a + m) + 1 from by omega]
      rfl
    · rw [j]; exact .of (asweep (a + m) (ze h (LT l)) _)
  · -- C over a single 1
    rename_i g t r
    obtain ⟨R, e, j⟩ := join_tape 1 r
    refine .after (n := 6) (c' := ⟨ze g t.tape, cons false (cons false (on 2 R)), .A⟩) ?_ ?_
    · show steps _ ⟨_, on 1 (RT r), _⟩ = _
      rw [e]; exact (cturn 0 _ R).trans rfl
    · rw [j]
      refine .of (n := 1) ?_
      show _ = some (⟨cons false (push g _).tape, _, _⟩ : Config)
      rw [push_tape]; rfl
  · -- C over two or more ones
    rename_i g t m r
    obtain ⟨R, e, j⟩ := join_tape 1 r
    refine .after (n := 3 * (m + 2) + 3) (c' := ⟨on m (ze (g + 1) t.tape), cons true (cons false (on 2 R)), .A⟩) ?_ ?_
    · show steps _ ⟨_, on (m + 2) (RT r), _⟩ = _
      rw [e]; exact (cturn (m + 1) _ R).trans rfl
    · rw [j]; exact .of (asweep m (ze g t.tape) _)

/-- Where the rule list stops, the machine halts one step later. -/
theorem next_none {s : TS} (h : next s = none) : Halts trans (cfg s) := by
  unfold next at h
  split at h <;> first | cases h | skip
  exact ⟨1, _, rfl, rfl⟩

/-- The stop: a 0 with a block directly on each side. -/
theorem next_none_iff (s : TS) : next s = none ↔ ∃ a h l m r, s = .D 0 ((a, h) :: l) m r := by
  constructor
  · intro h
    unfold next at h
    split at h <;> first | cases h | skip
    rename_i p l m r
    exact ⟨p.1, p.2, l, m, r, rfl⟩
  · rintro ⟨a, h, l, m, r, rfl⟩; rfl

/-! ## From blank tape -/

/-- The n-th state of the rule list from the blocks 7 and 2; `none` once it has stopped. -/
def orbit : Nat → Option TS
  | 0 => some (.D 0 [] 6 [1])
  | n + 1 => (orbit n).bind next

theorem orbit_reach : ∀ (n : Nat) (s : TS), orbit n = some s → ∃ t, n ≤ t ∧ steps t init = some (cfg s)
  | 0, s, h => by
    cases h
    refine ⟨66, by omega, start.trans (congrArg some ?_)⟩
    simp only [Lcfg, blk, cfg, RT, LT, ze, on, rep_zero, cons_false_blank]
  | n + 1, s, h => by
    cases h0 : orbit n with
    | none => rw [orbit, h0] at h; cases h
    | some s0 =>
      rw [orbit, h0] at h
      obtain ⟨t, ht, hs⟩ := orbit_reach n s0 h0
      obtain ⟨k, hk⟩ := next_sound h
      exact ⟨t + (k + 1), by omega, steps_seq trans hs hk⟩

/-- **The machine halts from blank tape exactly when the rule list, started from the blocks 7 and 2, stops.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit n = none := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hn => ?_
    refine not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ c, steps m init = some c) (fun n => ?_)
      (fun _ hm => hm)) hh
    cases h : orbit n with
    | none => exact absurd ⟨n, h⟩ hn
    | some s => obtain ⟨t, ht, hs⟩ := orbit_reach n s h; exact ⟨t, ht, _, hs⟩
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      cases h : orbit n with
      | none => exact ih h
      | some s =>
        rw [orbit, h] at hn
        obtain ⟨t, _, hs⟩ := orbit_reach n s h
        exact Halts.pre ⟨t, hs⟩ (next_none hn)

end H68273

