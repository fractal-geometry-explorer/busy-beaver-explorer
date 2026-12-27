import Machine
import TM.MapOrbit

/-!
# The map on block lengths, and when the machine halts

A tape half is a list of numbers, nearest block first: `a` stands for the block `1^(a+1)` followed by one 0 (`enc`), so the
digit 2 of the README (`110`) is the number 1.  A state is a mode and two such lists: first the side where a halt can come
from (right of the head), then the side where the tape grows (left of it).  In modes A, B, C and E the head stands on a 0
between the halves; in mode R it stands on the first cell of the growing side.

The map `next` is the one of 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA (there in the mirror, first proved by DeepMind,
google-deepmind/cryptids, `StackReduction`).  The two tables are not the same, but only the number of steps of five rules
differs, and the run starts elsewhere: in `(E, [], [0])` after one step.

`halts_iff_map` : the machine halts from blank tape iff the orbit of `next` from `(E, [], [0])` stops.
`halts_iff_end` : it halts iff the orbit reaches mode R with the single number 0 on the growing side.
-/

set_option autoImplicit false

namespace H25899

open TM

/-- A tape half: the block `1^(a+1) 0` for each number `a`. -/
def enc : List Nat → Tape
  | [] => blank
  | a :: s => rep (a + 1) [true] (cons false (enc s))

/-- One more 1 in front of a tape half. -/
def bump : List Nat → List Nat
  | [] => [0]
  | a :: s => (a + 1) :: s

inductive Mode where
  | A | B | R | C | E
  deriving DecidableEq, Repr

abbrev S := Mode × List Nat × List Nat

def next : S → Option S
  | (.A, L, R) => some (.R, bump L, R)
  | (.B, L, []) => some (.C, bump L, [])
  | (.B, L, 0 :: R) => some (.R, 0 :: bump L, R)
  | (.B, L, 1 :: R) => some (.B, 0 :: bump L, R)
  | (.B, L, (d + 2) :: R) => some (.R, 0 :: bump L, d :: R)
  | (.R, L, []) => some (.C, bump L, [])
  | (.R, L, 0 :: R) => some (.E, bump L, R)
  | (.R, L, 1 :: R) => some (.C, bump (bump L), R)
  | (.R, L, 2 :: R) => some (.R, 0 :: bump (bump L), R)
  | (.R, L, 3 :: R) => some (.B, 0 :: bump (bump L), R)
  | (.R, L, (d + 4) :: R) => some (.R, 0 :: bump (bump L), d :: R)
  | (.C, [], R) => some (.A, [], bump R)
  | (.C, [0], R) => some (.R, [2], bump R)
  | (.C, 0 :: c :: L, R) => some (.R, 0 :: c :: L, bump R)
  | (.C, 1 :: L, R) => some (.C, L, 0 :: bump R)
  | (.C, 2 :: L, R) => some (.B, bump (bump (bump L)), bump R)
  | (.C, (a + 3) :: L, R) => some (.B, 0 :: a :: L, bump R)
  | (.E, _, []) => none
  | (.E, L, 0 :: R) => some (.A, bump (bump L), R)
  | (.E, [], 1 :: R) => some (.C, [3], R)
  | (.E, a :: L, 1 :: R) => some (.C, 1 :: a :: L, R)
  | (.E, [], (d + 2) :: R) => some (.B, [2], d :: R)
  | (.E, a :: L, (d + 2) :: R) => some (.B, 0 :: a :: L, d :: R)

/-- The configuration of a state. -/
def conf : S → Config
  | (.A, L, R) => ⟨enc R, cons false (enc L), .D⟩
  | (.B, L, R) => ⟨enc R, cons false (enc L), .E⟩
  | (.R, L, R) => ⟨tail (enc R), cons (enc R 0) (enc L), .E⟩
  | (.C, L, R) => ⟨enc R, cons false (enc L), .F⟩
  | (.E, L, R) => ⟨enc R, cons false (enc L), .B⟩

/-- In modes B and R the first list is not empty. -/
def Full : S → Prop
  | (.B, L, _) => L ≠ []
  | (.R, L, _) => L ≠ []
  | _ => True

theorem enc_bump (L : List Nat) : enc (bump L) = cons true (enc L) := by
  cases L with
  | nil => simp [bump, enc, cons_false_blank]
  | cons a s => rfl

theorem bump_ne (L : List Nat) : bump L ≠ [] := by cases L <;> simp [bump]

abbrev Rel (s : S) (c : Config) : Prop := c = conf s ∧ Full s
abbrev Lands := TM.Lands trans Rel

theorem lands {s s' : S} (n : Nat) {d : Config} (h : steps n (conf s) = some d) (e : d = conf s')
    (hf : Full s') (hn : 0 < n := by omega) : Lands (conf s) (some s') :=
  ⟨_, plus_of h rfl e hn, rfl, hf⟩

macro "tape" : tactic => `(tactic| (simp only [conf, enc, enc_bump, tail_blank, cons_false_blank]; try rfl))
macro "full" : tactic => `(tactic| (simp [Full, bump_ne]))

theorem step_rel : ∀ s c, Rel s c → Lands c (next s) := by
  rintro s c ⟨rfl, hs⟩
  unfold next
  split
  · exact lands 1 rfl (by tape) (by full)
  · rename_i L
    obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hs
    exact lands 3 rfl (by tape) (by full)
  · rename_i L R
    obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hs
    exact lands 5 rfl (by tape) (by full)
  · rename_i L R
    obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hs
    exact lands 9 rfl (by tape) (by full)
  · rename_i L d R
    obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hs
    exact lands 9 rfl (by tape) (by full)
  · rename_i L
    obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hs
    exact lands 3 rfl (by tape) (by full)
  · exact lands 1 rfl (by tape) (by full)
  · exact lands 2 rfl (by tape) (by full)
  · exact lands 4 rfl (by tape) (by full)
  · exact lands 8 rfl (by tape) (by full)
  · exact lands 8 rfl (by tape) (by full)
  · exact lands 1 rfl (by tape) (by full)
  · exact lands 6 rfl (by tape) (by full)
  · exact lands 6 rfl (by tape) (by full)
  · exact lands 3 rfl (by tape) (by full)
  · exact lands 9 rfl (by tape) (by full)
  · exact lands 9 rfl (by tape) (by full)
  · exact halts_at (n := 1) rfl rfl rfl
  · exact lands 2 rfl (by tape) (by full)
  · exact lands 13 rfl (by tape) (by full)
  · exact lands 13 rfl (by tape) (by full)
  · exact lands 10 rfl (by tape) (by full)
  · exact lands 10 rfl (by tape) (by full)

theorem start_run : ∃ t c, steps t init = some c ∧ Rel (.E, [], [0]) c :=
  ⟨1, _, rfl, by tape, trivial⟩

/-- **The machine halts from blank tape iff the orbit of the map stops.** -/
theorem halts_iff_map : HaltsFromBlank ↔ ∃ n, orbit next (.E, [], [0]) n = none :=
  halts_iff_orbit start_run step_rel

theorem stop_form {s : S} (h : next s = none) : ∃ L, s = (.E, L, []) := by
  unfold next at h
  split at h <;> first | exact ⟨_, rfl⟩ | cases h

theorem before {s : S} {L : List Nat} (h : next s = some (.E, L, [])) : ∃ L', s = (.R, L', [0]) := by
  unfold next at h
  split at h <;> simp at h
  exact ⟨_, by rw [h.2]⟩

/-- **When the machine halts.**  Exactly when the head, moving in mode R, meets a lone 1 with nothing after it. -/
theorem halts_iff_end : HaltsFromBlank ↔ ∃ n L, orbit next (.E, [], [0]) n = some (.R, L, [0]) := by
  rw [halts_iff_map]
  constructor
  · rintro ⟨n, h⟩
    induction n with
    | zero => cases h
    | succ n ih =>
      cases e : orbit next (.E, [], [0]) n with
      | none => exact ih e
      | some s =>
        simp only [orbit, e, Option.bind] at h
        obtain ⟨L, rfl⟩ := stop_form h
        cases n with
        | zero => simp [orbit] at e
        | succ n =>
          simp only [orbit] at e
          cases e' : orbit next (.E, [], [0]) n with
          | none => rw [e'] at e; cases e
          | some s' =>
            rw [e'] at e
            obtain ⟨L', rfl⟩ := before e
            exact ⟨n, L', e'⟩
  · rintro ⟨n, L, h⟩
    exact ⟨n + 2, by simp [orbit, h, next]⟩

end H25899

#print axioms H25899.halts_iff_map
#print axioms H25899.halts_iff_end
