import ExcursionRaw
import Front

/-!
# Words for the old tape of an excursion

During an overflow excursion the tape right of the counter is a finite word `y` (then blank).  The end moves of
`ExcursionRaw.lean` read a short prefix of `y`: a literal word, a run of `k` converted blocks `Z6 = 010010`, and another
literal word.  This file gives the list versions of those words (`zrun`, `cvw`), a greedy matcher (`mfam`) with its
specification, and the list form of a converted tape (`cvList`).
-/

set_option linter.unusedSimpArgs false

namespace U89727

open TM

/-- `n` copies of the word `w`, as a list. -/
def repw (n : Nat) (w : List Bool) : List Bool := (List.replicate n w).flatten

theorem app_repw (n : Nat) (w : List Bool) (X : Tape) : app (repw n w) X = rep n w X := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repw, List.replicate_succ, List.flatten_cons, ← app_app] at ih ⊢; rw [ih]; rfl

/-- `k` converted blocks `010010`. -/
abbrev zrun (k : Nat) : List Bool := repw k Z6

/-- Count the leading blocks `010010` (greedily). -/
def countZ : List Bool → Nat × List Bool
  | false :: true :: false :: false :: true :: false :: t => ((countZ t).1 + 1, (countZ t).2)
  | t => (0, t)

theorem countZ_spec : ∀ (y : List Bool), y = zrun (countZ y).1 ++ (countZ y).2
  | false :: true :: false :: false :: true :: false :: t => by
    have ih := countZ_spec t
    simp only [countZ, zrun, repw, List.replicate_succ, List.flatten_cons]
    conv => lhs; rw [ih]
    simp [Z6, zrun, repw]
  | [] => rfl
  | [_] => by simp [countZ, repw]
  | [_, _] => by simp [countZ, repw]
  | [_, _, _] => by simp [countZ, repw]
  | [_, _, _, _] => by simp [countZ, repw]
  | [_, _, _, _, _] => by simp [countZ, repw]
  | true :: _ :: _ :: _ :: _ :: _ :: _ => by simp [countZ, repw]
  | false :: false :: _ :: _ :: _ :: _ :: _ => by simp [countZ, repw]
  | false :: true :: true :: _ :: _ :: _ :: _ => by simp [countZ, repw]
  | false :: true :: false :: true :: _ :: _ :: _ => by simp [countZ, repw]
  | false :: true :: false :: false :: false :: _ :: _ => by simp [countZ, repw]
  | false :: true :: false :: false :: true :: true :: _ => by simp [countZ, repw]

theorem prefix_eq {l y : List Bool} (h : l.isPrefixOf y = true) : y = l ++ y.drop l.length := by
  have := (List.isPrefixOf_iff_prefix.mp h)
  obtain ⟨t, rfl⟩ := this
  simp

/-- Match `y = pre ++ zrun k ++ post ++ rest` (k counted greedily). -/
def mfam (pre post y : List Bool) : Option (Nat × List Bool) :=
  if pre.isPrefixOf y then
    if post.isPrefixOf (countZ (y.drop pre.length)).2 then
      some ((countZ (y.drop pre.length)).1, (countZ (y.drop pre.length)).2.drop post.length)
    else none
  else none

theorem mfam_spec {pre post y : List Bool} {k : Nat} {rest : List Bool} (h : mfam pre post y = some (k, rest)) :
    y = pre ++ (zrun k ++ (post ++ rest)) := by
  unfold mfam at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e1 := prefix_eq h1
      have e2 := countZ_spec (y.drop pre.length)
      have e3 := prefix_eq h2
      conv => lhs; rw [e1, e2, e3]
    · simp at h
  · simp at h

/-- Match a literal prefix. -/
def mlit (pre y : List Bool) : Option (List Bool) :=
  if pre.isPrefixOf y then some (y.drop pre.length) else none

theorem mlit_spec {pre y rest : List Bool} (h : mlit pre y = some rest) : y = pre ++ rest := by
  unfold mlit at h
  split at h
  · rename_i h1; simp only [Option.some.injEq] at h; subst h; exact prefix_eq h1
  · simp at h

/-- The converted form of a passing group, as a word. -/
def cvw (g : Grp) : List Bool :=
  if g.2 % 3 = 0 then repw g.1 [false, true] ++ zrun (g.2 / 3)
  else repw g.1 [false, true] ++ [false] ++ zrun (g.2 / 3) ++ [false, true, false]

theorem Cv_eq (g : Grp) (R : Tape) : Cv g R = app (cvw g) R := by
  unfold Cv cvw CvA CvB
  split <;> simp only [← app_app, app_repw] <;> rfl

/-- A converted list of groups (nearest first), as the word that lies right of the head after the carry. -/
def cvList (ts : List Grp) : List Bool := (ts.reverse.map cvw).flatten

theorem CvL_eq (ts : List Grp) (y : List Bool) (X : Tape) : CvL ts (app y X) = app (cvList ts ++ y) X := by
  induction ts generalizing y with
  | nil => rfl
  | cons g ts ih =>
    simp only [CvL, Cv_eq, app_app, ih, cvList, List.reverse_cons, List.map_append, List.flatten_append,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

/-- The normal end `(01)^j`: `some j` if `y` is `j` copies of `01`. -/
def altCount : List Bool → Option Nat
  | [] => some 0
  | false :: true :: t => (altCount t).map (· + 1)
  | _ => none

theorem altCount_spec : ∀ (y : List Bool) (j : Nat), altCount y = some j → y = repw j [false, true]
  | [], j, h => by simp [altCount] at h; subst h; rfl
  | false :: true :: t, j, h => by
    simp only [altCount, Option.map_eq_some_iff] at h
    obtain ⟨j', h1, rfl⟩ := h
    rw [altCount_spec t j' h1]; simp [repw, List.replicate_succ]
  | [false], _, h => by simp [altCount] at h
  | true :: _, _, h => by simp [altCount] at h
  | false :: false :: _, _, h => by simp [altCount] at h

theorem endR_eq (j : Nat) : endR (j + 1) = app (repw j [false, true]) blank := by
  rw [app_repw]; unfold endR; split
  · rename_i h; have : j = 0 := by omega
    subst this; rfl
  · rfl

/-- An end move after a return (state C) that the machine really makes. -/
def SoundC (f : List Grp → List Bool → Option (List Grp × List Bool)) : Prop :=
  ∀ out y gs' y', f out y = some (gs', y') →
    ∃ n, steps n ⟨app U0 (GL out blank), app y blank, .C⟩ = some ⟨GL gs' blank, app U1 (app y' blank), .B⟩

/-- An end move after an E-turn at the groups' end. -/
def SoundE (f : Nat → List Grp → List Bool → Option (List Grp × List Bool)) : Prop :=
  ∀ P r y gs' y', f P r y = some (gs', y') →
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] (GL r blank)), app y blank, .E⟩ =
      some ⟨GL gs' blank, app U1 (app y' blank), .B⟩

end U89727
