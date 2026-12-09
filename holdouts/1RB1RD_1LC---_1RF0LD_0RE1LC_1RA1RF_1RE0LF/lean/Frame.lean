import Macro
import TM.MapOrbit

/-!
# 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF: the token map and `halts_iff`

A macro state `MS` is a phase and two lists of numbers:

* `L` : the closed blocks of 1s left of the active block, nearest first, each followed (on its left) by one 0; then blank.
  `blkL [a, b, ...]` is the tape `... 0 1^b 0 1^a` read leftwards.
* `R` : the zero runs right of the head, nearest first, each followed by one 1; the empty list is blank tape
  (an infinite run).  `runR [z, z', ...]` is `0^z 1 0^z' 1 ...`.

and the phase (the head's state and where it stands):

* `LS m`  C on the last of `m+1` ones, a 1 to its right: `0 1^m C>1 1 runR R` (a left sweep starts);
* `Fs cb` F at the start of the run `R.head`, `cb` ones behind it: `0 1^cb F>runR R`; `Ds cb`, `Es cb` the same in D, E.

`next` is the token map (one rule of `Macro.lean` per case; it is the map that `py/macro.py` and `c/macro.c` iterate).
`next_sound` : every value of `next` is a run of at least one machine step, and `next s = none` only where the
machine halts.  `halts_iff` : the machine halts from blank tape iff the orbit of `start` under `next` stops, and
`next_none_iff` : it stops exactly at `Fs _ (3 :: _)` (F at a run of exactly three 0s) or `Es _ (2 :: _)` (E at a run of
exactly two 0s).  Kernel-checked, no `native_decide`.
-/

namespace H139327

open TM

local notation "t" => true
local notation "f" => false

def blkL : List Nat → Tape
  | [] => blank
  | a :: L => rep a [t] (cons f (blkL L))

def runR : List Nat → Tape
  | [] => blank
  | z :: R => rep z [f] (cons t (runR R))

def hd : List Nat → Nat
  | [] => 0
  | a :: _ => a

def tl : List Nat → List Nat
  | [] => []
  | _ :: L => L

theorem blkL_ht : ∀ L : List Nat, blkL L = rep (hd L) [t] (cons f (blkL (tl L)))
  | [] => cons_false_blank.symm
  | _ :: _ => rfl

/-- A zero run `0^c` in front of `runR R` joins its first run. -/
def addHd (c : Nat) : List Nat → List Nat
  | [] => []
  | z :: R => (c + z) :: R

theorem runR_addHd (c : Nat) : ∀ R : List Nat, rep c [f] (runR R) = runR (addHd c R)
  | [] => rep_zeros1 c
  | z :: R => by simp only [runR, addHd]; rw [rep_rep]

theorem runR_ones (k : Nat) (R : List Nat) : runR (List.replicate k 1 ++ R) = rep k [f, t] (runR R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show rep 1 [f] (cons t (runR (List.replicate k 1 ++ R))) = app [f, t] (rep k [f, t] (runR R))
    rw [ih]; rfl

inductive Ph where
  | LS (m : Nat)
  | Fs (cb : Nat)
  | Ds (cb : Nat)
  | Es (cb : Nat)
  deriving DecidableEq, Repr

structure MS where
  ph : Ph
  L : List Nat
  R : List Nat
  deriving DecidableEq, Repr

def MS.cfg : MS → Config
  | ⟨.LS m, L, R⟩ => ⟨rep m [t] (cons f (blkL L)), cons t (cons t (runR R)), .C⟩
  | ⟨.Fs cb, L, R⟩ => ⟨rep cb [t] (cons f (blkL L)), runR R, .F⟩
  | ⟨.Ds cb, L, R⟩ => ⟨rep cb [t] (cons f (blkL L)), runR R, .D⟩
  | ⟨.Es cb, L, R⟩ => ⟨rep cb [t] (cons f (blkL L)), runR R, .E⟩

/-- The token map. -/
def next : MS → Option MS
  | ⟨.LS 0, L, R⟩ => some ⟨.Ds 2, L, R⟩
  | ⟨.LS (m + 1), L, R⟩ =>
    if m % 2 = 1 then some ⟨.Fs (2 * (m / 2) + 1), 2 :: L, R⟩
    else some ⟨.LS (hd (tl L) + 2), tl (tl L), hd L :: (List.replicate (m / 2) 1 ++ R)⟩
  | ⟨.Fs cb, L, []⟩ => some ⟨.LS (cb + 2), L, []⟩
  | ⟨.Fs cb, L, 0 :: R⟩ => some ⟨.Es (hd L + 1), tl L, addHd (cb + 1) R⟩
  | ⟨.Fs cb, L, 1 :: R⟩ => some ⟨.Fs (cb + 2), L, R⟩
  | ⟨.Fs cb, L, 2 :: R⟩ => some ⟨.Ds (cb + 3), L, R⟩
  | ⟨.Fs _, _, 3 :: _⟩ => none
  | ⟨.Fs cb, L, (z + 4) :: R⟩ => some ⟨.LS (cb + 2), L, z :: R⟩
  | ⟨.Ds cb, L, []⟩ => some ⟨.Es 0, cb :: L, []⟩
  | ⟨.Ds 0, L, 0 :: R⟩ => some ⟨.Fs (hd L + 1), tl L, 0 :: R⟩
  | ⟨.Ds (c + 1), L, 0 :: R⟩ => some ⟨.LS c, L, R⟩
  | ⟨.Ds cb, L, (z + 1) :: R⟩ => some ⟨.Es 0, cb :: L, z :: R⟩
  | ⟨.Es cb, L, []⟩ => some ⟨.LS (cb + 1), L, []⟩
  | ⟨.Es cb, L, 0 :: R⟩ => some ⟨.Fs (cb + 1), L, R⟩
  | ⟨.Es cb, L, 1 :: R⟩ => some ⟨.Ds (cb + 2), L, R⟩
  | ⟨.Es _, _, 2 :: _⟩ => none
  | ⟨.Es cb, L, (z + 3) :: R⟩ => some ⟨.LS (cb + 1), L, z :: R⟩

/-- The run from blank tape reaches `LS 0 [] []` after two steps (A0, B0). -/
def start : MS := ⟨.LS 0, [], []⟩

theorem init_start : steps 2 init = some start.cfg := by
  show steps 2 ⟨blank, blank, .A⟩ = some ⟨rep 0 [t] (cons f blank), cons t (cons t blank), .C⟩
  rw [rep_zero, cons_false_blank]
  have h : steps 2 ⟨blank, blank, .A⟩ = some ⟨tail (cons t blank), cons (cons t blank 0) (cons t (tail (tail blank))), .C⟩ := rfl
  rw [h]; rfl

theorem plus_of_steps {n : Nat} {c d d' : Config} (h : steps (n + 1) c = some d) (e : d = d') :
    Plus trans c d' := ⟨n, e ▸ h⟩

/-- Every value of `next` is a run of at least one step; `none` only at a halt. -/
theorem next_sound (s : MS) : Lands trans (fun s c => c = s.cfg) s.cfg (next s) := by
  obtain ⟨ph, L, R⟩ := s
  cases ph with
  | LS m =>
    cases m with
    | zero =>
      exact ⟨_, plus_of_steps (n := 3) (ls_one (blkL L) (runR R)) rfl, rfl⟩
    | succ m =>
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · -- m + 1 = 2k + 1 : the even case of the sweep (n = m + 2 ones)
        have hk : m = 2 * (m / 2) := by omega
        simp only [next, hm]
        generalize m / 2 = k at hk ⊢
        subst hk
        have h := ls_even k (hd L) (hd (tl L)) (blkL (tl (tl L))) (runR R)
        have eL : rep (2 * k + 1) [t] (cons f (blkL L)) =
            rep k [t, t] (cons t (cons f (rep (hd L) [t] (cons f (rep (hd (tl L)) [t] (cons f (blkL (tl (tl L))))))))) := by
          rw [ones_two, ← ones_snoc, ← blkL_ht, ← blkL_ht]
        have eR : rep (hd L) [f] (rep k [t, f] (cons t (runR R))) = runR (hd L :: (List.replicate k 1 ++ R)) := by
          simp only [runR]; rw [runR_ones]
          exact congrArg (rep (hd L) [f]) (rep_rotate k [t] [f, t] [t, f] rfl (runR R)).symm
        refine ⟨_, plus_of_steps (n := 2 * k + hd L + 8) ?_ rfl, rfl⟩
        show steps (2 * k + hd L + 8 + 1) ⟨rep (2 * k + 1) [t] (cons f (blkL L)), cons t (cons t (runR R)), .C⟩ =
          some ⟨rep (hd (tl L) + 2) [t] (cons f (blkL (tl (tl L)))), cons t (cons t (runR (hd L :: (List.replicate k 1 ++ R)))), .C⟩
        rw [eL, ← eR]
        exact steps_congr trans (by omega) h
      · -- m + 1 = 2k + 2 : the odd case (n = 2k + 3 ones)
        have hk : m = 2 * (m / 2) + 1 := by omega
        simp only [next, hm]
        generalize m / 2 = k at hk ⊢
        subst hk
        have h := ls_odd k (blkL L) (runR R)
        refine ⟨_, plus_of_steps (n := 4 * k + 7) ?_ rfl, rfl⟩
        show steps (4 * k + 7 + 1) ⟨rep (2 * k + 1 + 1) [t] (cons f (blkL L)), cons t (cons t (runR R)), .C⟩ =
          some ⟨rep (2 * k + 1) [t] (cons f (rep 2 [t] (cons f (blkL L)))), runR R, .F⟩
        have e1 : rep (2 * k + 1 + 1) [t] (cons f (blkL L)) = rep (k + 1) [t, t] (cons f (blkL L)) := by
          rw [ones_two, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
        have e2 : rep (2 * k + 1) [t] (cons f (rep 2 [t] (cons f (blkL L)))) =
            cons t (rep k [t, t] (cons f (cons t (cons t (cons f (blkL L)))))) := by
          rw [ones_two]; rfl
        rw [e1, e2]; exact h
  | Fs cb =>
    match R with
    | [] =>
      refine ⟨_, plus_of_steps (n := 3) ?_ rfl, rfl⟩
      have h := fs_four (rep cb [t] (cons f (blkL L))) blank
      simp only [app_cons, app_nil, cons_false_blank] at h
      exact h
    | 0 :: R =>
      refine ⟨_, plus_of_steps (n := cb + 1) ?_ rfl, rfl⟩
      have h := fs_zero cb (blkL L) (runR R)
      show steps (cb + 2) ⟨rep cb [t] (cons f (blkL L)), cons t (runR R), .F⟩ =
        some ⟨rep (hd L + 1) [t] (cons f (blkL (tl L))), runR (addHd (cb + 1) R), .E⟩
      rw [← runR_addHd, show rep (hd L + 1) [t] (cons f (blkL (tl L))) = cons t (blkL L) by rw [blkL_ht L]; rfl]
      exact h
    | 1 :: R => exact ⟨_, plus_of_steps (n := 1) rfl rfl, rfl⟩
    | 2 :: R => exact ⟨_, plus_of_steps (n := 2) rfl rfl, rfl⟩
    | 3 :: R => exact ⟨3, _, rfl, rfl⟩
    | (z + 4) :: R => exact ⟨_, plus_of_steps (n := 3) rfl rfl, rfl⟩
  | Ds cb =>
    match cb, R with
    | cb, [] =>
      refine ⟨_, plus_of_steps (n := 0) ?_ rfl, rfl⟩
      show steps 1 ⟨rep cb [t] (cons f (blkL L)), blank, .D⟩ = some ⟨cons f (rep cb [t] (cons f (blkL L))), blank, .E⟩
      have h : steps 1 ⟨rep cb [t] (cons f (blkL L)), cons f blank, .D⟩ =
          some ⟨cons f (rep cb [t] (cons f (blkL L))), blank, .E⟩ := rfl
      rw [cons_false_blank] at h; exact h
    | 0, 0 :: R =>
      refine ⟨_, plus_of_steps (n := 1) ?_ rfl, rfl⟩
      show steps 2 ⟨cons f (blkL L), cons t (runR R), .D⟩ =
        some ⟨rep (hd L + 1) [t] (cons f (blkL (tl L))), cons t (runR R), .F⟩
      rw [show rep (hd L + 1) [t] (cons f (blkL (tl L))) = cons t (blkL L) by rw [blkL_ht L]; rfl]
      rfl
    | _ + 1, 0 :: R => exact ⟨_, plus_of_steps (n := 0) rfl rfl, rfl⟩
    | cb, (z + 1) :: R => exact ⟨_, plus_of_steps (n := 0) rfl rfl, rfl⟩
  | Es cb =>
    match R with
    | [] =>
      refine ⟨_, plus_of_steps (n := 2) ?_ rfl, rfl⟩
      have h := es_three (rep cb [t] (cons f (blkL L))) blank
      simp only [app_cons, app_nil, cons_false_blank] at h
      exact h
    | 0 :: R => exact ⟨_, plus_of_steps (n := 0) rfl rfl, rfl⟩
    | 1 :: R => exact ⟨_, plus_of_steps (n := 1) rfl rfl, rfl⟩
    | 2 :: R => exact ⟨2, _, rfl, rfl⟩
    | (z + 3) :: R => exact ⟨_, plus_of_steps (n := 2) rfl rfl, rfl⟩

/-- **The machine halts from blank tape iff the token map's orbit from `start` stops.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit next start n = none :=
  halts_iff_orbit (Rel := fun s c => c = s.cfg) ⟨2, _, init_start, rfl⟩ (fun s _ h => h ▸ next_sound s)

/-- The orbit stops exactly at F on a run of three 0s or E on a run of two 0s. -/
theorem next_none_iff (s : MS) :
    next s = none ↔ (∃ cb L R, s = ⟨.Fs cb, L, 3 :: R⟩) ∨ (∃ cb L R, s = ⟨.Es cb, L, 2 :: R⟩) := by
  obtain ⟨ph, L, R⟩ := s
  constructor
  · intro h
    cases ph with
    | LS m =>
      cases m with
      | zero => simp [next] at h
      | succ m => simp only [next] at h; split at h <;> simp at h
    | Fs cb =>
      match R with
      | [] => simp [next] at h
      | 0 :: _ => simp [next] at h
      | 1 :: _ => simp [next] at h
      | 2 :: _ => simp [next] at h
      | 3 :: R => exact Or.inl ⟨cb, L, R, rfl⟩
      | (_ + 4) :: _ => simp [next] at h
    | Ds cb =>
      match cb, R with
      | _, [] => simp [next] at h
      | 0, 0 :: _ => simp [next] at h
      | _ + 1, 0 :: _ => simp [next] at h
      | _, (_ + 1) :: _ => simp [next] at h
    | Es cb =>
      match R with
      | [] => simp [next] at h
      | 0 :: _ => simp [next] at h
      | 1 :: _ => simp [next] at h
      | 2 :: R => exact Or.inr ⟨cb, L, R, rfl⟩
      | (_ + 3) :: _ => simp [next] at h
  · rintro (⟨cb, L', R', h⟩ | ⟨cb, L', R', h⟩) <;> cases h <;> rfl

end H139327
