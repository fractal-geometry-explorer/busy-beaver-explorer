import Machine
import TM.MapOrbit
import TM.ListFrame

/-!
# 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC: the map on (k, R)

The tape is blank, then k ones, then a finite word R with the head on its first cell in state D, then blank.

One **trip** (`rw_`): the head passes the words 11 and 100; at the first place where neither fits, 0 becomes 111 and
101 becomes 10010.  It comes back with k smaller by 2.  When the ones are used up the head **visits** the left end
(`visit`): the first run of 1s of the word becomes the new counter k, and the machine halts if that run is followed
by exactly one 0.

`halts_iff`: the machine halts from blank tape if and only if this map stops.  `next_none_iff` says where it stops.
-/

namespace H41852

open TM

/-- The finite word r, then blank tape. -/
def wd (r : List Bool) : Tape := app r blank

/-- The word after a trip, without its first cell, which is a 1. -/
def turn : List Bool → List Bool
  | [] => [true, true]
  | false :: x => true :: true :: x
  | [true] => [false, false, true, true, true]
  | true :: true :: x => true :: true :: turn x
  | [true, false] => [false, false, true, true, true]
  | true :: false :: false :: x => false :: false :: true :: turn x
  | true :: false :: true :: x => false :: false :: true :: false :: x

/-- The word after a trip. -/
def rw_ (r : List Bool) : List Bool := true :: turn r

/-- The word at the visit of the left end when no 1 is left for the last trip. -/
def last : List Bool → List Bool
  | [] => [true]
  | false :: x => true :: x
  | [true] => true :: true :: rw_ []
  | true :: true :: x => true :: false :: false :: x
  | [true, false] => true :: true :: rw_ []
  | true :: false :: false :: x => true :: true :: rw_ x
  | true :: false :: true :: x => true :: true :: true :: false :: x

/-- The visit: `n` ones have been passed. -/
def visit (n : Nat) : List Bool → Option (Nat × List Bool)
  | [] => some (n + 3, [])
  | true :: y => visit (n + 1) y
  | [false] => some (n + 3, [])
  | false :: true :: _ => none
  | [false, false] => some (n + 3, [])
  | false :: false :: false :: y => some (n + 3, y)
  | false :: false :: true :: y => some (n + 1, true :: false :: y)

/-- The map. -/
def next : Nat × List Bool → Option (Nat × List Bool)
  | (0, r) => visit 0 (last r)
  | (1, r) => visit 0 (rw_ r)
  | (k + 2, r) => some (k, rw_ r)

def cfg (s : Nat × List Bool) : Config := ⟨rep s.1 [true] blank, wd s.2, .D⟩

abbrev Pl : Config → Config → Prop := Plus trans

theorem wd_cons (a : Bool) (r : List Bool) : wd (a :: r) = cons a (wd r) := rfl
theorem wd_nil : wd [] = cons false (wd []) := cons_false_blank.symm
theorem wd_F : wd [false] = wd [] := cons_false_blank
theorem wd_FF : wd [false, false] = wd [] := by rw [wd_cons, wd_F, ← wd_nil]

/-! ## One trip, for any two cells further left -/

theorem t_zero (h : Bool) (L X : Tape) :
    steps 2 ⟨cons true (cons h L), cons false X, .D⟩ = some ⟨L, cons h (cons true (cons true X)), .D⟩ := rfl

theorem t_eleven (L X : Tape) :
    steps 6 ⟨cons true L, cons true (cons true X), .D⟩ = some ⟨cons true (cons false (cons true L)), X, .D⟩ := rfl

theorem t_eleven_back (h : Bool) (L X : Tape) :
    steps 2 ⟨cons true (cons h L), cons false X, .D⟩ = some ⟨L, cons h (cons true (cons true X)), .D⟩ := rfl

theorem t_hundred (L X : Tape) :
    steps 3 ⟨L, cons true (cons false (cons false X)), .D⟩ = some ⟨cons true (cons false (cons true L)), X, .D⟩ := rfl

theorem t_hundred_back (h : Bool) (L X : Tape) :
    steps 5 ⟨cons true (cons true (cons h L)), cons false X, .D⟩ =
      some ⟨L, cons h (cons false (cons false (cons true X))), .D⟩ := rfl

theorem t_split (h : Bool) (L X : Tape) :
    steps 8 ⟨cons true (cons h L), cons true (cons false (cons true X)), .D⟩ =
      some ⟨L, cons h (cons false (cons false (cons true (cons false X)))), .D⟩ := rfl

theorem trip_nil (h : Bool) (L : Tape) : Pl ⟨cons true (cons h L), wd [], .D⟩ ⟨L, cons h (wd [true, true]), .D⟩ :=
  plus_of (t_zero h L (wd [])) (cfg_eq rfl wd_nil) rfl

theorem trip_hundred {h : Bool} {L : Tape} {x y : List Bool}
    (ih : ∀ (h : Bool) (L : Tape), Pl ⟨cons true (cons h L), wd x, .D⟩ ⟨L, cons h (wd y), .D⟩) :
    Pl ⟨cons true (cons h L), cons true (cons false (cons false (wd x))), .D⟩
      ⟨L, cons h (cons false (cons false (cons true (wd y)))), .D⟩ :=
  (plus_of (t_hundred _ _) rfl rfl).trans ((ih false _).trans (plus_of (t_hundred_back h L _) rfl rfl))

/-- **A trip.** -/
theorem trip (r : List Bool) : ∀ (h : Bool) (L : Tape),
    Pl ⟨cons true (cons h L), wd r, .D⟩ ⟨L, cons h (wd (turn r)), .D⟩ := by
  induction r using turn.induct with
  | case1 => exact trip_nil
  | case2 x => exact fun h L => plus_of (t_zero h L (wd x)) rfl rfl
  | case3 =>
    intro h L
    have := trip_hundred (h := h) (L := L) trip_nil
    rw [← wd_nil, ← wd_nil] at this
    exact this
  | case4 x ih =>
    exact fun h L => (plus_of (t_eleven _ _) rfl rfl).trans ((ih false _).trans (plus_of (t_eleven_back h L _) rfl rfl))
  | case5 =>
    intro h L
    have := trip_hundred (h := h) (L := L) trip_nil
    rw [← wd_nil] at this
    exact this
  | case6 x ih => exact fun h L => trip_hundred ih
  | case7 x => exact fun h L => plus_of (t_split h L (wd x)) rfl rfl

/-! ## The visit of the left end -/

theorem to_A (X : Tape) : steps 2 ⟨blank, cons false X, .D⟩ = some ⟨blank, cons true X, .A⟩ := by
  have h : steps 2 ⟨cons false blank, cons false X, .D⟩ = some ⟨cons false blank, cons true X, .A⟩ := rfl
  rwa [cons_false_blank] at h

theorem last_hundred {x : List Bool} : Pl ⟨blank, cons true (cons false (cons false (wd x))), .D⟩
    ⟨blank, cons true (cons true (wd (rw_ x))), .A⟩ := by
  have h1 : Pl ⟨blank, cons true (cons false (cons false (wd x))), .D⟩ ⟨cons true (cons false (cons true blank)), wd x, .D⟩ :=
    plus_of (t_hundred _ _) rfl rfl
  have h2 := trip x false (cons true blank)
  have h3 : steps 4 ⟨cons true (cons false (cons false blank)), cons false (wd (turn x)), .D⟩ =
      some ⟨cons false blank, cons true (cons true (cons true (wd (turn x)))), .A⟩ := rfl
  rw [cons_false_blank, cons_false_blank] at h3
  exact h1.trans (h2.trans (plus_of h3 rfl rfl))

theorem last_step (r : List Bool) : Pl (cfg (0, r)) ⟨blank, wd (last r), .A⟩ := by
  show Pl ⟨blank, wd r, .D⟩ _
  match r with
  | [] => exact plus_of (to_A blank) (cfg_eq rfl wd_nil) rfl
  | false :: x => exact plus_of (to_A (wd x)) rfl rfl
  | [true] =>
    have := last_hundred (x := [])
    rw [← wd_nil, ← wd_nil] at this
    exact this
  | [true, false] =>
    have := last_hundred (x := [])
    rw [← wd_nil] at this
    exact this
  | true :: false :: false :: x => exact last_hundred
  | true :: true :: x =>
    have h : steps 5 ⟨cons false (cons false blank), cons true (cons true (wd x)), .D⟩ =
      some ⟨cons false blank, cons true (cons false (cons false (wd x))), .A⟩ := rfl
    rw [cons_false_blank, cons_false_blank] at h
    exact plus_of h rfl rfl
  | true :: false :: true :: x =>
    have h : steps 7 ⟨cons false (cons false blank), cons true (cons false (cons true (wd x))), .D⟩ =
      some ⟨cons false blank, cons true (cons true (cons true (cons false (wd x)))), .A⟩ := rfl
    rw [cons_false_blank, cons_false_blank] at h
    exact plus_of h rfl rfl

def Rel (s : Nat × List Bool) (c : Config) : Prop := c = cfg s

theorem visit_step (y : List Bool) : ∀ n : Nat,
    Lands trans Rel ⟨rep n [true] blank, wd y, .A⟩ (visit n y) := by
  have three : ∀ (n : Nat) (X : Tape), Pl ⟨rep n [true] blank, cons false (cons false (cons false X)), .A⟩
      ⟨rep (n + 3) [true] blank, X, .D⟩ := fun n X => plus_of (k := 3) rfl rfl rfl
  have nil : ∀ n : Nat, Lands trans Rel ⟨rep n [true] blank, wd [], .A⟩ (some (n + 3, [])) := by
    intro n
    refine ⟨_, ?_, rfl⟩
    have := three n (wd [])
    rw [← wd_nil, ← wd_nil, ← wd_nil] at this
    exact this
  induction y with
  | nil => exact nil
  | cons a y ih =>
    intro n
    cases a with
    | true => exact Lands.pre (plus_of (k := 1) rfl rfl rfl) (ih (n + 1))
    | false =>
      match y with
      | [] => rw [wd_F]; exact nil n
      | true :: y => exact ⟨1, _, rfl, rfl⟩
      | [false] => rw [wd_FF]; exact nil n
      | false :: false :: y => exact ⟨_, three n (wd y), rfl⟩
      | false :: true :: y => exact ⟨_, plus_of (k := 3) rfl rfl rfl, rfl⟩

/-- Every state lands where `next` says, or halts where `next` stops. -/
theorem lands (s : Nat × List Bool) : Lands trans Rel (cfg s) (next s) := by
  obtain ⟨k, r⟩ := s
  match k with
  | 0 => exact Lands.pre (last_step r) (visit_step _ 0)
  | 1 =>
    have h := trip r false blank
    rw [cons_false_blank] at h
    exact Lands.pre (h.trans (plus_of (to_A (wd (turn r))) rfl rfl)) (visit_step _ 0)
  | k + 2 => exact ⟨_, trip r true (rep k [true] blank), rfl⟩

theorem start3 : steps 3 init = some (cfg (3, [])) := by
  have h : steps 3 ⟨blank, cons false (cons false (cons false blank)), .A⟩ =
    some ⟨cons true (cons true (cons true blank)), blank, .D⟩ := rfl
  rw [cons_false_blank, cons_false_blank, cons_false_blank] at h
  exact h

/-- **The machine halts from blank tape if and only if the map stops**, started from k = 3 and the empty word. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit next (3, []) n = none :=
  halts_iff_orbit (Rel := Rel) ⟨3, _, start3, rfl⟩ (fun s _ h => h ▸ lands s)

theorem visit_none (y : List Bool) : ∀ n, visit n y = none ↔ ∃ m z, y = List.replicate m true ++ false :: true :: z := by
  induction y with
  | nil => intro n; simp [visit]
  | cons a y ih =>
    intro n
    cases a with
    | true =>
      rw [show visit n (true :: y) = visit (n + 1) y from rfl, ih]
      constructor
      · rintro ⟨m, z, rfl⟩; exact ⟨m + 1, z, rfl⟩
      · rintro ⟨m, z, h⟩
        cases m with
        | zero => cases h
        | succ m => exact ⟨m, z, by simpa [List.replicate_succ] using h⟩
    | false =>
      constructor
      · intro h
        match y, h with
        | true :: z, _ => exact ⟨0, z, rfl⟩
        | [], h => cases h
        | [false], h => cases h
        | false :: false :: _, h => cases h
        | false :: true :: _, h => cases h
      · rintro ⟨m, z, h⟩
        cases m with
        | zero => cases h; rfl
        | succ m => cases h

/-- The map stops only at a visit of the left end where the first run of 1s is followed by exactly one 0. -/
theorem next_none_iff (k : Nat) (r : List Bool) : next (k, r) = none ↔
    ∃ m z, (k = 0 ∧ last r = List.replicate m true ++ false :: true :: z) ∨
      (k = 1 ∧ rw_ r = List.replicate m true ++ false :: true :: z) := by
  match k with
  | 0 => simp [next, visit_none]
  | 1 => simp [next, visit_none]
  | k + 2 => simp [next]

/-! ## Another tape halts -/

theorem halts_iff_from (s : Nat × List Bool) : Halts trans (cfg s) ↔ ∃ n, orbit next s n = none :=
  halts_iff_orbit (Rel := Rel) ⟨0, _, rfl, rfl⟩ (fun s _ h => h ▸ lands s)

/-- From two 1s and the word 00001 the machine halts, after 31 moves of the map. -/
theorem some_tape_halts : Halts trans (cfg (2, [false, false, false, false, true])) :=
  (halts_iff_from _).2 ⟨31, by decide +kernel⟩

end H41852
