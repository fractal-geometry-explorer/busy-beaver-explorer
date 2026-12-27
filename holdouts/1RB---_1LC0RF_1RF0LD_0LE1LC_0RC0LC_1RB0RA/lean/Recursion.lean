import Machine

/-! # The run of 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA is one recursive map

A *call* is a configuration with C on a 1.  `Ret L e L'` says: a call with `L` to its left comes back to the cell
right of that 1, in state B (`Exit.b`) or F (`Exit.f`), with `L'` to its left.  What lies to the right is never
touched, so it does not occur in the relation.  The seven rules are proved for all lengths and all tapes
(`Ret.sound`).  From one visit to the right end to the next the machine makes exactly one call (`end_step`), so the
whole run is the iteration `Z ↦ 0 :: L'` with `Ret Z e L'`, from the blank tape (`first_end`).  `halts_of_third`
is the way a call can halt; `not_halts_of_orbit` says what a proof of non-halting has to supply.

A *border* is a place where two neighbouring cells are equal.  Seen from a fixed call cell it goes through the
three positions of `border_4`, `border_1`, `border_3`: two calls turn back at it and the third passes.  That is
where the powers of 3 in the trip depths come from. -/

namespace H10753

open TM

/-- `c` reaches `c'`. -/
def To (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem To.trans {a b c : Config} (h : To a b) (h' : To b c) : To a c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact ⟨n + m, steps_seq H10753.trans hn hm⟩

/-- The state in which a call comes back. -/
inductive Exit where
  | b | f

/-- `B` for `b`, `F` for `f`. -/
def Exit.st : Exit → St
  | .b => .B
  | .f => .F

/-- A call with the first tape on its left comes back with the second one. -/
inductive Ret : Tape → Exit → Tape → Prop
  | turn1 (X) : Ret (cons true (cons false X)) .b (cons true (cons false (cons true X)))
  | turn2 (X) : Ret (cons false (cons false X)) .b (cons true (cons true (cons false X)))
  | turn4 (X) : Ret (cons false (cons true (cons false (cons false X)))) .b
      (cons true (cons false (cons true (cons false (cons true X)))))
  | one {X e Y} : Ret X e Y → Ret (cons true (cons true X)) .b (cons true (cons false Y))
  | pass {X Z e Y V} : Ret X .b (cons true Z) → Ret Z e Y → Ret (cons false Y) .b V →
      Ret (cons false (cons true (cons true X))) .f (cons false V)
  | pass' {X Y e V} : Ret X .f Y → Ret Y e V →
      Ret (cons false (cons true (cons true X))) .b (cons true (cons false V))
  | zig (n) {X e Y} : Ret X e Y →
      Ret (rep (n + 1) [false, true, false, true] X) .b (rep (n + 1) [true, false, true, false] Y)

/-- C walks left over `0101…`, eight steps for four cells. -/
theorem walk_left (n : Nat) (L R : Tape) :
    To ⟨rep n [false, true, false, true] L, cons true R, .C⟩
      ⟨L, cons true (rep n [true, false, true, false] R), .C⟩ :=
  ⟨n * 8, cross_l H10753.trans (u := [true]) (s := 8) (q := .C) (fun _ _ => rfl) n L R⟩

/-- B walks right over `1010…`. -/
theorem walk_right (n : Nat) (L R : Tape) :
    To ⟨L, rep n [true, false, true, false] R, .B⟩ ⟨rep n [true, false, true, false] L, R, .B⟩ :=
  ⟨n * 4, cross_r H10753.trans (u := []) (s := 4) (q := .B) (fun _ _ => rfl) n L R⟩

/-- In either state the head comes back over `10` in two steps. -/
theorem over10 (e : Exit) (L R : Tape) :
    To ⟨L, cons true (cons false R), e.st⟩ ⟨cons true (cons false L), R, .B⟩ := by
  cases e <;> exact ⟨2, rfl⟩

/-- The rules hold on the machine, whatever is to the right. -/
theorem Ret.sound {L L' : Tape} {e : Exit} (h : Ret L e L') :
    ∀ R, To ⟨L, cons true R, .C⟩ ⟨L', R, e.st⟩ := by
  induction h with
  | turn1 X => exact fun R => ⟨5, rfl⟩
  | turn2 X => exact fun R => ⟨5, rfl⟩
  | turn4 X => exact fun R => ⟨13, rfl⟩
  | one _ ih => exact fun R => To.trans ⟨2, rfl⟩ ((ih (cons true (cons false R))).trans (over10 _ _ _))
  | pass _ _ _ ih₁ ih₂ ih₃ =>
    intro R
    refine To.trans ⟨3, rfl⟩ ((ih₁ (cons false (cons false (cons false R)))).trans ?_)
    refine To.trans ⟨1, rfl⟩ ((ih₂ (cons true (cons false (cons false R)))).trans ?_)
    refine (over10 _ _ _).trans (To.trans ⟨1, rfl⟩ ((ih₃ (cons true R)).trans ⟨1, rfl⟩))
  | pass' _ _ ih₁ ih₂ =>
    intro R
    refine To.trans ⟨3, rfl⟩ ((ih₁ (cons false (cons false (cons false R)))).trans ?_)
    exact To.trans ⟨2, rfl⟩ ((ih₂ (cons true (cons false R))).trans (over10 _ _ _))
  | @zig n X e Y _ ih =>
    intro R
    refine (walk_left (n + 1) X R).trans ((ih _).trans ?_)
    cases e
    · exact walk_right (n + 1) Y R
    · refine To.trans (b := ⟨cons true (cons false (cons true (cons false Y))),
        rep n [true, false, true, false] R, .B⟩) ⟨4, rfl⟩ ?_
      have h := walk_right n (app [true, false, true, false] Y) R
      rw [rep_app_comm] at h
      exact h

/-- From one visit to the right end to the next: one call. -/
theorem end_step {Z L' : Tape} {e : Exit} (h : Ret Z e L') :
    ∃ n, steps (n + 1) ⟨cons true Z, blank, .B⟩ = some ⟨cons true (cons false L'), blank, .B⟩ := by
  have h1 : steps 1 ⟨cons true Z, blank, .B⟩ = some ⟨Z, cons true (cons true blank), .C⟩ := rfl
  have h2 := over10 e L' blank
  rw [cons_false_blank] at h2
  obtain ⟨n, hn⟩ := (h.sound _).trans h2
  exact ⟨n, steps_congr H10753.trans (Nat.add_comm 1 n) (steps_seq H10753.trans h1 hn)⟩

/-- The run from blank tape is at the right end after one step, with a blank tape below the 1. -/
theorem first_end : To init ⟨cons true blank, blank, .B⟩ := ⟨1, rfl⟩

/-- A halt: a border passes three calls and the third one comes back in F, with a 1 to the right of the call. -/
theorem halts_of_third {X Z Y V R : Tape} {e : Exit} (h₁ : Ret X .b (cons true Z)) (h₂ : Ret Z e Y)
    (h₃ : Ret (cons false Y) .f V) :
    Halts H10753.trans ⟨cons false (cons true (cons true X)), cons true (cons true R), .C⟩ := by
  have h : To ⟨cons false (cons true (cons true X)), cons true (cons true R), .C⟩
      ⟨cons false V, cons true R, .A⟩ := by
    refine To.trans ⟨3, rfl⟩ ((h₁.sound (cons false (cons false (cons false (cons true R))))).trans ?_)
    refine To.trans ⟨1, rfl⟩ ((h₂.sound (cons true (cons false (cons false (cons true R))))).trans ?_)
    exact (over10 _ _ _).trans (To.trans ⟨1, rfl⟩ ((h₃.sound (cons true (cons true R))).trans ⟨1, rfl⟩))
  obtain ⟨n, hn⟩ := h
  exact ⟨n, _, hn, rfl⟩

/-- If every call of the iteration comes back, the machine never halts. -/
theorem not_halts_of_orbit (Z Y : Nat → Tape) (e : Nat → Exit) (h0 : Z 0 = blank)
    (hs : ∀ t, Z (t + 1) = cons false (Y t)) (h : ∀ t, Ret (Z t) (e t) (Y t)) : ¬ HaltsFromBlank := by
  have key : ∀ t, ∃ m, t ≤ m ∧ steps m init = some ⟨cons true (Z t), blank, .B⟩ := by
    intro t
    induction t with
    | zero => exact ⟨1, by omega, by rw [h0]; rfl⟩
    | succ t ih =>
      obtain ⟨m, hm, hr⟩ := ih
      obtain ⟨k, hk⟩ := end_step (h t)
      rw [← hs t] at hk
      exact ⟨m + (k + 1), by omega, steps_seq H10753.trans hr hk⟩
  refine not_halts_of_forall H10753.trans
    (forall_of_unbounded H10753.trans (fun m => ∃ c, steps m init = some c) (fun t => ?_) (fun _ h => h))
  obtain ⟨m, hm, hr⟩ := key t
  exact ⟨m, hm, _, hr⟩

/-- `zig` for a call that comes back in B, with no lower bound on the length. -/
theorem Ret.far {X Y : Tape} (h : Ret X .b Y) :
    ∀ n, Ret (rep n [false, true, false, true] X) .b (rep n [true, false, true, false] Y)
  | 0 => h
  | n + 1 => h.zig n

/-- `1010…` in front of a 1 is a 1 in front of `0101…`. -/
theorem shift1 (n : Nat) (s : Tape) :
    rep n [true, false, true, false] (cons true s) = cons true (rep n [false, true, false, true] s) :=
  (rep_rotate n [true] [false, true, false, true] [true, false, true, false] rfl s).symm

/-- First turn: a border `4n + 4` cells below the call cell is `4n + 5` below it when the call is back. -/
theorem border_4 (n : Nat) (W : Tape) :
    Ret (rep n [false, true, false, true] (cons false (cons true (cons false (cons false (cons true W)))))) .b
      (cons true (rep (n + 1) [false, true, false, true] (cons true W))) := by
  have h := (Ret.turn4 (cons true W)).far n
  rw [shift1] at h
  rw [← rep_app_comm]
  exact h

/-- Second turn: from `4n + 1` to `4n + 3`. -/
theorem border_1 (n : Nat) (W : Tape) :
    Ret (rep n [false, true, false, true] (cons true (cons false (cons true W)))) .b
      (cons true (rep n [false, true, false, true] (cons false (cons true (cons true W))))) := by
  have h := (Ret.turn1 (cons true W)).far n
  rwa [shift1] at h

/-- The third call passes: it makes three calls of its own just beyond the border, two from one cell and one from
two cells to its right, and leaves the border `4n + 4` cells below, ready for a first turn. -/
theorem border_3 (n : Nat) {X Z Y V : Tape} {e : Exit} (h₁ : Ret X .b (cons true Z)) (h₂ : Ret Z e Y)
    (h₃ : Ret (cons false Y) .b V) :
    Ret (rep (n + 1) [false, true, false, true] (cons false (cons true (cons true X)))) .b
      (cons true (rep n [false, true, false, true] (cons false (cons true (cons false (cons false V)))))) := by
  rw [← shift1]
  have h := (Ret.pass h₁ h₂ h₃).zig n
  rwa [← rep_app_comm n [true, false, true, false]] at h

end H10753

#print axioms H10753.Ret.sound
#print axioms H10753.border_3
#print axioms H10753.not_halts_of_orbit
#print axioms H10753.halts_of_third
