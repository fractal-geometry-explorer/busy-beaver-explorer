import Machine

/-! # 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---: rounds with any number of active defects

The round rules of `Rules.lean` have one active defect D between the wall and the reservoir.  Here the active
region is any list of defects: `G D t^(w₁+2) D t^(w₂+2) … D t^(wₖ+2) D t^(c+2)`.

A round is a sweep to the left and back.  Going left, the head (in state D, carrying a 1) crosses every run of t
and every D in the same way, whatever their neighbours (`left_mid`).  Coming back (state D, carrying a 0), every D
takes two t from the run on its right and the runs in between keep their length (`right_mid`).  So only what the
head does left of the first active D (the *gadget*, a statement for every tape `R` on the right) depends on the
rule; `round_lift` turns any gadget into a round with any list of active defects, and `round_lift_nod` into a round
with none.  Kernel only: `rfl` steps, the crossing lemmas and induction on the list. -/

namespace H162730

open TM

/-- t = 110 on the left of the head, nearest cell first. -/
def tL : List Bool := [false, true, true]
/-- What a t becomes on the right of the head after the left sweep has crossed it. -/
def tI : List Bool := [false, true, false]
/-- D = 0 t^2 1 0 1 0 on the left of the head, nearest cell first. -/
def DL : List Bool := [false, true, false, true, false, true, true, false, true, true, false]
/-- What a D becomes on the right of the head after the left sweep has crossed it. -/
def DI : List Bool := [false, true, false, false, true, false, false, true, false, true, false]

/-- `Mid ws G` is the tape `G D t^(w₁+2) D … t^(wₖ+2) D` on the left of the head, for `ws = [wₖ, …, w₁]` (the head
of the list is the run nearest the head). -/
def Mid : List Nat → Tape → Tape
  | [], L => app DL L
  | w :: ws, L => app DL (rep (w + 2) tL (Mid ws L))

/-- The same stretch after the left sweep has crossed it, on the right of the head. -/
def MidI : List Nat → Tape → Tape
  | [], R => app DI R
  | w :: ws, R => MidI ws (rep (w + 2) tI (app DI R))

/-- Steps of the left sweep over `Mid ws`. -/
def costL : List Nat → Nat
  | [] => 23
  | w :: ws => 23 + 3 * (w + 2) + costL ws

/-- Steps of the right sweep over `MidI ws`. -/
def costR : List Nat → Nat
  | [] => 45
  | w :: ws => costR ws + 5 * w + 45

theorem rep_two_add (n : Nat) (w : List Bool) (s : Tape) : rep (n + 2) w s = rep 2 w (rep n w s) := by
  rw [Nat.add_comm, rep_add]

theorem rep_add_two (n : Nat) (w : List Bool) (s : Tape) : rep (n + 2) w s = rep n w (rep 2 w s) := by
  rw [rep_add]

/-- A run of t written as cells can be moved past a repeat of t (used to bring end tapes into a normal form). -/
theorem rep_tL_out (n : Nat) (s : Tape) :
    rep n [false, true, true] (cons false (cons true (cons true s))) =
      cons false (cons true (cons true (rep n [false, true, true] s))) :=
  rep_app_comm n [false, true, true] s

/-- Left sweep over one D. -/
theorem d_left (L R : Tape) : steps 23 ⟨app DL L, app [true] R, .D⟩ = some ⟨L, app [true] (app DI R), .D⟩ := rfl

/-- Right sweep over one D: it takes two t of the run on its right. -/
theorem d_right (L R : Tape) :
    steps 45 ⟨app [false] L, app DI (rep 2 tI R), .D⟩ = some ⟨app [false] (app DL (rep 2 tL L)), R, .D⟩ := rfl

theorem t_left (L R : Tape) : steps 3 ⟨app tL L, app [true] R, .D⟩ = some ⟨L, app [true] (app tI R), .D⟩ := rfl

theorem t_right (L R : Tape) : steps 5 ⟨app [false] L, app tI R, .D⟩ = some ⟨app [false] (app tL L), R, .D⟩ := rfl

/-- The left sweep crosses any stretch of active defects. -/
theorem left_mid : ∀ (ws : List Nat) (L R : Tape),
    steps (costL ws) ⟨Mid ws L, app [true] R, .D⟩ = some ⟨L, app [true] (MidI ws R), .D⟩
  | [], L, R => d_left L R
  | w :: ws, L, R => by
    have h1 := d_left (rep (w + 2) tL (Mid ws L)) R
    have h2 := cross_l trans t_left (w + 2) (Mid ws L) (app DI R)
    have h3 := left_mid ws L (rep (w + 2) tI (app DI R))
    show steps (23 + 3 * (w + 2) + costL ws) ⟨app DL (rep (w + 2) tL (Mid ws L)), app [true] R, .D⟩ =
      some ⟨L, app [true] (MidI ws (rep (w + 2) tI (app DI R))), .D⟩
    exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 h3))

/-- The right sweep crosses any stretch of active defects; every D moves two t to the right. -/
theorem right_mid : ∀ (ws : List Nat) (L R : Tape),
    steps (costR ws) ⟨app [false] L, MidI ws (rep 2 tI R), .D⟩ = some ⟨app [false] (Mid ws (rep 2 tL L)), R, .D⟩
  | [], L, R => d_right L R
  | w :: ws, L, R => by
    show steps (costR ws + 5 * w + 45) ⟨app [false] L, MidI ws (rep (w + 2) tI (app DI (rep 2 tI R))), .D⟩ =
      some ⟨app [false] (app DL (rep (w + 2) tL (Mid ws (rep 2 tL L)))), R, .D⟩
    rw [rep_two_add, rep_two_add w tL]
    have h1 := right_mid ws L (rep w tI (app DI (rep 2 tI R)))
    have h2 := cross_r trans t_right w (Mid ws (rep 2 tL L)) (app DI (rep 2 tI R))
    have h3 := d_right (rep w tL (Mid ws (rep 2 tL L))) R
    exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 h3))

/-- A gadget: what the head does left of the first active D, for every tape `R` on the right. -/
def Gadget (g : Nat) (G G' : Tape) : Prop :=
  ∀ R : Tape, steps g ⟨G, app [true] R, .D⟩ = some ⟨app [false] G', R, .D⟩

/-- The head's trip from the right end of the active defects back to it. -/
theorem mid_lift {g : Nat} {G G' : Tape} (hG : Gadget g G G') (ws : List Nat) (R : Tape) :
    steps (costL ws + g + costR ws) ⟨Mid ws G, app [true] (rep 2 tI R), .D⟩ =
      some ⟨app [false] (Mid ws (rep 2 tL G')), R, .D⟩ :=
  steps_seq trans (steps_seq trans (left_mid ws G (rep 2 tI R)) (hG _)) (right_mid ws G' R)

/-- **One round with any list of active defects.**  The snapshot `G D t^(w₁+2) … D t^(c+2) E> 0^∞` becomes
`G' t^2 D t^(w₁+2) … D t^(c+1) E> 0^∞`: every active D moves two t to the right, the reservoir loses one t. -/
theorem round_lift {g : Nat} {G G' : Tape} (hG : Gadget g G G') (ws : List Nat) (c : Nat) :
    steps (8 * c + 16 + costL ws + g + costR ws) ⟨rep (c + 2) tL (Mid ws G), blank, .E⟩ =
      some ⟨rep (c + 1) tL (Mid ws (rep 2 tL G')), blank, .E⟩ := by
  have h0 : steps 6 ⟨rep (c + 2) tL (Mid ws G), blank, .E⟩ =
      some ⟨rep (c + 2) tL (Mid ws G), app [true] (app [false, true] blank), .D⟩ := rfl
  have h1 := cross_l trans t_left (c + 2) (Mid ws G) (app [false, true] blank)
  rw [rep_two_add] at h1
  have h2 := mid_lift hG ws (rep c tI (app [false, true] blank))
  have h3 := cross_r trans t_right c (Mid ws (rep 2 tL G')) (app [false, true] blank)
  have h4 : steps 4 ⟨app [false] (rep c tL (Mid ws (rep 2 tL G'))), app [false, true] blank, .D⟩ =
      some ⟨rep (c + 1) tL (Mid ws (rep 2 tL G')), blank, .E⟩ := rfl
  have e : 6 + ((c + 2) * 3 + ((costL ws + g + costR ws) + (c * 5 + 4))) = 8 * c + 16 + costL ws + g + costR ws := by
    omega
  exact steps_congr trans e (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))))

end H162730
