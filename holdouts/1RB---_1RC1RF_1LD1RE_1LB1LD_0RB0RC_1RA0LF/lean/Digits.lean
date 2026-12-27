import MirrorMachine
import TM.DigitWord

/-!
# The mirror image of 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF by its digits

The tape is read as two lists of numbers, gaps on the left of the head and blocks of ones on its right (`ltape`, `rtape`).
Two kinds of frames are enough:

* `.a L p R`: state D on the first of `p` ones, or on the 0 behind them, with a 1 on its left, and left of it the gaps `L`;
* `.e L k R`: state E on the first cell of the gaps `L`, with `k` ones on its right.

Their rules contain those of `TM/DigitWord.lean`, which this table shares with
1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA.  So the proved program there runs this table, from any frame (`runs_of_reaches`).
The rules it does not know are here (`rule`): a missing block or a block 0 at an A frame, the gaps 1 and 2 at an E frame, and
the end of the tape.  Behind a gap 1 the machine goes left over gaps 2 (`turn`); it halts only when another gap 1 follows.
Hand-written.
-/

namespace H98843M

open TM TM.DW

/-- The left tape: gap `g` is `g` zeros and a 1. -/
def ltape : List Nat → Tape
  | [] => blank
  | g :: L => rep g [false] (cons true (ltape L))

/-- The right tape: block `b` is a 0 and `b` ones. -/
def rtape : List Nat → Tape
  | [] => blank
  | b :: R => cons false (rep b [true] (rtape R))

def cfg : Fr → Config
  | .a L p R => ⟨cons true (ltape L), rep p [true] (rtape R), .D⟩
  | .e L k R => ⟨TM.tail (ltape L), cons (ltape L 0) (rep k [true] (rtape R)), .E⟩

theorem rtape_hd (R : List Nat) : rtape R = cons false (rep (hd R) [true] (rtape R.tail)) := by
  cases R with
  | nil => exact cons_false_blank.symm
  | cons b R => rfl

theorem ltape_nil : ltape [] = cons false (ltape []) := cons_false_blank.symm

/-- The machine runs from `f` to `g` in at least `n` steps. -/
def Reaches (n : Nat) (f g : Fr) : Prop := ∃ t, n ≤ t ∧ steps t (cfg f) = some (cfg g)

/-! ## An A frame in front of the blocks -/

theorem rule_a1 (L R : List Nat) : Reaches 1 (.a L 0 (1 :: R)) (.e L (4 + hd R) R.tail) := by
  refine ⟨8, by omega, ?_⟩
  show steps 8 ⟨cons true (ltape L), cons false (cons true (rtape R)), .D⟩ = _
  rw [rtape_hd R, Nat.add_comm 4]
  rfl

/-- F sweeps right over ones and turns them into zeros. -/
theorem sweep (b : Nat) (L R : Tape) : steps b ⟨L, rep b [true] R, .F⟩ = some ⟨rep b [false] L, R, .F⟩ := by
  have h := cross_r trans (s := 1) (q := .F) (u := []) (w := [true]) (v := [false]) (fun _ _ => rfl) b L R
  rwa [Nat.mul_one] at h

theorem rule_a2 (L : List Nat) (b : Nat) (R : List Nat) :
    Reaches 1 (.a L 0 ((b + 2) :: R)) (.a (b :: L) (3 + hd R) R.tail) := by
  refine ⟨3 + (b + 2) + 4, by omega, ?_⟩
  have h1 : steps 3 (cfg (.a L 0 ((b + 2) :: R))) =
      some ⟨cons false (cons true (ltape L)), rep (b + 2) [true] (rtape R), .F⟩ := rfl
  have h2 := sweep (b + 2) (cons false (cons true (ltape L))) (rtape R)
  have e : rep (b + 2) [false] (cons false (cons true (ltape L))) =
      cons false (cons false (cons false (ltape (b :: L)))) := rep_app_comm (b + 2) [false] (cons true (ltape L))
  rw [e] at h2
  rw [rtape_hd R] at h1 h2
  refine steps_seq trans (steps_seq trans h1 h2) ?_
  show _ = some (⟨cons true (ltape (b :: L)), rep (3 + hd R) [true] (rtape R.tail), .D⟩ : Config)
  rw [Nat.add_comm 3]
  rfl

/-- Two zeros in front: the head turns, with a block of `x + 2` ones behind it. -/
theorem back0 (x : Nat) (L : List Nat) (T : Tape) :
    steps 5 ⟨cons true (ltape (0 :: L)), cons false (cons false (rep x [true] T)), .D⟩ =
      some ⟨TM.tail (ltape L), cons (ltape L 0) (cons true (cons false (rep (x + 2) [true] T))), .E⟩ := rfl

theorem back1 (x g : Nat) (L : List Nat) (T : Tape) :
    steps 5 ⟨cons true (ltape ((g + 1) :: L)), cons false (cons false (rep x [true] T)), .D⟩ =
      some ⟨cons true (ltape (g :: L)), cons false (rep (x + 2) [true] T), .D⟩ := rfl

theorem back_nil (x : Nat) (T : Tape) :
    steps 5 ⟨cons true (ltape []), cons false (cons false (rep x [true] T)), .D⟩ =
      some ⟨cons true (ltape []), cons false (rep (x + 2) [true] T), .D⟩ := by
  conv => lhs; rw [ltape_nil]
  rfl

/-! ## An E frame behind a gap 1 -/

/-- State B on the 1 of a gap that is used up, with `j` more ones behind it. -/
def atB (j : Nat) (L : List Nat) (k : Nat) (R : List Nat) : Config :=
  ⟨ltape L, cons true (rep j [true] (cons false (rep k [true] (rtape R)))), .B⟩

theorem turn_nil (j k : Nat) (R : List Nat) : steps 5 (atB j [] k R) = some (cfg (.a [] (j + 4) (k :: R))) := by
  unfold atB
  rw [ltape_nil, ltape_nil, ltape_nil, ltape_nil]
  rfl

theorem zeros_cons (n : Nat) (T : Tape) : rep n [false] (cons false T) = cons false (rep n [false] T) :=
  rep_app_comm n [false] T

/-- A gap 0 behind the gap 1: F erases the ones, and the head turns at the block. -/
theorem turn_zero (j k : Nat) (L R : List Nat) : steps (j + 6) (atB j (0 :: L) k R) =
    some ⟨TM.tail (rep j [false] (ltape L)), cons (rep j [false] (ltape L) 0) (rep (k + 3) [true] (rtape R)), .C⟩ := by
  have h1 : steps 2 (atB j (0 :: L) k R) =
      some ⟨cons false (ltape L), rep (j + 1) [true] (cons false (rep k [true] (rtape R))), .F⟩ := rfl
  have h2 := sweep (j + 1) (cons false (ltape L)) (cons false (rep k [true] (rtape R)))
  rw [zeros_cons] at h2
  exact steps_congr trans (a := 2 + (j + 1) + 3) (by omega) (steps_seq trans (steps_seq trans h1 h2) rfl)

theorem zeros_nil : ∀ j : Nat, rep j [false] (ltape []) = ltape []
  | 0 => rfl
  | j + 1 => by
    show cons false (rep j [false] (ltape [])) = _
    rw [zeros_nil j]; exact cons_false_blank

/-- `turn` finds the frame after `atB`; `top` says that there are no gaps behind `L`.  The first argument is fuel. -/
def turn : Nat → Bool → Nat → Runs → Nat → Runs → Option RFr
  | 0, _, _, _, _, _ => none
  | fuel + 1, top, j, L, k, R =>
    match pop L with
    | none => if top then some (.a [] (j + 4) (push k 1 R)) else none
    | some (0, L) =>
      match pop L with
      | none => if top then some (.a [] (k + 3) R) else none
      | some (g, L) =>
        match j + g with
        | 0 => some (.e L (k + 4) R)
        | i + 1 => some (.a (push i 1 L) (k + 3) R)
    | some (1, _) => none
    | some (2, L) => turn fuel top (j + 3) L k R
    | some (3, L) => some (.e L (j + 5) (push k 1 R))
    | some (h + 4, L) => some (.a (push h 1 L) (j + 4) (push k 1 R))

theorem turn_sound (X : List Nat) : ∀ (fuel : Nat) (top : Bool) (j : Nat) (L : Runs) (k : Nat) (R : Runs) (g : RFr),
    turn fuel top j L k R = some g → (top = true → X = []) →
    ∃ t, steps t (atB j (ex L ++ X) k (ex R)) = some (cfg (g.on X)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro top j L k R g h hX
    unfold turn at h
    split at h
    · next hL =>
      split at h
      · next ht =>
        cases h; cases hX ht
        rw [pop_none hL]
        simp only [RFr.on, ex_push1]
        exact ⟨5, turn_nil _ _ _⟩
      · cases h
    · next L hL =>
      rw [pop_some hL]
      split at h
      · next hL =>
        split at h
        · next ht =>
          cases h; cases hX ht
          rw [pop_none hL]
          have h1 := turn_zero j k [] (ex R)
          rw [zeros_nil, ltape_nil] at h1
          exact ⟨_, steps_seq trans h1 (b := 1) rfl⟩
        · cases h
      · next g L hL =>
        rw [pop_some hL]
        have e : rep j [false] (ltape (g :: (ex L ++ X))) = rep (j + g) [false] (cons true (ltape (ex L ++ X))) :=
          (rep_add j g [false] _).symm
        have h1 := turn_zero j k (g :: (ex L ++ X)) (ex R)
        rw [e] at h1
        split at h
        · next h0 =>
          cases h
          rw [h0] at h1
          exact ⟨_, steps_seq trans h1 (b := 1) rfl⟩
        · next i h0 =>
          cases h
          rw [h0] at h1
          simp only [RFr.on, ex_push1]
          exact ⟨_, steps_seq trans h1 (b := 1) rfl⟩
    · cases h
    · next L hL =>
      rw [pop_some hL]
      obtain ⟨t, h1⟩ := ih _ _ _ _ _ _ h hX
      exact ⟨3 + t, steps_seq trans rfl h1⟩
    · next hL =>
      cases h
      rw [pop_some hL]
      simp only [RFr.on, ex_push1]
      exact ⟨5, rfl⟩
    · next hL =>
      cases h
      rw [pop_some hL]
      simp only [RFr.on, ex_push1]
      exact ⟨5, rfl⟩

/-! ## The rules -/

/-- The head turns in front of the gaps `L` with a block of `x` ones behind it. -/
def back (top : Bool) (L : Runs) (x : Nat) (R : Runs) : Option RFr :=
  match pop L with
  | none => if top then some (.a [] 0 (push x 1 R)) else none
  | some (0, L) => some (.e L 1 (push x 1 R))
  | some (g + 1, L) => some (.a (push g 1 L) 0 (push x 1 R))

/-- One rule; `top` says that there are no gaps behind those of the frame. -/
def rule (top : Bool) : RFr → Option RFr
  | .a _ (_ + 1) _ => none
  | .a L 0 R =>
    match pop R with
    | none => back top L 2 []
    | some (0, R) => let u := pop0 R; back top L (u.1 + 2) u.2
    | some (1, R) => let u := pop0 R; some (.e L (4 + u.1) u.2)
    | some (b + 2, R) => let u := pop0 R; some (.a (push b 1 L) (3 + u.1) u.2)
  | .e L k R =>
    match pop L with
    | none => if top then some (.a [] 1 (push k 1 R)) else none
    | some (0, L) =>
      match pop L with
      | none => if top then some (.a [] 0 (push k 1 R)) else none
      | some (0, L) => some (.e L 1 (push k 1 R))
      | some (g + 1, L) => some (.a (push g 1 L) 0 (push k 1 R))
    | some (1, L) => turn lots top 0 L k R
    | some (2, L) => some (.e L 2 (push k 1 R))
    | some (g + 3, L) => some (.a (push g 1 L) 1 (push k 1 R))

theorem back_sound {top : Bool} {L : Runs} {x : Nat} {R : Runs} {g : RFr} (h : back top L (x + 2) R = some g) (X : List Nat)
    (hX : top = true → X = []) :
    steps 5 ⟨cons true (ltape (ex L ++ X)), cons false (cons false (rep x [true] (rtape (ex R)))), .D⟩ = some (cfg (g.on X)) := by
  unfold back at h
  split at h
  · next hL =>
    split at h
    · next ht =>
      cases h; cases hX ht
      rw [pop_none hL]
      simp only [RFr.on, ex_push1]
      exact back_nil _ _
    · cases h
  · next hL => cases h; rw [pop_some hL]; simp only [RFr.on, ex_push1]; exact back0 _ _ _
  · next hL => cases h; rw [pop_some hL]; simp only [RFr.on, ex_push1]; exact back1 _ _ _ _

theorem e_nil (k : Nat) (R : List Nat) : Reaches 1 (.e [] k R) (.a [] 1 (k :: R)) := by
  refine ⟨3, by omega, ?_⟩
  show steps 3 ⟨TM.tail (ltape []), cons (ltape [] 0) (rep k [true] (rtape R)), .E⟩ = _
  rw [ltape_nil, ltape_nil, ltape_nil]
  rfl

theorem e0_nil (k : Nat) (R : List Nat) : Reaches 1 (.e [0] k R) (.a [] 0 (k :: R)) := by
  refine ⟨2, by omega, ?_⟩
  show steps 2 ⟨ltape [], cons true (rep k [true] (rtape R)), .E⟩ = _
  rw [ltape_nil]
  rfl

theorem Reaches.mono {a b : Nat} {f g : Fr} (h : Reaches a f g) (hb : b ≤ a) : Reaches b f g := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, Nat.le_trans hb ht, h⟩

theorem rule_sound {top : Bool} {f g : RFr} (h : rule top f = some g) (X : List Nat) (hX : top = true → X = []) :
    Reaches 0 (f.on X) (g.on X) := by
  unfold rule at h
  split at h
  · cases h
  · next L R =>
    split at h
    · next hR =>
      have h1 := back_sound (x := 0) h X hX
      refine ⟨5, by omega, ?_⟩
      rw [RFr.on, pop_none hR]
      show steps 5 ⟨cons true (ltape (ex L ++ X)), rtape [], .D⟩ = _
      rw [← h1, rtape_hd [], rtape_hd [].tail]
      rfl
    · next s hR =>
      have h2 := pop0_spec s
      have h1 := back_sound h X hX
      refine ⟨5, by omega, ?_⟩
      rw [RFr.on, pop_some hR]
      show steps 5 ⟨cons true (ltape (ex L ++ X)), cons false (rtape (ex s)), .D⟩ = _
      rw [rtape_hd (ex s), h2.1, h2.2, h1]
    · next s hR =>
      cases h
      have h2 := pop0_spec s
      have h1 := rule_a1 (ex L ++ X) (ex s)
      rw [h2.1, h2.2] at h1
      rw [RFr.on, pop_some hR]
      exact h1.mono (by omega)
    · next b s hR =>
      cases h
      have h2 := pop0_spec s
      have h1 := rule_a2 (ex L ++ X) b (ex s)
      rw [h2.1, h2.2] at h1
      simp only [RFr.on, pop_some hR, ex_push1]
      exact h1.mono (by omega)
  · next L k R =>
    split at h
    · next hL =>
      split at h
      · next ht =>
        cases h; cases hX ht
        simp only [RFr.on, pop_none hL, ex_push1]
        exact (e_nil _ _).mono (by omega)
      · cases h
    · next hL =>
      split at h
      · next hs =>
        split at h
        · next ht =>
          cases h; cases hX ht
          simp only [RFr.on, pop_some hL, pop_none hs, ex_push1]
          exact (e0_nil _ _).mono (by omega)
        · cases h
      · next hs => cases h; simp only [RFr.on, pop_some hL, pop_some hs, ex_push1]; exact ⟨2, by omega, rfl⟩
      · next hs => cases h; simp only [RFr.on, pop_some hL, pop_some hs, ex_push1]; exact ⟨2, by omega, rfl⟩
    · next L' hL =>
      obtain ⟨t, h1⟩ := turn_sound X _ _ _ _ _ _ _ h hX
      simp only [RFr.on, pop_some hL]
      exact ⟨1 + t, by omega, steps_seq trans rfl h1⟩
    · next hL => cases h; simp only [RFr.on, pop_some hL, ex_push1]; exact ⟨3, by omega, rfl⟩
    · next hL => cases h; simp only [RFr.on, pop_some hL, ex_push1]; exact ⟨3, by omega, rfl⟩

instance : Rules where
  Rch := Reaches
  refl f := ⟨0, Nat.le_refl 0, rfl⟩
  trans := fun ⟨s, hs, h1⟩ ⟨t, ht, h2⟩ => ⟨s + t, by omega, steps_seq _ h1 h2⟩
  mono := Reaches.mono
  fill1 _ _ _ := ⟨1, by omega, rfl⟩
  a1 := rule_a1
  a2 := rule_a2
  e00 _ _ _ := ⟨2, by omega, rfl⟩
  e0 _ _ _ _ := ⟨2, by omega, rfl⟩
  e3 _ _ _ _ := ⟨3, by omega, rfl⟩
  e_nil := e_nil
  e0_nil := e0_nil
  loc := rule false
  loc_ok h X := rule_sound h X (fun h => by cases h)
  fin := rule true
  fin_ok h := rule_sound h [] (fun _ => rfl)

/-- `k` laps of the program from the frame `f`, which the machine reaches from blank tape in state `q`. -/
theorem runs_of_reaches {q : St} {n : Nat} {f : RFr} (hf : steps n (blankCfg q) = some (cfg (f.on []))) {k T : Nat}
    (h : reaches f k T = true) : ∃ c, steps (2 ^ T) (blankCfg q) = some c := by
  obtain ⟨g, t, h1, h2⟩ := reach_of_reaches h
  have h3 := steps_seq trans hf h2
  rw [show n + t = 2 ^ T + (n + t - 2 ^ T) by omega] at h3
  exact steps_le trans h3

end H98843M
