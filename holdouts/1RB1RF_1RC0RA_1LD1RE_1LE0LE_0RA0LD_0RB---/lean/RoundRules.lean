import TickRule

/-! The whole machine 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- as nine rules for one map on words.

`Ev x y` says: when the head enters the tape `x` from the left (state A on its first cell, a 0 behind it), it comes
back out on the left (state D on that 0) and has left `y` in place of `x`.  Every visit is built from the nine rules
below, by recursion on the word; the only words without a rule start with `11`, and there the machine halts.

A round starts with everything left of the head blank, and with the right side `1 x`.  It ends at the next such
start, whose word is `y` with `Ev (1 x) y` (`round`).  So the machine runs forever as soon as there is a set of words
such that every word of the set has such a `y` in the set (`never_halts`). -/

namespace H75094

open TM

/-- One visit of the head to the right side, as a relation between the word before and the word after. -/
inductive Ev : Tape → Tape → Prop
  | r000 (x : Tape) : Ev (app [false, false, false] x) (app [false, false, true] x)
  | r0011 (x : Tape) : Ev (app [false, false, true, true] x) (app [false, false, true, false] x)
  | r01 {x y : Tape} : Ev x y → Ev (app [false, true] x) (app [false, true] y)
  | r0010 {x y : Tape} : Ev x y → Ev (app [false, false, true, false] x) (app [false, false, false, true] y)
  | r1000 {x y : Tape} : Ev x y → Ev (app [true, false, false, false] x) (app [false, true, false, true] y)
  | r101 {x y z : Tape} : Ev x y → Ev (cons true y) z → Ev (app [true, false, true] x) (app [false, true] z)
  | r10011 (x : Tape) : Ev (app [true, false, false, true, true] x) (app [false, true, false, false, false] x)
  | r10010 {x y z : Tape} : Ev x y → Ev (app [false, false, true] y) z →
      Ev (app [true, false, false, true, false] x) (app [false, true] z)

/-- The left pass over the pair `10`. -/
theorem back_01 (L z : Tape) :
    steps 2 ⟨app [true, false] L, cons false z, .D⟩ = some ⟨L, cons false (app [false, true] z), .D⟩ := rfl

/-- Every rule is a run of the machine. -/
theorem Ev.sound {x y : Tape} (h : Ev x y) :
    ∀ L : Tape, Reach ⟨cons false L, x, .A⟩ ⟨L, cons false y, .D⟩ := by
  induction h with
  | r000 x => exact fun L => ⟨5, rfl⟩
  | r0011 x => exact fun L => ⟨13, rfl⟩
  | @r01 x y _ ih =>
    intro L
    have h1 : steps 2 ⟨cons false L, app [false, true] x, .A⟩ = some ⟨cons false (app [true, false] L), x, .A⟩ := rfl
    exact (Reach.of h1).trans ((ih (app [true, false] L)).trans (Reach.of (back_01 L y)))
  | @r0010 x y _ ih =>
    intro L
    have h1 : steps 4 ⟨cons false L, app [false, false, true, false] x, .A⟩
      = some ⟨cons false (app [true, true, true, false] L), x, .A⟩ := rfl
    have h2 : steps 4 ⟨app [true, true, true, false] L, cons false y, .D⟩
      = some ⟨L, cons false (app [false, false, false, true] y), .D⟩ := rfl
    exact (Reach.of h1).trans ((ih _).trans (Reach.of h2))
  | @r1000 x y _ ih =>
    intro L
    have h1 : steps 8 ⟨cons false L, app [true, false, false, false] x, .A⟩
      = some ⟨cons false (app [true, false, true, false] L), x, .A⟩ := rfl
    have h2 : steps 4 ⟨app [true, false, true, false] L, cons false y, .D⟩
      = some ⟨L, cons false (app [false, true, false, true] y), .D⟩ := rfl
    exact (Reach.of h1).trans ((ih _).trans (Reach.of h2))
  | @r101 x y z _ _ ih₁ ih₂ =>
    intro L
    have h1 : steps 3 ⟨cons false L, app [true, false, true] x, .A⟩
      = some ⟨cons false (app [false, true, false] L), x, .A⟩ := rfl
    have h2 : steps 2 ⟨app [false, true, false] L, cons false y, .D⟩
      = some ⟨cons false (app [true, false] L), cons true y, .A⟩ := rfl
    exact (Reach.of h1).trans ((ih₁ _).trans ((Reach.of h2).trans ((ih₂ _).trans (Reach.of (back_01 L z)))))
  | r10011 x => exact fun L => ⟨9, rfl⟩
  | @r10010 x y z _ _ ih₁ ih₂ =>
    intro L
    have h1 : steps 5 ⟨cons false L, app [true, false, false, true, false] x, .A⟩
      = some ⟨cons false (app [true, true, false, true, false] L), x, .A⟩ := rfl
    have h2 : steps 4 ⟨app [true, true, false, true, false] L, cons false y, .D⟩
      = some ⟨cons false (app [true, false] L), app [false, false, true] y, .A⟩ := rfl
    exact (Reach.of h1).trans ((ih₁ _).trans ((Reach.of h2).trans ((ih₂ _).trans (Reach.of (back_01 L z)))))

/-- The start of a round with the word `x`: D on a 0 with everything to its left blank. -/
def Start (x : Tape) : Config := ⟨blank, cons false x, .D⟩

/-- A round: two steps turn the head round at the blank left side, and one visit to `1 x` ends the round. -/
theorem round {x y : Tape} (h : Ev (cons true x) y) : ∃ n, steps (n + 2) (Start x) = some (Start y) := by
  obtain ⟨n, hn⟩ := h.sound blank
  have h1 : steps 2 (Start x) = some ⟨cons false blank, cons true x, .A⟩ := rfl
  have h2 := steps_seq H75094.trans h1 hn
  exact ⟨n, by rw [Nat.add_comm] at h2; exact h2⟩

/-- Blank tape, state A: the first round start, after 5 steps, has the word `001`. -/
theorem start_A : steps 5 ⟨blank, blank, .A⟩ = some (Start (app [false, false, true] blank)) := by
  have h : steps 5 ⟨cons false blank, app [false, false, false] blank, .A⟩
      = some (Start (app [false, false, true] blank)) := rfl
  simpa only [app_cons, app_nil, cons_false_blank] using h

/-- Blank tape, state B: the first round start, after 13 steps, has the word `01001`. -/
theorem start_B : steps 13 ⟨blank, blank, .B⟩ = some (Start (app [false, true, false, false, true] blank)) := by
  have h : steps 13 ⟨app [false, false] blank, app [false, false, false, false, false] blank, .B⟩
      = some ⟨app [false] blank, app [false, false, true, false, false, true] blank, .D⟩ := rfl
  simpa only [Start, app_cons, app_nil, cons_false_blank] using h

/-- Blank tape, state D: this is a round start already, with the blank word. -/
theorem start_D : (⟨blank, blank, .D⟩ : Config) = Start blank := by
  simp only [Start, cons_false_blank]

/-- If every word of a set has a round that ends in the set, the machine never halts from a start in the set. -/
theorem never_halts (I : Tape → Prop) (hI : ∀ x, I x → ∃ y, I y ∧ Ev (cons true x) y) (x : Tape) (hx : I x) :
    ¬ Halts H75094.trans (Start x) := by
  refine not_halts_of_forall H75094.trans fun n => ?_
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    obtain ⟨y, hy, he⟩ := hI x hx
    obtain ⟨m, hm⟩ := round he
    rcases Nat.le_total (m + 2) n with hle | hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨c, hc⟩ := ih k (by omega) y hy
      exact ⟨c, steps_seq H75094.trans hm hc⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      rw [hk] at hm
      exact steps_le H75094.trans hm

end H75094
