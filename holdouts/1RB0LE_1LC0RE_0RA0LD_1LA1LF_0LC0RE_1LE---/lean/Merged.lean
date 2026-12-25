import Short

/-! # Every clean chain, also where an empty word makes two items merge, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

Written by `py/merged_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

`dU` and `cF` leave out two cases with an empty word.  In both the chain stays clean, but an item merges with the word
before it:
- Q is empty and P fails at its second or third increment (`ra_…`): in phase a = 1 or 2 the item becomes digits of the P (or Z)
  before it, and the unit ends there; in phase 3 it returns with Q still empty (`rt_…`);
- P is empty and the item after it fails in phase a = 2 or 3 (`rm_…`): that item becomes digits of the Q before it (at the
  first two increments of P) and the unit goes on.
Here `item` computes a unit into a chain with these cases: `u` an ordinary unit, `r` the return of `Short.lean`, `c` an
item that became digits.  `none`: not covered (the item leaves a half digit: Q empty, a = 1, b = 2, P empty, a = 2, b = 1).

An ordinary increment of Q is one visit, or two when Q is empty.  The cell left of Q is a 0 every time, so both are the same
run from there (`VA`), and one rule serves for both. -/

namespace H64715
open TM

/-- An ordinary increment of Q from the 0 on its left: in A onto Q, out in D (perhaps in C first and in A again). -/
def VA (Y Z : Tape) : Prop := ∀ L : Tape, ∃ t, steps t ⟨cons false L, Y, .A⟩ = some ⟨L, cons false Z, .D⟩

theorem va_d {Y Z : Tape} (h : Vis .A Y .D Z) : VA Y Z := fun L => h false L

theorem va_cd {Y Z : Tape} (h : IAcd Y Z) : VA Y Z := by
  intro L
  obtain ⟨W, h1, h2⟩ := h
  obtain ⟨t1, c1⟩ := h1 false L
  have s1 : steps 1 ⟨L, cons false W, .C⟩ = some ⟨cons false L, W, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false L
  exact ⟨_, steps_seq trans c1 (steps_seq trans s1 c2)⟩

/-! ## Rows for these cases (written by `py/rowgen.py`; `A→D` stands for `VA`) -/

/-- `B> 11 x`, nested visits E→C A→D E→C A→D: out in state E, leaving `01 x'`. The first two increments of a unit. -/
theorem rn_B {x x1 x2 x3 x4 : Tape} (h1 : Vis .E x .C x1) (h2 : VA x1 x2) (h3 : Vis .E x2 .C x3) (h4 : VA x3 x4) :
    Vis .B (cons true (cons true x)) .E (cons false (cons true x4)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons true x), .B⟩ = some ⟨cons false (cons false (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons false (cons a L))
  have s1 : steps 1 ⟨cons false (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons false (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 (cons false (cons a L))
  have s2 : steps 3 ⟨cons false (cons a L), cons false x2, .D⟩ = some ⟨cons false (cons true (cons a L)), x2, .E⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons true (cons a L))
  have s3 : steps 1 ⟨cons true (cons a L), cons false x3, .C⟩ = some ⟨cons false (cons true (cons a L)), x3, .A⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 (cons true (cons a L))
  have s4 : steps 2 ⟨cons true (cons a L), cons false x4, .D⟩ = some ⟨L, cons a (cons false (cons true x4)), .E⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (s4))))))))⟩
/-- `A> 01 x`, nested visits E→C A→D: out in state E, leaving `01 x'`. The third increment. -/
theorem rn_A {x x1 x2 : Tape} (h1 : Vis .E x .C x1) (h2 : VA x1 x2) :
    Vis .A (cons false (cons true x)) .E (cons false (cons true x2)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons false (cons true x), .A⟩ = some ⟨cons false (cons true (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons true (cons a L))
  have s1 : steps 1 ⟨cons true (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons true (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 (cons true (cons a L))
  have s2 : steps 2 ⟨cons true (cons a L), cons false x2, .D⟩ = some ⟨L, cons a (cons false (cons true x2)), .E⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (s2))))⟩
/-- `A> 0101 x`, nested visits E→C A→D: out in state D, leaving `0001 x'`. A digit 1 of Q that passes a carry on. -/
theorem rn_Q {x x1 x2 : Tape} (h1 : Vis .E x .C x1) (h2 : VA x1 x2) :
    Vis .A (cons false (cons true (cons false (cons true x)))) .D (cons false (cons false (cons false (cons true x2)))) := by
  intro a L
  have s0 : steps 6 ⟨cons a L, cons false (cons true (cons false (cons true x))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons true (cons false (cons true (cons a L))))
  have s1 : steps 1 ⟨cons true (cons false (cons true (cons a L))), cons false x1, .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 (cons true (cons false (cons true (cons a L))))
  have s2 : steps 4 ⟨cons true (cons false (cons true (cons a L))), cons false x2, .D⟩ = some ⟨L, cons a (cons false (cons false (cons false (cons true x2)))), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (s2))))⟩
/-- `B> 11 x`, nested visits E→C A→D E→C A→E: out in state D, leaving `00 x'`. The return in phase a = 2. -/
theorem rr_2 {x x1 x2 x3 x4 : Tape} (h1 : Vis .E x .C x1) (h2 : VA x1 x2) (h3 : Vis .E x2 .C x3) (h4 : Vis .A x3 .E x4) :
    Vis .B (cons true (cons true x)) .D (cons false (cons false x4)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons true x), .B⟩ = some ⟨cons false (cons false (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons false (cons a L))
  have s1 : steps 1 ⟨cons false (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons false (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 (cons false (cons a L))
  have s2 : steps 3 ⟨cons false (cons a L), cons false x2, .D⟩ = some ⟨cons false (cons true (cons a L)), x2, .E⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons true (cons a L))
  have s3 : steps 1 ⟨cons true (cons a L), cons false x3, .C⟩ = some ⟨cons false (cons true (cons a L)), x3, .A⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons a L))
  have s4 : steps 2 ⟨cons true (cons a L), cons false x4, .E⟩ = some ⟨L, cons a (cons false (cons false x4)), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (s4))))))))⟩
/-- `B> 1010 x`, nested visits B→D E→C A→D E→C A→D: out in state A, leaving `1011 x'`. The way out after phase a = 2. -/
theorem rb_2 {x x1 x2 x3 x4 x5 : Tape} (h1 : Vis .B x .D x1) (h2 : Vis .E x1 .C x2) (h3 : VA x2 x3) (h4 : Vis .E x3 .C x4) (h5 : VA x4 x5) :
    Vis .B (cons true (cons false (cons true (cons false x)))) .A (cons true (cons false (cons true (cons true x5)))) := by
  intro a L
  have s0 : steps 8 ⟨cons a L, cons true (cons false (cons true (cons false x))), .B⟩ = some ⟨cons true (cons false (cons true (cons false (cons a L)))), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons true (cons false (cons a L))))
  have s1 : steps 5 ⟨cons false (cons true (cons false (cons a L))), cons true x1, .D⟩ = some ⟨cons false (cons false (cons false (cons false (cons a L)))), x1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons false (cons false (cons a L))))
  have s2 : steps 1 ⟨cons false (cons false (cons false (cons a L))), cons false x2, .C⟩ = some ⟨cons false (cons false (cons false (cons false (cons a L)))), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 (cons false (cons false (cons false (cons a L))))
  have s3 : steps 3 ⟨cons false (cons false (cons false (cons a L))), cons false x3, .D⟩ = some ⟨cons false (cons true (cons false (cons false (cons a L)))), x3, .E⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons false (cons false (cons a L))))
  have s4 : steps 1 ⟨cons true (cons false (cons false (cons a L))), cons false x4, .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons a L)))), x4, .A⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 (cons true (cons false (cons false (cons a L))))
  have s5 : steps 8 ⟨cons true (cons false (cons false (cons a L))), cons false x5, .D⟩ = some ⟨L, cons a (cons true (cons false (cons true (cons true x5)))), .A⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (s5))))))))))⟩
/-- `B> 1010 x`, nested visits B→E E→C A→D E→C A→D E→C A→D: out in state A, leaving `1011 x'`. The way out after phase a = 3. -/
theorem rb_3 {x x1 x2 x3 x4 x5 x6 x7 : Tape} (h1 : Vis .B x .E x1) (h2 : Vis .E x1 .C x2) (h3 : VA x2 x3) (h4 : Vis .E x3 .C x4) (h5 : VA x4 x5) (h6 : Vis .E x5 .C x6) (h7 : VA x6 x7) :
    Vis .B (cons true (cons false (cons true (cons false x)))) .A (cons true (cons false (cons true (cons true x7)))) := by
  intro a L
  have s0 : steps 8 ⟨cons a L, cons true (cons false (cons true (cons false x))), .B⟩ = some ⟨cons true (cons false (cons true (cons false (cons a L)))), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons true (cons false (cons a L))))
  have s1 : steps 1 ⟨cons false (cons true (cons false (cons a L))), cons true x1, .E⟩ = some ⟨cons false (cons false (cons true (cons false (cons a L)))), x1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons true (cons false (cons a L))))
  have s2 : steps 1 ⟨cons false (cons true (cons false (cons a L))), cons false x2, .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons a L)))), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 (cons false (cons true (cons false (cons a L))))
  have s3 : steps 3 ⟨cons false (cons true (cons false (cons a L))), cons false x3, .D⟩ = some ⟨cons false (cons true (cons true (cons false (cons a L)))), x3, .E⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons true (cons false (cons a L))))
  have s4 : steps 1 ⟨cons true (cons true (cons false (cons a L))), cons false x4, .C⟩ = some ⟨cons false (cons true (cons true (cons false (cons a L)))), x4, .A⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 (cons true (cons true (cons false (cons a L))))
  have s5 : steps 7 ⟨cons true (cons true (cons false (cons a L))), cons false x5, .D⟩ = some ⟨cons false (cons true (cons false (cons false (cons a L)))), x5, .E⟩ := rfl
  obtain ⟨t6, c6⟩ := h6 false (cons true (cons false (cons false (cons a L))))
  have s6 : steps 1 ⟨cons true (cons false (cons false (cons a L))), cons false x6, .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons a L)))), x6, .A⟩ := rfl
  obtain ⟨t7, c7⟩ := h7 (cons true (cons false (cons false (cons a L))))
  have s7 : steps 8 ⟨cons true (cons false (cons false (cons a L))), cons false x7, .D⟩ = some ⟨L, cons a (cons true (cons false (cons true (cons true x7)))), .A⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (steps_seq trans s5 (steps_seq trans c6 (steps_seq trans s6 (steps_seq trans c7 (s7))))))))))))))⟩
/-- `A> 01 x`, nested visits E→C A→F E→A B→A: out in state C, leaving `00 x'`. Phase a = 3 with Q empty, P fails at its second increment. -/
theorem rt_2 {x x1 x2 x3 x4 : Tape} (h1 : Vis .E x .C x1) (h2 : Vis .A x1 .F x2) (h3 : Vis .E x2 .A x3) (h4 : Vis .B x3 .A x4) :
    Vis .A (cons false (cons true x)) .C (cons false (cons false x4)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons false (cons true x), .A⟩ = some ⟨cons false (cons true (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons true (cons a L))
  have s1 : steps 1 ⟨cons true (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons true (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons true (cons a L))
  have s2 : steps 3 ⟨cons true (cons a L), cons false x2, .F⟩ = some ⟨cons false (cons false (cons a L)), x2, .E⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons false (cons a L))
  have s3 : steps 1 ⟨cons false (cons a L), cons false x3, .A⟩ = some ⟨cons true (cons false (cons a L)), x3, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 true (cons false (cons a L))
  have s4 : steps 2 ⟨cons false (cons a L), cons true x4, .A⟩ = some ⟨L, cons a (cons false (cons false x4)), .C⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (s4))))))))⟩
/-- `A> 01 x`, nested visits E→C A→A B→A B→A: out in state C, leaving `00 x'`. The same at its third increment. -/
theorem rt_3 {x x1 x2 x3 x4 : Tape} (h1 : Vis .E x .C x1) (h2 : Vis .A x1 .A x2) (h3 : Vis .B x2 .A x3) (h4 : Vis .B x3 .A x4) :
    Vis .A (cons false (cons true x)) .C (cons false (cons false x4)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons false (cons true x), .A⟩ = some ⟨cons false (cons true (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons true (cons a L))
  have s1 : steps 1 ⟨cons true (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons true (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons true (cons a L))
  have s2 : steps 1 ⟨cons true (cons a L), cons false x2, .A⟩ = some ⟨cons true (cons true (cons a L)), x2, .B⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 true (cons true (cons a L))
  have s3 : steps 5 ⟨cons true (cons a L), cons true x3, .A⟩ = some ⟨cons true (cons false (cons a L)), x3, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 true (cons false (cons a L))
  have s4 : steps 2 ⟨cons false (cons a L), cons true x4, .A⟩ = some ⟨L, cons a (cons false (cons false x4)), .C⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (s4))))))))⟩
/-- `A> 0110 x`, nested visits B→E E→C A→E B→C B→D E→C A→D E→C A→D: out in state D, leaving `0001 x'`. P is empty and the next item fails in phase a = 2, at the increment 2 of P. -/
theorem rm_22 {x x1 x2 x3 x4 x5 x6 x7 x8 x9 : Tape} (h1 : Vis .B x .E x1) (h2 : Vis .E x1 .C x2) (h3 : Vis .A x2 .E x3) (h4 : Vis .B x3 .C x4) (h5 : Vis .B x4 .D x5) (h6 : Vis .E x5 .C x6) (h7 : VA x6 x7) (h8 : Vis .E x7 .C x8) (h9 : VA x8 x9) :
    Vis .A (cons false (cons true (cons true (cons false x)))) .D (cons false (cons false (cons false (cons true x9)))) := by
  intro a L
  have s0 : steps 6 ⟨cons a L, cons false (cons true (cons true (cons false x))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons false (cons true (cons a L))))
  have s1 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons true x1, .E⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons false (cons true (cons a L))))
  have s2 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons false x2, .C⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons false (cons false (cons true (cons a L))))
  have s3 : steps 3 ⟨cons false (cons false (cons true (cons a L))), cons false x3, .E⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x3, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 true (cons false (cons false (cons true (cons a L))))
  have s4 : steps 7 ⟨cons false (cons false (cons true (cons a L))), cons true x4, .C⟩ = some ⟨cons true (cons false (cons true (cons true (cons a L)))), x4, .B⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 true (cons false (cons true (cons true (cons a L))))
  have s5 : steps 5 ⟨cons false (cons true (cons true (cons a L))), cons true x5, .D⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x5, .E⟩ := rfl
  obtain ⟨t6, c6⟩ := h6 false (cons false (cons false (cons true (cons a L))))
  have s6 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons false x6, .C⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x6, .A⟩ := rfl
  obtain ⟨t7, c7⟩ := h7 (cons false (cons false (cons true (cons a L))))
  have s7 : steps 3 ⟨cons false (cons false (cons true (cons a L))), cons false x7, .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x7, .E⟩ := rfl
  obtain ⟨t8, c8⟩ := h8 false (cons true (cons false (cons true (cons a L))))
  have s8 : steps 1 ⟨cons true (cons false (cons true (cons a L))), cons false x8, .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x8, .A⟩ := rfl
  obtain ⟨t9, c9⟩ := h9 (cons true (cons false (cons true (cons a L))))
  have s9 : steps 4 ⟨cons true (cons false (cons true (cons a L))), cons false x9, .D⟩ = some ⟨L, cons a (cons false (cons false (cons false (cons true x9)))), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (steps_seq trans s5 (steps_seq trans c6 (steps_seq trans s6 (steps_seq trans c7 (steps_seq trans s7 (steps_seq trans c8 (steps_seq trans s8 (steps_seq trans c9 (s9))))))))))))))))))⟩
/-- `A> 0110 x`, nested visits B→E E→C A→E B→C B→E E→C A→E B→C B→D E→C A→D E→C A→D: out in state A, leaving `1011 x'`. P is empty and the next item fails in phase a = 2, at the increment 3 of P. -/
theorem rm_23 {x x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Tape} (h1 : Vis .B x .E x1) (h2 : Vis .E x1 .C x2) (h3 : Vis .A x2 .E x3) (h4 : Vis .B x3 .C x4) (h5 : Vis .B x4 .E x5) (h6 : Vis .E x5 .C x6) (h7 : Vis .A x6 .E x7) (h8 : Vis .B x7 .C x8) (h9 : Vis .B x8 .D x9) (h10 : Vis .E x9 .C x10) (h11 : VA x10 x11) (h12 : Vis .E x11 .C x12) (h13 : VA x12 x13) :
    Vis .A (cons false (cons true (cons true (cons false x)))) .A (cons true (cons false (cons true (cons true x13)))) := by
  intro a L
  have s0 : steps 6 ⟨cons a L, cons false (cons true (cons true (cons false x))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons false (cons true (cons a L))))
  have s1 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons true x1, .E⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons false (cons true (cons a L))))
  have s2 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons false x2, .C⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons false (cons false (cons true (cons a L))))
  have s3 : steps 3 ⟨cons false (cons false (cons true (cons a L))), cons false x3, .E⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x3, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 true (cons false (cons false (cons true (cons a L))))
  have s4 : steps 7 ⟨cons false (cons false (cons true (cons a L))), cons true x4, .C⟩ = some ⟨cons true (cons false (cons true (cons true (cons a L)))), x4, .B⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 true (cons false (cons true (cons true (cons a L))))
  have s5 : steps 1 ⟨cons false (cons true (cons true (cons a L))), cons true x5, .E⟩ = some ⟨cons false (cons false (cons true (cons true (cons a L)))), x5, .E⟩ := rfl
  obtain ⟨t6, c6⟩ := h6 false (cons false (cons true (cons true (cons a L))))
  have s6 : steps 1 ⟨cons false (cons true (cons true (cons a L))), cons false x6, .C⟩ = some ⟨cons false (cons false (cons true (cons true (cons a L)))), x6, .A⟩ := rfl
  obtain ⟨t7, c7⟩ := h7 false (cons false (cons true (cons true (cons a L))))
  have s7 : steps 3 ⟨cons false (cons true (cons true (cons a L))), cons false x7, .E⟩ = some ⟨cons true (cons false (cons true (cons true (cons a L)))), x7, .B⟩ := rfl
  obtain ⟨t8, c8⟩ := h8 true (cons false (cons true (cons true (cons a L))))
  have s8 : steps 11 ⟨cons false (cons true (cons true (cons a L))), cons true x8, .C⟩ = some ⟨cons true (cons false (cons true (cons false (cons a L)))), x8, .B⟩ := rfl
  obtain ⟨t9, c9⟩ := h9 true (cons false (cons true (cons false (cons a L))))
  have s9 : steps 5 ⟨cons false (cons true (cons false (cons a L))), cons true x9, .D⟩ = some ⟨cons false (cons false (cons false (cons false (cons a L)))), x9, .E⟩ := rfl
  obtain ⟨t10, c10⟩ := h10 false (cons false (cons false (cons false (cons a L))))
  have s10 : steps 1 ⟨cons false (cons false (cons false (cons a L))), cons false x10, .C⟩ = some ⟨cons false (cons false (cons false (cons false (cons a L)))), x10, .A⟩ := rfl
  obtain ⟨t11, c11⟩ := h11 (cons false (cons false (cons false (cons a L))))
  have s11 : steps 3 ⟨cons false (cons false (cons false (cons a L))), cons false x11, .D⟩ = some ⟨cons false (cons true (cons false (cons false (cons a L)))), x11, .E⟩ := rfl
  obtain ⟨t12, c12⟩ := h12 false (cons true (cons false (cons false (cons a L))))
  have s12 : steps 1 ⟨cons true (cons false (cons false (cons a L))), cons false x12, .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons a L)))), x12, .A⟩ := rfl
  obtain ⟨t13, c13⟩ := h13 (cons true (cons false (cons false (cons a L))))
  have s13 : steps 8 ⟨cons true (cons false (cons false (cons a L))), cons false x13, .D⟩ = some ⟨L, cons a (cons true (cons false (cons true (cons true x13)))), .A⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (steps_seq trans s5 (steps_seq trans c6 (steps_seq trans s6 (steps_seq trans c7 (steps_seq trans s7 (steps_seq trans c8 (steps_seq trans s8 (steps_seq trans c9 (steps_seq trans s9 (steps_seq trans c10 (steps_seq trans s10 (steps_seq trans c11 (steps_seq trans s11 (steps_seq trans c12 (steps_seq trans s12 (steps_seq trans c13 (s13))))))))))))))))))))))))))⟩
/-- `A> 0110 x`, nested visits B→E E→C A→D E→C A→D: out in state D, leaving `0001 x'`. P is empty and the next item fails in phase a = 3, at the increment 1 of P. -/
theorem rm_31 {x x1 x2 x3 x4 x5 : Tape} (h1 : Vis .B x .E x1) (h2 : Vis .E x1 .C x2) (h3 : VA x2 x3) (h4 : Vis .E x3 .C x4) (h5 : VA x4 x5) :
    Vis .A (cons false (cons true (cons true (cons false x)))) .D (cons false (cons false (cons false (cons true x5)))) := by
  intro a L
  have s0 : steps 6 ⟨cons a L, cons false (cons true (cons true (cons false x))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons false (cons true (cons a L))))
  have s1 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons true x1, .E⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons false (cons true (cons a L))))
  have s2 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons false x2, .C⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 (cons false (cons false (cons true (cons a L))))
  have s3 : steps 3 ⟨cons false (cons false (cons true (cons a L))), cons false x3, .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x3, .E⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons false (cons true (cons a L))))
  have s4 : steps 1 ⟨cons true (cons false (cons true (cons a L))), cons false x4, .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x4, .A⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 (cons true (cons false (cons true (cons a L))))
  have s5 : steps 4 ⟨cons true (cons false (cons true (cons a L))), cons false x5, .D⟩ = some ⟨L, cons a (cons false (cons false (cons false (cons true x5)))), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (s5))))))))))⟩
/-- `A> 0110 x`, nested visits B→E E→C A→E B→C B→E E→C A→D E→C A→D E→C A→D: out in state D, leaving `0001 x'`. P is empty and the next item fails in phase a = 3, at the increment 2 of P. -/
theorem rm_32 {x x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Tape} (h1 : Vis .B x .E x1) (h2 : Vis .E x1 .C x2) (h3 : Vis .A x2 .E x3) (h4 : Vis .B x3 .C x4) (h5 : Vis .B x4 .E x5) (h6 : Vis .E x5 .C x6) (h7 : VA x6 x7) (h8 : Vis .E x7 .C x8) (h9 : VA x8 x9) (h10 : Vis .E x9 .C x10) (h11 : VA x10 x11) :
    Vis .A (cons false (cons true (cons true (cons false x)))) .D (cons false (cons false (cons false (cons true x11)))) := by
  intro a L
  have s0 : steps 6 ⟨cons a L, cons false (cons true (cons true (cons false x))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons false (cons true (cons a L))))
  have s1 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons true x1, .E⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons false (cons true (cons a L))))
  have s2 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons false x2, .C⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons false (cons false (cons true (cons a L))))
  have s3 : steps 3 ⟨cons false (cons false (cons true (cons a L))), cons false x3, .E⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x3, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 true (cons false (cons false (cons true (cons a L))))
  have s4 : steps 7 ⟨cons false (cons false (cons true (cons a L))), cons true x4, .C⟩ = some ⟨cons true (cons false (cons true (cons true (cons a L)))), x4, .B⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 true (cons false (cons true (cons true (cons a L))))
  have s5 : steps 1 ⟨cons false (cons true (cons true (cons a L))), cons true x5, .E⟩ = some ⟨cons false (cons false (cons true (cons true (cons a L)))), x5, .E⟩ := rfl
  obtain ⟨t6, c6⟩ := h6 false (cons false (cons true (cons true (cons a L))))
  have s6 : steps 1 ⟨cons false (cons true (cons true (cons a L))), cons false x6, .C⟩ = some ⟨cons false (cons false (cons true (cons true (cons a L)))), x6, .A⟩ := rfl
  obtain ⟨t7, c7⟩ := h7 (cons false (cons true (cons true (cons a L))))
  have s7 : steps 3 ⟨cons false (cons true (cons true (cons a L))), cons false x7, .D⟩ = some ⟨cons false (cons true (cons true (cons true (cons a L)))), x7, .E⟩ := rfl
  obtain ⟨t8, c8⟩ := h8 false (cons true (cons true (cons true (cons a L))))
  have s8 : steps 1 ⟨cons true (cons true (cons true (cons a L))), cons false x8, .C⟩ = some ⟨cons false (cons true (cons true (cons true (cons a L)))), x8, .A⟩ := rfl
  obtain ⟨t9, c9⟩ := h9 (cons true (cons true (cons true (cons a L))))
  have s9 : steps 7 ⟨cons true (cons true (cons true (cons a L))), cons false x9, .D⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x9, .E⟩ := rfl
  obtain ⟨t10, c10⟩ := h10 false (cons true (cons false (cons true (cons a L))))
  have s10 : steps 1 ⟨cons true (cons false (cons true (cons a L))), cons false x10, .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x10, .A⟩ := rfl
  obtain ⟨t11, c11⟩ := h11 (cons true (cons false (cons true (cons a L))))
  have s11 : steps 4 ⟨cons true (cons false (cons true (cons a L))), cons false x11, .D⟩ = some ⟨L, cons a (cons false (cons false (cons false (cons true x11)))), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (steps_seq trans s5 (steps_seq trans c6 (steps_seq trans s6 (steps_seq trans c7 (steps_seq trans s7 (steps_seq trans c8 (steps_seq trans s8 (steps_seq trans c9 (steps_seq trans s9 (steps_seq trans c10 (steps_seq trans s10 (steps_seq trans c11 (s11))))))))))))))))))))))⟩
/-- `A> 0110 x`, nested visits B→E E→C A→E B→C B→E E→C A→E B→C B→E E→C A→D E→C A→D E→C A→D: out in state A, leaving `1011 x'`. P is empty and the next item fails in phase a = 3, at the increment 3 of P. -/
theorem rm_33 {x x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Tape} (h1 : Vis .B x .E x1) (h2 : Vis .E x1 .C x2) (h3 : Vis .A x2 .E x3) (h4 : Vis .B x3 .C x4) (h5 : Vis .B x4 .E x5) (h6 : Vis .E x5 .C x6) (h7 : Vis .A x6 .E x7) (h8 : Vis .B x7 .C x8) (h9 : Vis .B x8 .E x9) (h10 : Vis .E x9 .C x10) (h11 : VA x10 x11) (h12 : Vis .E x11 .C x12) (h13 : VA x12 x13) (h14 : Vis .E x13 .C x14) (h15 : VA x14 x15) :
    Vis .A (cons false (cons true (cons true (cons false x)))) .A (cons true (cons false (cons true (cons true x15)))) := by
  intro a L
  have s0 : steps 6 ⟨cons a L, cons false (cons true (cons true (cons false x))), .A⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons false (cons true (cons a L))))
  have s1 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons true x1, .E⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons false (cons true (cons a L))))
  have s2 : steps 1 ⟨cons false (cons false (cons true (cons a L))), cons false x2, .C⟩ = some ⟨cons false (cons false (cons false (cons true (cons a L)))), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons false (cons false (cons true (cons a L))))
  have s3 : steps 3 ⟨cons false (cons false (cons true (cons a L))), cons false x3, .E⟩ = some ⟨cons true (cons false (cons false (cons true (cons a L)))), x3, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 true (cons false (cons false (cons true (cons a L))))
  have s4 : steps 7 ⟨cons false (cons false (cons true (cons a L))), cons true x4, .C⟩ = some ⟨cons true (cons false (cons true (cons true (cons a L)))), x4, .B⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 true (cons false (cons true (cons true (cons a L))))
  have s5 : steps 1 ⟨cons false (cons true (cons true (cons a L))), cons true x5, .E⟩ = some ⟨cons false (cons false (cons true (cons true (cons a L)))), x5, .E⟩ := rfl
  obtain ⟨t6, c6⟩ := h6 false (cons false (cons true (cons true (cons a L))))
  have s6 : steps 1 ⟨cons false (cons true (cons true (cons a L))), cons false x6, .C⟩ = some ⟨cons false (cons false (cons true (cons true (cons a L)))), x6, .A⟩ := rfl
  obtain ⟨t7, c7⟩ := h7 false (cons false (cons true (cons true (cons a L))))
  have s7 : steps 3 ⟨cons false (cons true (cons true (cons a L))), cons false x7, .E⟩ = some ⟨cons true (cons false (cons true (cons true (cons a L)))), x7, .B⟩ := rfl
  obtain ⟨t8, c8⟩ := h8 true (cons false (cons true (cons true (cons a L))))
  have s8 : steps 11 ⟨cons false (cons true (cons true (cons a L))), cons true x8, .C⟩ = some ⟨cons true (cons false (cons true (cons false (cons a L)))), x8, .B⟩ := rfl
  obtain ⟨t9, c9⟩ := h9 true (cons false (cons true (cons false (cons a L))))
  have s9 : steps 1 ⟨cons false (cons true (cons false (cons a L))), cons true x9, .E⟩ = some ⟨cons false (cons false (cons true (cons false (cons a L)))), x9, .E⟩ := rfl
  obtain ⟨t10, c10⟩ := h10 false (cons false (cons true (cons false (cons a L))))
  have s10 : steps 1 ⟨cons false (cons true (cons false (cons a L))), cons false x10, .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons a L)))), x10, .A⟩ := rfl
  obtain ⟨t11, c11⟩ := h11 (cons false (cons true (cons false (cons a L))))
  have s11 : steps 3 ⟨cons false (cons true (cons false (cons a L))), cons false x11, .D⟩ = some ⟨cons false (cons true (cons true (cons false (cons a L)))), x11, .E⟩ := rfl
  obtain ⟨t12, c12⟩ := h12 false (cons true (cons true (cons false (cons a L))))
  have s12 : steps 1 ⟨cons true (cons true (cons false (cons a L))), cons false x12, .C⟩ = some ⟨cons false (cons true (cons true (cons false (cons a L)))), x12, .A⟩ := rfl
  obtain ⟨t13, c13⟩ := h13 (cons true (cons true (cons false (cons a L))))
  have s13 : steps 7 ⟨cons true (cons true (cons false (cons a L))), cons false x13, .D⟩ = some ⟨cons false (cons true (cons false (cons false (cons a L)))), x13, .E⟩ := rfl
  obtain ⟨t14, c14⟩ := h14 false (cons true (cons false (cons false (cons a L))))
  have s14 : steps 1 ⟨cons true (cons false (cons false (cons a L))), cons false x14, .C⟩ = some ⟨cons false (cons true (cons false (cons false (cons a L)))), x14, .A⟩ := rfl
  obtain ⟨t15, c15⟩ := h15 (cons true (cons false (cons false (cons a L))))
  have s15 : steps 8 ⟨cons true (cons false (cons false (cons a L))), cons false x15, .D⟩ = some ⟨L, cons a (cons true (cons false (cons true (cons true x15)))), .A⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (steps_seq trans s5 (steps_seq trans c6 (steps_seq trans s6 (steps_seq trans c7 (steps_seq trans s7 (steps_seq trans c8 (steps_seq trans s8 (steps_seq trans c9 (steps_seq trans s9 (steps_seq trans c10 (steps_seq trans s10 (steps_seq trans c11 (steps_seq trans s11 (steps_seq trans c12 (steps_seq trans s12 (steps_seq trans c13 (steps_seq trans s13 (steps_seq trans c14 (steps_seq trans s14 (steps_seq trans c15 (s15))))))))))))))))))))))))))))))⟩
/-- `B> 11 x`, nested visits E→C A→A B→A: out in state C, leaving `00 x'`. Q is empty, phase a = 1, and P fails at its increment 3. -/
theorem ra_13 {x x1 x2 x3 : Tape} (h1 : Vis .E x .C x1) (h2 : Vis .A x1 .A x2) (h3 : Vis .B x2 .A x3) :
    Vis .B (cons true (cons true x)) .C (cons false (cons false x3)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons true x), .B⟩ = some ⟨cons false (cons false (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons false (cons a L))
  have s1 : steps 1 ⟨cons false (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons false (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons a L))
  have s2 : steps 1 ⟨cons false (cons a L), cons false x2, .A⟩ = some ⟨cons true (cons false (cons a L)), x2, .B⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 true (cons false (cons a L))
  have s3 : steps 2 ⟨cons false (cons a L), cons true x3, .A⟩ = some ⟨L, cons a (cons false (cons false x3)), .C⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (s3))))))⟩
/-- `B> 11 x`, nested visits E→C A→D E→C A→F E→A B→A: out in state C, leaving `00 x'`. Q is empty, phase a = 2, and P fails at its increment 2. -/
theorem ra_22 {x x1 x2 x3 x4 x5 x6 : Tape} (h1 : Vis .E x .C x1) (h2 : VA x1 x2) (h3 : Vis .E x2 .C x3) (h4 : Vis .A x3 .F x4) (h5 : Vis .E x4 .A x5) (h6 : Vis .B x5 .A x6) :
    Vis .B (cons true (cons true x)) .C (cons false (cons false x6)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons true x), .B⟩ = some ⟨cons false (cons false (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons false (cons a L))
  have s1 : steps 1 ⟨cons false (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons false (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 (cons false (cons a L))
  have s2 : steps 3 ⟨cons false (cons a L), cons false x2, .D⟩ = some ⟨cons false (cons true (cons a L)), x2, .E⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons true (cons a L))
  have s3 : steps 1 ⟨cons true (cons a L), cons false x3, .C⟩ = some ⟨cons false (cons true (cons a L)), x3, .A⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons a L))
  have s4 : steps 3 ⟨cons true (cons a L), cons false x4, .F⟩ = some ⟨cons false (cons false (cons a L)), x4, .E⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 false (cons false (cons a L))
  have s5 : steps 1 ⟨cons false (cons a L), cons false x5, .A⟩ = some ⟨cons true (cons false (cons a L)), x5, .B⟩ := rfl
  obtain ⟨t6, c6⟩ := h6 true (cons false (cons a L))
  have s6 : steps 2 ⟨cons false (cons a L), cons true x6, .A⟩ = some ⟨L, cons a (cons false (cons false x6)), .C⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (steps_seq trans s5 (steps_seq trans c6 (s6))))))))))))⟩
/-- `B> 11 x`, nested visits E→C A→D E→C A→A B→A B→A: out in state C, leaving `00 x'`. Q is empty, phase a = 2, and P fails at its increment 3. -/
theorem ra_23 {x x1 x2 x3 x4 x5 x6 : Tape} (h1 : Vis .E x .C x1) (h2 : VA x1 x2) (h3 : Vis .E x2 .C x3) (h4 : Vis .A x3 .A x4) (h5 : Vis .B x4 .A x5) (h6 : Vis .B x5 .A x6) :
    Vis .B (cons true (cons true x)) .C (cons false (cons false x6)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons true x), .B⟩ = some ⟨cons false (cons false (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons false (cons a L))
  have s1 : steps 1 ⟨cons false (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons false (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 (cons false (cons a L))
  have s2 : steps 3 ⟨cons false (cons a L), cons false x2, .D⟩ = some ⟨cons false (cons true (cons a L)), x2, .E⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons true (cons a L))
  have s3 : steps 1 ⟨cons true (cons a L), cons false x3, .C⟩ = some ⟨cons false (cons true (cons a L)), x3, .A⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons a L))
  have s4 : steps 1 ⟨cons true (cons a L), cons false x4, .A⟩ = some ⟨cons true (cons true (cons a L)), x4, .B⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 true (cons true (cons a L))
  have s5 : steps 5 ⟨cons true (cons a L), cons true x5, .A⟩ = some ⟨cons true (cons false (cons a L)), x5, .B⟩ := rfl
  obtain ⟨t6, c6⟩ := h6 true (cons false (cons a L))
  have s6 : steps 2 ⟨cons false (cons a L), cons true x6, .A⟩ = some ⟨L, cons a (cons false (cons false x6)), .C⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (steps_seq trans s5 (steps_seq trans c6 (s6))))))))))))⟩
/-! ## The functions -/

/-- What a unit into a chain does. -/
inductive Res where
  | u (i : Item) (t : List Item)
  | r (a : Nat) (i : Item) (t : List Item)
  | c (d : Bool) (p : List Bool) (t : List Item)

/-- A visit in A of `01 P T`: ordinary (n; `q`: the digits that the item after an empty P became), or the carry left the chain
at the increment 1, 2, 3 of P (e, f, a). -/
inductive PV where
  | n (q p : List Bool) (t : List Item)
  | e (p : List Bool) (t : List Item)
  | f (p : List Bool) (t : List Item)
  | a (p : List Bool) (t : List Item)

/-- An increment of Q: ordinary (n), or the carry left the chain (e), or it did and Q is empty (f, a). -/
inductive QV where
  | n (q p : List Bool) (t : List Item)
  | e (q p : List Bool) (t : List Item)
  | f (p : List Bool) (t : List Item)
  | a (p : List Bool) (t : List Item)

/-- What an item knows of the chain after it: a unit into it, and an ordinary increment of the first Q. -/
structure Lev where
  S : Item → List Item → Option Res
  Q : List Bool → List Bool → List Item → Option (List Bool × List Bool × List Item)

section
variable (L : Lev)

/-- One increment of P. -/
def inc (p : List Bool) (t : List Item) : Option (List Bool × List Item) :=
  match (incB p).2, t with
  | false, _ => some ((incB p).1, t)
  | true, [] => none
  | true, i :: t => match L.S i t with
    | some (.u j s) => some ((incB p).1, j :: s)
    | some (.c d w s) => some ((incB p).1 ++ d :: w, s)
    | _ => none

def incs : Nat → List Bool × List Item → Option (List Bool × List Item)
  | 0, x => some x
  | n + 1, x => match inc L x.1 x.2 with
    | none => none
    | some y => incs n y

/-- `n` ordinary increments of Q. -/
def ords : Nat → List Bool × List Bool × List Item → Option (List Bool × List Bool × List Item)
  | 0, x => some x
  | n + 1, x => match L.Q x.1 x.2.1 x.2.2 with
    | none => none
    | some y => ords n y

/-- A carry that leaves the end of the chain, as `TS` describes it. -/
def ret : List Item → Option (Nat × List Bool × List Item)
  | [] => some (1, [true], [])
  | i :: t => match L.S i t with
    | some (.r 1 j s) => some (2, [false], j :: s)
    | some (.r 2 j s) => (ords L 2 (j.1, j.2, s)).map (fun y => (0, [], (y.1, y.2.1) :: y.2.2))
    | some (.r 3 j s) => (ords L 2 (j.1, j.2, s)).map (fun y => (0, [], (y.1, y.2.1) :: y.2.2))
    | _ => none

/-- An empty P before an item that fails in phase a, at the increment b of P. -/
def mrg (b : Nat) (p : List Bool) (t : List Item) : Option PV :=
  match p, t with
  | [], i :: t => match b, L.S i t with
    | 2, some (.r 2 j s) => (ords L 2 (j.1, j.2, s)).map (fun y => .n (false :: y.1) y.2.1 y.2.2)
    | 3, some (.r 2 j s) => (ords L 2 (j.1, j.2, s)).map (fun y => .a [] ((y.1, y.2.1) :: y.2.2))
    | 1, some (.r 3 j s) => (ords L 1 (j.1, j.2, s)).map (fun y => .n (false :: y.1) y.2.1 y.2.2)
    | 2, some (.r 3 j s) => (ords L 2 (j.1, j.2, s)).map (fun y => .n (false :: y.1) y.2.1 y.2.2)
    | 3, some (.r 3 j s) => (ords L 2 (j.1, j.2, s)).map (fun y => .a [] ((y.1, y.2.1) :: y.2.2))
    | _, _ => none
  | _, _ => none

/-- A visit in A of `01 P T`. -/
def pI (p : List Bool) (t : List Item) : Option PV :=
  match pF (ret L) 0 p t with
  | some (p', s) => some (.e p'.tail s)
  | none => match mrg L 1 p t with
  | some v => some v
  | none => match inc L p t with
  | none => none
  | some (p1, t1) => match pF (ret L) 1 p1 t1 with
  | some (p', s) => some (.f p' s)
  | none => match mrg L 2 p1 t1 with
  | some v => some v
  | none => match inc L p1 t1 with
  | none => none
  | some (p2, t2) => match pF (ret L) 1 p2 t2 with
  | some (p', s) => some (.a p' s)
  | none => match mrg L 3 p2 t2 with
  | some v => some v
  | none => (inc L p2 t2).map (fun x => .n [] x.1 x.2)

/-- An increment of Q. -/
def qI (q p : List Bool) (t : List Item) : Option QV :=
  match (incB q).2 with
  | false => some (.n (incB q).1 p t)
  | true => match pI L p t with
    | none => none
    | some (.e p' s) => some (.e (incB q).1 p' s)
    | some (.n u p' s) => some (.n ((incB q).1 ++ u) p' s)
    | some (.f p' s) => match q with
      | [] => some (.f p' s)
      | _ :: w => (incs L 2 (p', s)).map (fun x => .e (incB w).1 x.1 x.2)
    | some (.a p' s) => match q with
      | [] => some (.a p' s)
      | _ :: w => (incs L 2 (p', s)).map (fun x => .e (incB w).1 x.1 x.2)

/-- A unit into the item `i` before the tail `t`: three increments of Q, or fewer. -/
def itemF (i : Item) (t : List Item) : Option Res :=
  match qI L i.1 i.2 t with
  | some (.e q p s) => some (.r 1 (q, p) s)
  | some (.a p s) => (incs L 1 (p, s)).map (fun x => .c false x.1 x.2)
  | some (.n q1 p1 t1) => match qI L q1 p1 t1 with
    | some (.e q p s) => some (.r 2 (false :: q, p) s)
    | some (.f p s) => (incs L 2 (p, s)).map (fun x => .c false x.1 x.2)
    | some (.a p s) => (incs L 2 (p, s)).map (fun x => .c false x.1 x.2)
    | some (.n q2 p2 t2) => match qI L q2 p2 t2 with
      | some (.e q p s) => some (.r 3 (false :: q, p) s)
      | some (.f p s) => (incs L 2 (p, s)).map (fun x => .r 3 ([], x.1) x.2)
      | some (.a p s) => (incs L 2 (p, s)).map (fun x => .r 3 ([], x.1) x.2)
      | some (.n q p s) => some (.u (q, p) s)
      | none => none
    | _ => none
  | _ => none

/-- An increment of Q that is ordinary. -/
def ordF (q p : List Bool) (t : List Item) : Option (List Bool × List Bool × List Item) :=
  match qI L q p t with
  | some (.n q p s) => some (q, p, s)
  | _ => none

end

def lev : Nat → Lev
  | 0 => ⟨fun _ _ => none, fun _ _ _ => none⟩
  | n + 1 => ⟨itemF (lev n), ordF (lev n)⟩

/-- **A unit into a clean chain** (`n` bounds the recursion). -/
def item (n : Nat) : Item → List Item → Option Res := (lev n).S

/-! ## What they say about the tape -/

/-- The chain after a P, blank tape after it. -/
def chT : List Item → Tape
  | [] => blank
  | i :: t => cons true (cons false (cons true (cons true (enc qd i.1 (cons false (cons true (enc pd i.2 (chT t))))))))

/-- The chain from its first `11` on. -/
def dT (i : Item) (t : List Item) : Tape := cons true (cons true (QT chT i.1 i.2 t))

/-- The return through an item in phase a, from the tape `D` behind its left `10`; `Y` is the new item from its Q on. -/
def RS (D : Tape) (a : Nat) (Y : Tape) : Prop :=
  match a with
  | 1 => Vis .B D .A (app [true, false, true, true] Y)
  | 2 => Vis .B D .D Y
  | 3 => ∃ W, Vis .B D .E (cons false (cons true W)) ∧ VA (cons false (cons true W)) Y
  | _ => False

def SpS (D : Tape) : Res → Prop
  | .u i t => UD D (dT i t)
  | .r a i t => RS D a (QT chT i.1 i.2 t)
  | .c d p t => Vis .B D .C (cons d (cons false (enc pd p (chT t))))

def SpP (Y : Tape) : PV → Prop
  | .n q p t => VA Y (QT chT q p t)
  | .e p t => Vis .A Y .E (cons false (cons true (cons false (cons true (enc pd p (chT t))))))
  | .f p t => Vis .A Y .F (enc pd p (chT t))
  | .a p t => Vis .A Y .A (enc pd p (chT t))

def SpQ (q : List Bool) (Y : Tape) : QV → Prop
  | .n q' p t => VA Y (QT chT q' p t)
  | .e q' p t => Vis .A Y .E (cons false (cons true (QT chT q' p t)))
  | .f p t => q = [] ∧ Vis .A Y .F (enc pd p (chT t))
  | .a p t => q = [] ∧ Vis .A Y .A (enc pd p (chT t))

structure Snd (L : Lev) : Prop where
  S : ∀ i t r, L.S i t = some r → SpS (dT i t) r
  Q : ∀ q p t y, L.Q q p t = some y → VA (QT chT q p t) (QT chT y.1 y.2.1 y.2.2)

section
variable {L : Lev} (H : Snd L)
include H

theorem inc_sound {p : List Bool} {t : List Item} {y : List Bool × List Item} (h : inc L p t = some y) :
    PS (enc pd p (chT t)) (enc pd y.1 (chT y.2)) ∧
    (y.1 = [] → p = [] ∧ ∃ i s j r, t = i :: s ∧ y.2 = j :: r ∧ UD (dT i s) (dT j r)) := by
  have wl := incB_length p
  unfold inc at h
  cases hc : (incB p).2 with
  | false =>
    simp only [hc, Option.some.injEq] at h
    subst h
    refine ⟨p_inc p (fun e => by rw [hc] at e; cases e) (fun _ => rfl), fun e => ?_⟩
    rw [show (incB p).1 = [] from e] at wl
    have : p = [] := List.length_eq_zero_iff.mp wl.symm
    subst this; cases hc
  | true =>
    cases t with
    | nil => simp [hc] at h
    | cons i t =>
      cases hs : L.S i t with
      | none => simp [hc, hs] at h
      | some v =>
        have sp := H.S i t v hs
        cases v with
        | r a j s => simp [hc, hs] at h
        | u j s =>
          simp only [hc, hs, Option.some.injEq] at h
          subst h
          refine ⟨p_inc p (fun _ => a_ps sp) (fun e => by rw [hc] at e; cases e), fun e => ?_⟩
          rw [show (incB p).1 = [] from e] at wl
          exact ⟨List.length_eq_zero_iff.mp wl.symm, i, t, j, s, rfl, rfl, sp⟩
        | c d w s =>
          simp only [hc, hs, Option.some.injEq] at h
          subst h
          refine ⟨?_, fun e => by simp at e⟩
          have sp' : Vis .B (dT i t) .C (cons d (cons false (enc pd w (chT s)))) := sp
          show PS _ (enc pd ((incB p).1 ++ d :: w) (chT s))
          rw [enc_append]
          refine p_inc p (fun _ => ?_) (fun e => by rw [hc] at e; cases e)
          cases d
          · exact ⟨v_E_10_Bc sp', v_B_10_Bc sp'⟩
          · exact ⟨v_E_10_Bc sp', v_B_10_Bc sp'⟩

theorem incs1 {x y : List Bool × List Item} (h : incs L 1 x = some y) : PS (enc pd x.1 (chT x.2)) (enc pd y.1 (chT y.2)) := by
  unfold incs at h
  cases i1 : inc L x.1 x.2 with
  | none => simp [i1] at h
  | some z =>
    simp only [i1, incs, Option.some.injEq] at h
    subst h; exact (inc_sound H i1).1

theorem incs2 {x y : List Bool × List Item} (h : incs L 2 x = some y) :
    ∃ Z, PS (enc pd x.1 (chT x.2)) Z ∧ PS Z (enc pd y.1 (chT y.2)) := by
  unfold incs at h
  cases i1 : inc L x.1 x.2 with
  | none => simp [i1] at h
  | some z =>
    simp only [i1] at h
    exact ⟨_, (inc_sound H i1).1, incs1 H h⟩

theorem ords1 {x y : List Bool × List Bool × List Item} (h : ords L 1 x = some y) :
    VA (QT chT x.1 x.2.1 x.2.2) (QT chT y.1 y.2.1 y.2.2) := by
  unfold ords at h
  cases i1 : L.Q x.1 x.2.1 x.2.2 with
  | none => simp [i1] at h
  | some z =>
    simp only [i1, ords, Option.some.injEq] at h
    subst h; exact H.Q _ _ _ _ i1

theorem ords2 {x y : List Bool × List Bool × List Item} (h : ords L 2 x = some y) :
    ∃ z : List Bool × List Bool × List Item, VA (QT chT x.1 x.2.1 x.2.2) (QT chT z.1 z.2.1 z.2.2) ∧
      VA (QT chT z.1 z.2.1 z.2.2) (QT chT y.1 y.2.1 y.2.2) := by
  unfold ords at h
  cases i1 : L.Q x.1 x.2.1 x.2.2 with
  | none => simp [i1] at h
  | some z =>
    simp only [i1] at h
    exact ⟨z, H.Q _ _ _ _ i1, ords1 H h⟩

theorem ret_ts : TS chT (ret L) := by
  intro s o w r h
  cases s with
  | nil =>
    cases h
    have b0 : cons false (cons false blank) = blank := by rw [cons_false_blank, cons_false_blank]
    refine ⟨⟨_, last_top, rfl⟩, fun _ => ⟨blank, ?_, rfl⟩, fun h => by omega⟩
    have h1 : Vis .E (cons false (cons false blank)) .C (cons false (cons false blank)) := v_E_00_none
    show Vis .E blank _ _
    rw [b0] at h1 ⊢; exact h1
  | cons i t =>
    unfold ret at h
    cases hs : L.S i t with
    | none => simp [hs] at h
    | some v =>
      have sp := H.S i t v hs
      simp only [hs] at h
      split at h
      · rename_i j s e
        cases e
        cases h
        have g : Vis .B _ .A _ := sp
        exact ⟨⟨_, nb_a1 g, rfl⟩, fun _ => ⟨_, v_E_10_Ba g, rfl⟩, fun _ => ⟨_, v_B_10_Ba g, rfl⟩⟩
      · rename_i j s e
        cases e
        cases hy : ords L 2 (j.1, j.2, s) with
        | none => simp [hy] at h
        | some y =>
          simp only [hy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨z, z1, z2⟩ := ords2 H hy
          exact ⟨⟨_, rb_2 (sp : Vis .B _ .D _) (q_bounce _ _) z1 (q_bounce _ _) z2, rfl⟩, fun h => by omega, fun h => by omega⟩
      · rename_i j s e
        cases e
        cases hy : ords L 2 (j.1, j.2, s) with
        | none => simp [hy] at h
        | some y =>
          simp only [hy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨z, z1, z2⟩ := ords2 H hy
          obtain ⟨W, v1, v2⟩ := (sp : ∃ W, _)
          exact ⟨⟨_, rb_3 v1 v_E_01_none v2 (q_bounce _ _) z1 (q_bounce _ _) z2, rfl⟩, fun h => by omega, fun h => by omega⟩
      · cases h

/-! ### P -/

theorem mrg_sound {b : Nat} {p : List Bool} {t : List Item} {v : PV} (h : mrg L b p t = some v)
    {T0 T1 : Tape}
    (h2 : b = 2 → p = [] → ∃ i s j r, t = j :: r ∧ T1 = cons true (cons false (dT i s)) ∧ UD (dT i s) (dT j r))
    (h3 : b = 3 → p = [] → ∃ i s j r D, t = j :: r ∧ T0 = cons true (cons false (dT i s)) ∧ UD (dT i s) D ∧ UD D (dT j r)) :
    SpP (cons false (cons true (if b = 1 then enc pd p (chT t) else if b = 2 then T1 else T0))) v := by
  unfold mrg at h
  cases p with
  | cons x p => simp at h
  | nil =>
    cases t with
    | nil => simp at h
    | cons i t =>
      simp only at h
      cases hs : L.S i t with
      | none => simp [hs] at h
      | some r =>
        have sp := H.S i t r hs
        rw [hs] at h
        split at h
        · rename_i j s e
          cases e
          cases hy : ords L 2 (j.1, j.2, s) with
          | none => simp [hy] at h
          | some y =>
            simp only [hy, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨i', s', j', r', e1, rfl, d⟩ := h2 rfl rfl
            cases e1
            obtain ⟨_, _, u1, ub, u2, u3⟩ := d
            obtain ⟨z, z1, z2⟩ := ords2 H hy
            exact va_d (rm_22 u1 ub u2 u3 (sp : Vis .B _ .D _) (q_bounce _ _) z1 (q_bounce _ _) z2)
        · rename_i j s e
          cases e
          cases hy : ords L 2 (j.1, j.2, s) with
          | none => simp [hy] at h
          | some y =>
            simp only [hy, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨i', s', j', r', D, e1, rfl, d, d'⟩ := h3 rfl rfl
            cases e1
            obtain ⟨_, _, u1, ub, u2, u3⟩ := d
            obtain ⟨_, _, w1, wb, w2, w3⟩ := d'
            obtain ⟨z, z1, z2⟩ := ords2 H hy
            exact rm_23 u1 ub u2 u3 w1 wb w2 w3 (sp : Vis .B _ .D _) (q_bounce _ _) z1 (q_bounce _ _) z2
        · rename_i j s e
          cases e
          cases hy : ords L 1 (j.1, j.2, s) with
          | none => simp [hy] at h
          | some y =>
            simp only [hy, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨W, v1, v2⟩ := (sp : ∃ W, _)
            exact va_d (rm_31 v1 v_E_01_none v2 (q_bounce _ _) (ords1 H hy))
        · rename_i j s e
          cases e
          cases hy : ords L 2 (j.1, j.2, s) with
          | none => simp [hy] at h
          | some y =>
            simp only [hy, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨i', s', j', r', e1, rfl, d⟩ := h2 rfl rfl
            cases e1
            obtain ⟨_, _, u1, ub, u2, u3⟩ := d
            obtain ⟨W, v1, v2⟩ := (sp : ∃ W, _)
            obtain ⟨z, z1, z2⟩ := ords2 H hy
            exact va_d (rm_32 u1 ub u2 u3 v1 v_E_01_none v2 (q_bounce _ _) z1 (q_bounce _ _) z2)
        · rename_i j s e
          cases e
          cases hy : ords L 2 (j.1, j.2, s) with
          | none => simp [hy] at h
          | some y =>
            simp only [hy, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨i', s', j', r', D, e1, rfl, d, d'⟩ := h3 rfl rfl
            cases e1
            obtain ⟨_, _, u1, ub, u2, u3⟩ := d
            obtain ⟨_, _, w1, wb, w2, w3⟩ := d'
            obtain ⟨W, v1, v2⟩ := (sp : ∃ W, _)
            obtain ⟨z, z1, z2⟩ := ords2 H hy
            exact rm_33 u1 ub u2 u3 w1 wb w2 w3 v1 v_E_01_none v2 (q_bounce _ _) z1 (q_bounce _ _) z2
        · cases h

theorem pF0 {p : List Bool} {t : List Item} {p' : List Bool} {s : List Item} (h : pF (ret L) 0 p t = some (p', s)) :
    Vis .A (cons false (cons true (enc pd p (chT t)))) .E (cons false (cons true (cons false (cons true (enc pd p'.tail (chT s)))))) := by
  obtain ⟨X, vX, -, eX⟩ := pF_sound chT (ret_ts H) h
  rw [pF_head _ h] at eX
  have eX' : X = enc pd p'.tail (chT s) := by
    funext i; exact congrFun eX (i + 4)
  subst eX'
  exact v_A_01_EcAd (vX rfl) v_A_00_none

theorem pF1 {p : List Bool} {t : List Item} {p' : List Bool} {s : List Item} (h : pF (ret L) 1 p t = some (p', s)) :
    ∃ X, Vis .B (enc pd p (chT t)) .C (cons false (cons false X)) ∧ cons true (cons false (cons false (cons false X))) = enc pd p' (chT s) := by
  obtain ⟨X, -, vX, eX⟩ := pF_sound chT (ret_ts H) h
  exact ⟨X, vX rfl, eX⟩

theorem pI_sound {p : List Bool} {t : List Item} {v : PV} (h : pI L p t = some v) :
    SpP (cons false (cons true (enc pd p (chT t)))) v := by
  unfold pI at h
  split at h
  · rename_i p' s e
    cases h; exact pF0 H e
  split at h
  · rename_i v e
    cases h
    exact mrg_sound H (T0 := blank) (T1 := blank) e (fun e => by cases e) (fun e => by cases e)
  split at h
  · cases h
  rename_i p1 t1 i1
  obtain ⟨u1, w1⟩ := inc_sound H i1
  split at h
  · rename_i p' s e
    cases h
    obtain ⟨X, vX, eX⟩ := pF1 H e
    show Vis _ _ _ _
    rw [← eX]; exact v_A_01_EaBc u1.1 vX
  split at h
  · rename_i v e
    cases h
    refine mrg_sound H (T0 := blank) (T1 := enc pd p (chT t)) e (fun _ hp => ?_) (fun e => by cases e)
    obtain ⟨rfl, i, s, j, r, rfl, e2, d⟩ := w1 hp
    exact ⟨i, s, j, r, e2, rfl, d⟩
  split at h
  · cases h
  rename_i p2 t2 i2
  obtain ⟨u2, w2⟩ := inc_sound H i2
  split at h
  · rename_i p' s e
    cases h
    obtain ⟨X, vX, eX⟩ := pF1 H e
    show Vis _ _ _ _
    rw [← eX]; exact v_A_01_EaBaBc u1.1 u2.2 vX
  split at h
  · rename_i v e
    cases h
    refine mrg_sound H (T0 := enc pd p (chT t)) (T1 := blank) e (fun e => by cases e) (fun _ hp => ?_)
    obtain ⟨e1, i, s, j, r, e3, e2, d⟩ := w2 hp
    obtain ⟨rfl, i', s', j', r', rfl, e4, d'⟩ := w1 e1
    simp only at e3 e4
    rw [e3] at e4
    cases e4
    exact ⟨i', s', j, r, _, e2, rfl, d', d⟩
  cases i3 : inc L p2 t2 with
  | none => simp [i3] at h
  | some y =>
    simp only [i3, Option.map_some, Option.some.injEq] at h
    subst h
    exact va_cd ⟨_, l_c_A u1.1 u2.2 (inc_sound H i3).1.2, l_c_A0⟩

/-! ### Q -/

omit H in
/-- A carry through the digits 1 of Q. -/
theorem q_carry {Y Z : Tape} (hb : Vis .E Y .C Y) (v : VA Y Z) : ∀ q : List Bool, (incB q).2 = true →
    VA (enc qd q Y) (enc qd (incB q).1 Z) ∧ Vis .E (enc qd q Y) .C (enc qd q Y)
  | [], _ => ⟨v, hb⟩
  | false :: _, h => by cases h
  | true :: w, h => by
    have ih := q_carry hb v w h
    exact ⟨va_d (rn_Q ih.2 ih.1), l_q_E_1⟩

theorem qI_sound {q p : List Bool} {t : List Item} {v : QV} (h : qI L q p t = some v) : SpQ q (QT chT q p t) v := by
  unfold qI at h
  cases hq : (incB q).2 with
  | false =>
    simp only [hq, Option.some.injEq] at h
    subst h
    have ne : q ≠ [] := fun e => by subst e; cases hq
    exact va_d ((q_inc q (fun e => by rw [hq] at e; cases e) (fun _ => rfl)).1 ne)
  | true =>
    simp only [hq] at h
    cases hv : pI L p t with
    | none => simp [hv] at h
    | some w =>
      have sp := pI_sound H hv
      have hb : Vis .E (cons false (cons true (enc pd p (chT t)))) .C (cons false (cons true (enc pd p (chT t)))) := v_E_01_none
      simp only [hv] at h
      cases w with
      | n u p' s =>
        simp only [Option.some.injEq] at h
        subst h
        show VA _ (enc qd ((incB q).1 ++ u) _)
        rw [enc_append]
        exact (q_carry hb sp q hq).1
      | e p' s =>
        simp only [Option.some.injEq] at h
        subst h
        exact (qw_all hb sp q hq).1
      | f p' s =>
        cases q with
        | nil =>
          simp only [Option.some.injEq] at h
          subst h; exact ⟨rfl, sp⟩
        | cons b w =>
          cases b with
          | false => cases hq
          | true =>
            simp only at h
            cases hy : incs L 2 (p', s) with
            | none => simp [hy] at h
            | some y =>
              simp only [hy, Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨Z, z1, z2⟩ := incs2 H hy
              have ht := w_qtop_F v_E_01_none sp z1.1 z2.2
              have := (qw_all v_E_01_none ht w hq).1
              simp only [SpQ, QT]
              rw [ones_snoc w hq]
              exact this
      | a p' s =>
        cases q with
        | nil =>
          simp only [Option.some.injEq] at h
          subst h; exact ⟨rfl, sp⟩
        | cons b w =>
          cases b with
          | false => cases hq
          | true =>
            simp only at h
            cases hy : incs L 2 (p', s) with
            | none => simp [hy] at h
            | some y =>
              simp only [hy, Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨Z, z1, z2⟩ := incs2 H hy
              have ht := w_qtop_A v_E_01_none sp z1.2 z2.2
              have := (qw_all v_E_01_none ht w hq).1
              simp only [SpQ, QT]
              rw [ones_snoc w hq]
              exact this

/-! ### The item -/

theorem itemF_sound {i : Item} {t : List Item} {r : Res} (h : itemF L i t = some r) : SpS (dT i t) r := by
  obtain ⟨q, p⟩ := i
  have b0 : Vis .E (QT chT q p t) .C (QT chT q p t) := q_bounce _ _
  unfold itemF at h
  simp only at h
  cases h1 : qI L q p t with
  | none => simp [h1] at h
  | some v =>
    have s1 := qI_sound H h1
    simp only [h1] at h
    cases v with
    | e q' p' s =>
      simp only [Option.some.injEq] at h
      subst h
      exact (v_B_11_EcAeBc b0 s1 v_B_01_none : Vis .B _ .A _)
    | f p' s => simp at h
    | a p' s =>
      simp only at h
      cases hy : incs L 1 (p', s) with
      | none => simp [hy] at h
      | some y =>
        simp only [hy, Option.map_some, Option.some.injEq] at h
        subst h
        have z1 := incs1 H hy
        exact ra_13 b0 s1.2 z1.2
    | n q1 p1 t1 =>
      have b1 : Vis .E (QT chT q1 p1 t1) .C (QT chT q1 p1 t1) := q_bounce _ _
      simp only at h
      cases h2 : qI L q1 p1 t1 with
      | none => simp [h2] at h
      | some v =>
        have s2 := qI_sound H h2
        simp only [h2] at h
        cases v with
        | e q' p' s =>
          simp only [Option.some.injEq] at h
          subst h
          exact (rr_2 b0 s1 b1 s2 : Vis .B _ .D _)
        | f p' s =>
          simp only at h
          cases hy : incs L 2 (p', s) with
          | none => simp [hy] at h
          | some y =>
            simp only [hy, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨Z, z1, z2⟩ := incs2 H hy
            exact ra_22 b0 s1 b1 s2.2 z1.1 z2.2
        | a p' s =>
          simp only at h
          cases hy : incs L 2 (p', s) with
          | none => simp [hy] at h
          | some y =>
            simp only [hy, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨Z, z1, z2⟩ := incs2 H hy
            exact ra_23 b0 s1 b1 s2.2 z1.2 z2.2
        | n q2 p2 t2 =>
          have b2 : Vis .E (QT chT q2 p2 t2) .C (QT chT q2 p2 t2) := q_bounce _ _
          have w := rn_B b0 s1 b1 s2
          simp only at h
          cases h3 : qI L q2 p2 t2 with
          | none => simp [h3] at h
          | some v =>
            have s3 := qI_sound H h3
            simp only [h3] at h
            cases v with
            | e q' p' s =>
              simp only [Option.some.injEq] at h
              subst h
              exact ⟨_, w, va_d (v_A_01_EcAe b2 s3)⟩
            | f p' s =>
              simp only at h
              cases hy : incs L 2 (p', s) with
              | none => simp [hy] at h
              | some y =>
                simp only [hy, Option.map_some, Option.some.injEq] at h
                subst h
                obtain ⟨Z, z1, z2⟩ := incs2 H hy
                exact ⟨_, w, va_cd ⟨_, rt_2 b2 s3.2 z1.1 z2.2, l_c_A0⟩⟩
            | a p' s =>
              simp only at h
              cases hy : incs L 2 (p', s) with
              | none => simp [hy] at h
              | some y =>
                simp only [hy, Option.map_some, Option.some.injEq] at h
                subst h
                obtain ⟨Z, z1, z2⟩ := incs2 H hy
                exact ⟨_, w, va_cd ⟨_, rt_3 b2 s3.2 z1.2 z2.2, l_c_A0⟩⟩
            | n q' p' s =>
              simp only [Option.some.injEq] at h
              subst h
              exact ⟨_, _, w, v_E_01_none, rn_A b2 s3, l_d_B_01⟩

theorem ordF_sound {q p : List Bool} {t : List Item} {y : List Bool × List Bool × List Item} (h : ordF L q p t = some y) :
    VA (QT chT q p t) (QT chT y.1 y.2.1 y.2.2) := by
  unfold ordF at h
  split at h
  · rename_i e
    cases h; exact qI_sound H e
  · cases h

end

theorem lev_sound : ∀ n, Snd (lev n)
  | 0 => ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  | n + 1 => ⟨fun _ _ _ h => itemF_sound (lev_sound n) h, fun _ _ _ _ h => ordF_sound (lev_sound n) h⟩

/-- **The law of one unit on every clean chain** that `item` covers. -/
theorem item_sound {n : Nat} {i : Item} {t : List Item} {r : Res} (h : item n i t = some r) : SpS (dT i t) r :=
  (lev_sound n).S i t r h

/-! ## The event -/

/-- A chain as a list with the last item apart. -/
theorem dT_enc (i : Item) (t : List Item) : ∃ (its : List Item) (l : Item), dT i t = encT blank its l := by
  induction t generalizing i with
  | nil => exact ⟨[], i, rfl⟩
  | cons j t ih =>
    obtain ⟨its, l, e⟩ := ih j
    refine ⟨i :: its, l, ?_⟩
    show cons true (cons true (enc qd i.1 (cons false (cons true (enc pd i.2 (cons true (cons false (dT j t)))))))) = _
    rw [e]; rfl

theorem enc_dT (its : List Item) (l : Item) : ∃ (i : Item) (t : List Item), its ++ [l] = i :: t ∧ encT blank its l = dT i t := by
  induction its with
  | nil => exact ⟨l, [], rfl, rfl⟩
  | cons i its ih =>
    obtain ⟨j, t, e, h⟩ := ih
    refine ⟨i, j :: t, by rw [List.cons_append, e], ?_⟩
    show cons true (cons true (enc qd i.1 (cons false (cons true (enc pd i.2 (cons true (cons false (encT blank its l)))))))) = _
    rw [h]; rfl

/-- The event after an increment of Z that leaves `T`: the left words get one increment too. -/
theorem ev_z (BL : Tape) {us : List LU} (g : Good us) (z : List Bool) (i : Item) (t : List Item) :
    RE ⟨lenc BL us, cons false (cons false (enc zd z (dT i t))), .D⟩ := by
  obtain ⟨m, v, h, -, -⟩ := linc_total _ us g rfl
  obtain ⟨s, c⟩ := left_end BL h (enc zd z (dT i t))
  obtain ⟨its, l, e⟩ := dT_enc i t
  exact ⟨s, _, c, BL, blank, v, z, its, l, by rw [e]⟩

/-- The P digits after `d 0` read as Z digits: the item merges into Z. -/
theorem z_of_p : ∀ (d : Bool) (p : List Bool) (i : Item) (t : List Item),
    cons d (cons false (enc pd p (chT (i :: t)))) = enc zd (d :: p) (dT i t)
  | false, [], _, _ => rfl
  | true, [], _, _ => rfl
  | false, b :: p, i, t => by have h := z_of_p b p i t; cases b <;> (simp only [enc] at h ⊢; rw [← h]; rfl)
  | true, b :: p, i, t => by have h := z_of_p b p i t; cases b <;> (simp only [enc] at h ⊢; rw [← h]; rfl)

theorem z_wrap {D T : Tape} (h : Vis .B D .C T) : ∀ k : Nat,
    Vis .B (rep k [true, false, true, false] D) .C (rep k [false, false, true, false] T)
  | 0 => h
  | k + 1 => l_z_B_1c (z_wrap h k)

theorem enc_z0 (n : Nat) (X : Tape) : enc zd (List.replicate n false) X = rep n [false, false, true, false] X := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, enc, ih]; rfl

theorem incB_ones (n : Nat) : incB (List.replicate n true) = (List.replicate n false, true) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, incB, ih]

/-- What is left before the first item after the return, as `walk_Z` needs it. -/
def frM : List Bool → List Bool → Bool
  | [false], _ => true
  | [], [] => true
  | [], true :: _ => true
  | [], [false] => true
  | [], false :: true :: _ => true
  | _, _ => false

theorem fr_m {w q p : List Bool} {t : List Item} (h : frM w q = true) : Fr (enc pd w (chT ((q, p) :: t))) := by
  unfold frM at h
  split at h
  · exact .b _
  · exact .c _
  · exact .c _
  · exact .d _
  · exact .d _
  · cases h

/-- The first Q after the return with Z empty begins with 2 zero digits. -/
def zeM : List Bool → Bool
  | false :: false :: _ => true
  | _ => false

/-- **Which units into the chain lead to another event**, for Z = 1^k: ordinary ones, those where the first item becomes
digits of Z, and returns whose first Q begins as the walk to the event needs it. -/
def okM (n k : Nat) (i : Item) (t : List Item) : Bool :=
  match item n i t with
  | some (.u _ _) => true
  | some (.c _ _ (_ :: _)) => true
  | some (.r _ j _) => match k with
    | 0 => zeM j.1
    | _ + 1 => match ret (lev n) (i :: t) with
      | some (_, w, j :: _) => frM w j.1
      | _ => false
  | _ => false

section
variable (BL : Tape) {us : List LU} (g : Good us)
include g

theorem stage_u {k : Nat} {i j : Item} {t s : List Item} (sp : UD (dT i t) (dT j s)) :
    REp ⟨cons false (lenc BL us), cons false (enc zd (List.replicate k true) (dT i t)), .A⟩ := by
  cases k with
  | zero =>
    obtain ⟨y1, y2, u1, ub, u2, u3⟩ := sp
    have s0 : steps 1 ⟨cons false (lenc BL us), cons false (dT i t), .A⟩ = some ⟨cons true (cons false (lenc BL us)), dT i t, .B⟩ := rfl
    obtain ⟨t1, c1⟩ := u1 true (cons false (lenc BL us))
    have s1 : steps 1 ⟨cons false (lenc BL us), cons true y1, .E⟩ = some ⟨cons false (cons false (lenc BL us)), y1, .E⟩ := rfl
    obtain ⟨t2, c2⟩ := ub false (cons false (lenc BL us))
    have s2 : steps 1 ⟨cons false (lenc BL us), cons false y1, .C⟩ = some ⟨cons false (cons false (lenc BL us)), y1, .A⟩ := rfl
    obtain ⟨t3, c3⟩ := u2 false (cons false (lenc BL us))
    have s3 : steps 3 ⟨cons false (lenc BL us), cons false y2, .E⟩ = some ⟨cons true (cons false (lenc BL us)), y2, .B⟩ := rfl
    obtain ⟨t4, c4⟩ := u3 true (cons false (lenc BL us))
    have s4 : steps 1 ⟨cons false (lenc BL us), cons true (dT j s), .C⟩ = some ⟨lenc BL us, cons false (cons false (dT j s)), .D⟩ := rfl
    exact REp.of (steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 s4)))))))) (fun e => by cases congrArg TM.Cfg.st e) (ev_z BL g [] j s)
  | succ k =>
    have v := z_inc (List.replicate (k + 1) true) (by simp [List.replicate_succ]) (T := dT i t) (T' := dT j s)
      (fun _ => sp) (fun e => by rw [incB_ones] at e; cases e)
    obtain ⟨t1, c1⟩ := l_e v false (lenc BL us)
    exact REp.of c1 (fun e => by cases congrArg TM.Cfg.st e) (ev_z BL g _ j s)

theorem stage_c {k : Nat} {i j : Item} {t s : List Item} {d : Bool} {p : List Bool}
    (sp : Vis .B (dT i t) .C (cons d (cons false (enc pd p (chT (j :: s)))))) :
    REp ⟨cons false (lenc BL us), cons false (enc zd (List.replicate k true) (dT i t)), .A⟩ := by
  have v := z_wrap sp k
  rw [z_of_p, ← enc_z1, ← enc_z0, ← enc_append] at v
  obtain ⟨t1, c1⟩ := l_e v false (lenc BL us)
  exact REp.of c1 (fun e => by cases congrArg TM.Cfg.st e) (ev_z BL g _ j s)

theorem stage_r0 {a : Nat} {i j : Item} {t s : List Item} (v : RS (dT i t) a (QT chT j.1 j.2 s)) (hz : zeM j.1 = true) :
    REp ⟨cons false (lenc BL us), cons false (dT i t), .A⟩ := by
  obtain ⟨X, eX⟩ : ∃ X, QT chT j.1 j.2 s = app [false, false, false, true, false, false, false, true] X := by
    unfold zeM at hz
    split at hz
    · rename_i e; simp only [QT, e]; exact ⟨_, rfl⟩
    · cases hz
  rw [eX] at v
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (dT i t), .A⟩ = some ⟨cons true (cons false (lenc BL us)), dT i t, .B⟩ := rfl
  unfold RS at v
  split at v
  · obtain ⟨t, c⟩ := v true (cons false (lenc BL us))
    exact REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) (walk_A g BL X)
  · obtain ⟨t, c⟩ := v true (cons false (lenc BL us))
    exact REp.of (steps_seq trans s0 c) (fun e => by cases congrArg TM.Cfg.st e) (walk_D2 g BL X)
  · obtain ⟨W, v1, v2⟩ := v
    obtain ⟨t1, c1⟩ := v1 true (cons false (lenc BL us))
    have s1 : steps 1 ⟨cons false (lenc BL us), cons true (cons false (cons true W)), .E⟩ = some ⟨cons false (cons false (lenc BL us)), cons false (cons true W), .E⟩ := rfl
    have vb : Vis .E (cons false (cons true W)) .C (cons false (cons true W)) := v_E_01_none
    obtain ⟨t2, c2⟩ := vb false (cons false (lenc BL us))
    have s2 : steps 1 ⟨cons false (lenc BL us), cons false (cons false (cons true W)), .C⟩ = some ⟨cons false (cons false (lenc BL us)), cons false (cons true W), .A⟩ := rfl
    obtain ⟨t3, c3⟩ := v2 (cons false (lenc BL us))
    exact REp.of (steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 c3))))) (fun e => by cases congrArg TM.Cfg.st e) (walk_D3 g BL X)
  · cases v

/-- **A unit into the chain leads to another event**, for Z = 1^k, every clean chain that `okM` accepts and any left words of
digits and separators. -/
theorem stage_merged (n k : Nat) (i : Item) (t : List Item) (h : okM n k i t = true) :
    REp ⟨cons false (lenc BL us), cons false (enc zd (List.replicate k true) (dT i t)), .A⟩ := by
  unfold okM at h
  split at h
  · rename_i e; exact stage_u BL g (item_sound e)
  · rename_i e; exact stage_c BL g (item_sound e)
  · rename_i a j s e
    split at h
    · exact stage_r0 BL g (item_sound e) h
    · rename_i k
      split at h
      · rename_i o w j' s' er
        obtain ⟨⟨T', hT, eT⟩, -, -⟩ := ret_ts (lev_sound n) (i :: t) o w (j' :: s') er
        obtain ⟨X, hX, f⟩ := front_s (D := dT i t) hT (eT ▸ fr_m (q := j'.1) (p := j'.2) h) k
        rw [enc_z1]
        obtain ⟨t1, c⟩ := hX true (cons false (lenc BL us))
        have s0 : steps 1 ⟨cons false (lenc BL us), cons false (rep (k + 1) [true, false, true, false] (dT i t)), .A⟩ =
          some ⟨cons true (cons false (lenc BL us)), rep (k + 1) [true, false, true, false] (dT i t), .B⟩ := rfl
        exact REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) (walk_Z g BL f)
      · cases h
  · cases h

end

#print axioms stage_merged

end H64715
