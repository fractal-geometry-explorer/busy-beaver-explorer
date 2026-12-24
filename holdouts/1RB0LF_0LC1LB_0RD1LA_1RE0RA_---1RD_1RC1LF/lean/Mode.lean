import Machine
import Rules
import Lap

/-!
# The sweep after an odd left turn of 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF, and when it halts

Hand-written (thread "Write rule tables for four unproved machines").  Kernel only.

After an even left turn D comes back in step with the pairs (bit, 1) and complements them (`Lap.lean`).  After an
odd left turn (`turnOdd`) it comes back one cell early, on a 1, and reads pairs (1, bit).  In this second mode

* a bit 1 becomes 0 and a bit 0 becomes 1, and the frame does not move (`m_sweep`);
* the mode ends at the first bit 0 that follows a 0 (or is the first bit): there D falls into step
  (`resync`) and the rest of the sweep is the complementing sweep of `Lap.lean` (`odd_lap`);
* if no such 0 comes before the right end of the tape, D reads two blank cells and **the machine halts**
  (`odd_halts`).

So from an odd left turn with the block `(0111)^(k+1) 0` on the left and a window of pairs (bit, 1) up to the
right end, the machine halts when the bit string does not start with 0 and has no two 0s in a row.
-/

namespace H147101

open TM

/-- The second mode goes through `bs`: `m = true` when the cell left of the head is not known to be 0. -/
def mOK : Bool → List Bool → Bool
  | _, [] => true
  | _, true :: bs => mOK false bs
  | false, false :: bs => mOK true bs
  | true, false :: _ => false

/-- What the second mode leaves on its left: each pair (1, b) has become (1, not b). -/
def mOut : List Bool → Tape → Tape
  | [], L => L
  | b :: bs, L => mOut bs (cons (!b) (cons true L))

/-- The mode after `bs`. -/
def mEnd : Bool → List Bool → Bool
  | m, [] => m
  | _, true :: bs => mEnd false bs
  | _, false :: bs => mEnd true bs

theorem m_one (L X : Tape) :
    Rch ⟨L, cons true (cons true (cons true X)), .D⟩ ⟨cons false (cons true L), cons true X, .D⟩ := ⟨4, rfl⟩

theorem m_zero (L X : Tape) :
    Rch ⟨cons false L, cons true (cons false (cons true X)), .D⟩
      ⟨cons true (cons true (cons false L)), cons true X, .D⟩ := ⟨8, rfl⟩

/-- **The second mode** over a bit string with no 0 after a 0: every bit is complemented in place.  Stated for
both entry conditions: any left tape (`m = true`), or a 0 left of the head (`m = false`). -/
theorem m_sweep (bs : List Bool) :
    (∀ L R : Tape, mOK true bs = true →
      Rch ⟨L, cons true (encD bs R), .D⟩ ⟨mOut bs L, cons true R, .D⟩) ∧
    (∀ L R : Tape, mOK false bs = true →
      Rch ⟨cons false L, cons true (encD bs R), .D⟩ ⟨mOut bs (cons false L), cons true R, .D⟩) := by
  induction bs with
  | nil => exact ⟨fun L R _ => Rch.refl _, fun L R _ => Rch.refl _⟩
  | cons b bs ih =>
    cases b with
    | true =>
      refine ⟨fun L R h => ?_, fun L R h => ?_⟩
      · exact Rch.trans (m_one L _) (ih.2 _ R h)
      · exact Rch.trans (m_one _ _) (ih.2 _ R h)
    | false =>
      refine ⟨fun L R h => ?_, fun L R h => ?_⟩
      · simp [mOK] at h
      · exact Rch.trans (m_zero L _) (ih.1 _ R h)

/-- In the second mode at the right end of the tape, the machine halts. -/
theorem m_end_halts (L R : Tape) :
    Halts trans ⟨L, cons true (cons true (cons false (cons false R))), .D⟩ :=
  ⟨5, _, rfl, rfl⟩

theorem rch_halts {c c' : Config} (h₁ : Rch c c') (h₂ : Halts trans c') : Halts trans c := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, d, hb, hd⟩ := h₂
  exact ⟨a + b, d, steps_seq H147101.trans ha hb, hd⟩

/-- **Halting in the second mode.**  D in the second mode, a window of pairs (bit, 1) up to the right end, and no
bit 0 that follows a 0 or comes first: the machine halts. -/
theorem m_halts (bs : List Bool) (h : mOK true bs = true) (L R : Tape) :
    Halts trans ⟨L, cons true (encD bs (cons true (cons false (cons false R)))), .D⟩ :=
  rch_halts ((m_sweep bs).1 L _ h) (m_end_halts _ R)

/-- The left part at an odd left turn: blank, `1`, the block `(0111)^(k+1)`, `0`. -/
def OL (k : Nat) : Tape := cons false (rep (k + 1) [true, true, true, false] (cons true blank))

/-- **A halting criterion.**  At an odd left turn, with the block on the left and a window of pairs (bit, 1) up to
the right end whose bits do not start with 0 and have no two 0s in a row, the machine halts. -/
theorem odd_halts (k : Nat) (bs : List Bool) (h : mOK true bs = true) (R : Tape) :
    Halts trans ⟨OL k, cons true (encD bs (cons true (cons false (cons false R)))), .F⟩ :=
  rch_halts ⟨_, turnOdd k _⟩ (m_halts bs h _ R)

/-- **Falling into step.**  In the second mode, a 0 after a 0 (the left tape is `0 1 1`, as the mode leaves it
after a 0 and as the odd left turn leaves it): 21 steps later D is in step with the pairs that follow. -/
theorem resync (L X : Tape) :
    Rch ⟨cons true (cons true (cons false L)), cons true (cons false (cons true X)), .D⟩
      ⟨cons false (cons true (cons true (cons true (cons false (cons true L))))), X, .D⟩ := ⟨21, rfl⟩

/-- **An odd lap whose window starts with 0**: the turn, D falls into step at once, and the rest of the window
`vs` goes through the lap of `Lap.lean`.  The block and the six cells after it are left as `ZL k`. -/
def ZL (k : Nat) : Tape :=
  cons false (cons true (cons true (cons true (cons false (cons true
    (rep (k + 1) [true, true, true, false] (cons true blank)))))))

theorem odd_lap (k : Nat) (vs us : List Bool) (h : inc (vs.map (!·)).reverse = some us) (R : Tape) :
    Rch ⟨OL k, cons true (encD (false :: vs) (cons true (cons false (cons false R)))), .F⟩
      ⟨ZL k, cons true (encD us.reverse (cons true (cons false R))), .F⟩ := by
  refine Rch.trans ⟨_, turnOdd k _⟩ ?_
  refine Rch.trans (resync _ _) ?_
  exact lap vs us h _ R

/-- **An even lap whose window starts with 1**: the block takes that bit (`OL (k + 1)` afterwards) and the rest
of the window goes through the lap of `Lap.lean`. -/
theorem even_lap (k : Nat) (vs us : List Bool) (h : inc (vs.map (!·)).reverse = some us) (R : Tape) :
    Rch ⟨cons true (rep (k + 1) [false, true, true, true] (cons false (cons true blank))),
        cons true (encD vs (cons true (cons false (cons false R)))), .F⟩
      ⟨OL (k + 1), cons true (encD us.reverse (cons true (cons false R))), .F⟩ := by
  refine Rch.trans ⟨_, turnEven k _⟩ ?_
  exact lap vs us h _ R

/-- The left part at an even left turn whose window starts with 1 (that 1 is its first cell). -/
def EL (k : Nat) : Tape := cons true (rep (k + 1) [false, true, true, true] (cons false (cons true blank)))

theorem zl_eq (k : Nat) : ZL (k + 1) = encL [false, true, false, true] (EL k) := by
  show app [false, true, true, true, false, true, true, true] (cons true
    (app [false] (rep (k + 1) [true, true, true, false] (cons true blank)))) = _
  rw [rep_rotate (k + 1) [false] [true, true, true, false] [false, true, true, true] rfl]
  rfl

/-- **Two laps on the whole tape, for any window that starts with 0.**  From an odd left turn with the block
`(0111)^(k+2) 0` and window `0 :: vs`: the odd lap turns `vs` into `us` (bits from the right end), the even lap
then works on the window `1 0 1 0` followed by those bits, and the machine is at the next odd left turn with
the same block.  Both carries must stop inside the windows. -/
theorem two_laps (k : Nat) (vs us ws : List Bool) (R : Tape)
    (h₁ : inc (vs.map (!·)).reverse = some us)
    (h₂ : inc (([true, false, true, false] ++ us.reverse).map (!·)).reverse = some ws) :
    Rch ⟨OL (k + 1), cons true (encD (false :: vs) (cons true (cons false (cons false (cons false R))))), .F⟩
      ⟨OL (k + 1), cons true (encD ws.reverse (cons true (cons false R))), .F⟩ := by
  refine Rch.trans (odd_lap (k + 1) vs us h₁ _) ?_
  rw [zl_eq]
  refine Rch.trans (f_sweep [false, true, false, true] _ _) ?_
  exact even_lap k ([true, false, true, false] ++ us.reverse) ws h₂ R

end H147101
