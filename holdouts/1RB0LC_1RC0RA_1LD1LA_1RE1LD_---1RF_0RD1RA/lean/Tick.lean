import Device

/-!
# 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: a whole tick, given the answers of the word

A visit of the right end is the head in C on the blank cell right of everything, with the tape ending
`P 0 1^x 0 1 0 1 1` (`visit P x`).  From a visit with x ≥ 4 the head crosses the block of x cells, which becomes a
clock of ⌊(x-2)/4⌋ digits (`visit_r1` … `visit_r0` of `DeviceRules.lean`), and goes into the word P.  If the word
answers B every time (after any number of answers C, `Rets`), the clock counts 2^⌊(x-2)/4⌋ answers, lets the head
out to the right end, and the next visit but one is `visit Z 5` for a word Z that again ends in 1 (`visit_one`).

This is phase 1 of the tick.  It leaves two things open: that the word answers B or C (the trip lemma) and what
happens when it answers D or E (phase 2).

Kernel only.
-/

namespace H133770

open TM

/-- The tape at a visit of the right end: `W 0 1^x 0 1 0 1 1 C>0`, blank on the right. -/
def visit (W : Tape) (x : Nat) : Cfg St :=
  ⟨cons true (cons true (cons false (cons true (cons false (rep x [true] (cons false W)))))), blank, .C⟩

theorem b_blank (L : Tape) : steps 1 (⟨L, blank, .B⟩ : Cfg St) = some ⟨cons true L, blank, .C⟩ := rfl

theorem visit_one' (L : Tape) :
    steps 22 (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons false L)))))), blank, .C⟩ : Cfg St)
      = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true L)))))))),
        blank, .C⟩ := by
  have h := visit_one L blank
  rw [cons_false_blank, cons_false_blank] at h
  exact h

/-- x = 4m+3: the next visit but one is `visit Z 5` with the block before it 4m+1. -/
theorem tick_r1 (m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Rets (P i) (cons true (P (i + 1)))) :
    ∃ s, steps s (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true
        (rep m [true, true, true, true] (cons false (cons true (P 0))))))))))), blank, .C⟩ : Cfg St)
      = some (visit (rep m [true, true, true, true] (cons true (cons false (cons true (P (2 ^ m)))))) 5) := by
  let T : Tape := cons true (cons false (rep 2 [true, false] blank))
  have hv := visit_r1 m (P 0)
  have hv' : steps (4 * m + 22) (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true
      (cons true (rep m [true, true, true, true] (cons false (cons true (P 0))))))))))), blank, .C⟩ : Cfg St)
      = some ⟨P 0, cons true (clk m 0 T), .A⟩ := by
    unfold clk; rw [grp_zero]; exact hv
  obtain ⟨s, hs⟩ := count m T P h
  have ho := over_r1 2 m (cons true (P (2 ^ m))) blank
  have hb := b_blank (cons true (rep 2 [false, true] (cons false (cons true (cons false (rep m [true, true, true, true]
    (cons true (cons false (cons true (P (2 ^ m)))))))))))
  have h1 := visit_one' (cons true (cons false (rep m [true, true, true, true] (cons true (cons false (cons true (P (2 ^ m))))))))
  exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans hv' hs) ho) hb) h1⟩

/-- x = 4m+5: the block is restored, and the next visit but one has x = 4m+9. -/
theorem tick_r3 (m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Rets (P i) (cons true (P (i + 1)))) :
    ∃ s, steps s (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true
        (cons true (rep m [true, true, true, true] (cons false (cons true (P 0))))))))))))), blank, .C⟩ : Cfg St)
      = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true
        (cons true (cons true (cons true (cons true (rep m [true, true, true, true] (cons true (cons false
        (cons true (P (2 ^ m)))))))))))))))))), blank, .C⟩ := by
  let T : Tape := cons true (cons true (cons true (cons false (rep 2 [true, false] blank))))
  have hv := visit_r3 m (P 0)
  have hv' : steps (4 * m + 24) (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true
      (cons true (cons true (cons true (rep m [true, true, true, true] (cons false (cons true (P 0))))))))))))), blank,
      .C⟩ : Cfg St) = some ⟨P 0, cons true (clk m 0 T), .A⟩ := by
    unfold clk; rw [grp_zero, ← rot1]; exact hv
  obtain ⟨s, hs⟩ := count m T P h
  have ho := over_r3 2 m (cons true (P (2 ^ m))) blank
  have hb := b_blank (cons true (rep 2 [false, true] (cons false (cons true (cons true (cons true (cons true
    (rep m [true, true, true, true] (cons true (cons false (cons true (P (2 ^ m)))))))))))))
  have h1 := visit_one' (cons true (cons true (cons true (cons true (rep m [true, true, true, true]
    (cons true (cons false (cons true (P (2 ^ m))))))))))
  exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans hv' hs) ho) hb) h1⟩

/-- x = 4m+4: the block falls apart into single 1s, and the next visit but one is `visit Z 5`. -/
theorem tick_r2 (m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Rets (P i) (cons true (P (i + 1)))) :
    ∃ s, steps s (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true
        (rep m [true, true, true, true] (cons false (cons true (P 0)))))))))))), blank, .C⟩ : Cfg St)
      = some (visit (rep m [true, false, true, false] (cons true (cons false (cons true (cons true (P (2 ^ m))))))) 5) := by
  let T : Tape := cons true (cons true (cons false (cons true (cons false (rep 1 [true, false] blank)))))
  have hv := visit_r2 m (P 0)
  have hv' : steps (4 * m + 23) (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true
      (cons true (cons true (rep m [true, true, true, true] (cons false (cons true (P 0)))))))))))), blank,
      .C⟩ : Cfg St) = some ⟨P 0, cons true (clk m 0 T), .A⟩ := by
    unfold clk; rw [grp_zero, ← rot1]; exact hv
  obtain ⟨s, hs⟩ := count m T P h
  have ho := over_r2 1 m (P (2 ^ m)) blank
  have hb := b_blank (cons true (rep 1 [false, true] (cons false (cons true (cons false (cons true (cons false
    (rep m [true, false, true, false] (cons true (cons false (cons true (cons true (P (2 ^ m))))))))))))))
  have h1 := visit_one' (cons true (cons false (rep m [true, false, true, false] (cons true (cons false (cons true
    (cons true (P (2 ^ m)))))))))
  exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans hv' hs) ho) hb) h1⟩

/-- x = 4m+6 (m+1 digits): the block is restored, and the next visit but one has x = 4m+10. -/
theorem tick_r0 (m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ (m + 1) → Rets (P i) (cons true (P (i + 1)))) :
    ∃ s, steps s (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true
        (cons true (cons true (rep m [true, true, true, true] (cons false (cons true (P 0)))))))))))))), blank, .C⟩ : Cfg St)
      = some ⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true (cons true (cons true
        (cons true (rep (m + 1) [true, true, true, true] (cons true (cons false (cons true (P (2 ^ (m + 1)))))))))))))))),
        blank, .C⟩ := by
  let T : Tape := cons false (cons true (cons false (rep 1 [true, false] blank)))
  have hv := visit_r0 m (P 0)
  have hv' : steps (4 * m + 25) (⟨cons true (cons true (cons false (cons true (cons false (cons true (cons true
      (cons true (cons true (cons true (cons true (rep m [true, true, true, true] (cons false (cons true (P 0)))))))))))))),
      blank, .C⟩ : Cfg St) = some ⟨P 0, cons true (clk (m + 1) 0 T), .A⟩ := by
    unfold clk; rw [grp_zero, ← rot4]; exact hv
  obtain ⟨s, hs⟩ := count (m + 1) T P h
  have ho := over_r0 1 (m + 1) (P (2 ^ (m + 1))) blank
  have hb := b_blank (cons true (rep 1 [false, true] (cons false (cons true (cons false (cons true
    (rep (m + 1) [true, true, true, true] (cons true (cons false (cons true (P (2 ^ (m + 1)))))))))))))
  have h1 := visit_one' (cons true (rep (m + 1) [true, true, true, true] (cons true (cons false (cons true
    (P (2 ^ (m + 1))))))))
  exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans hv' hs) ho) hb) h1⟩

end H133770
