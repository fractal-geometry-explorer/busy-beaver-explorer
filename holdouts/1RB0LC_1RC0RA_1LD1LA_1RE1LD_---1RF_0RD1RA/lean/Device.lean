import DeviceRules
import Chain

/-!
# 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: a trip past a block of any length

`Chain.lean` has the carry through a separator of 4m+5 cells, with a last block of 4n+1 cells.  Here the same for a
block of every length u ≥ 2 and a last block of every odd length 2j+1, and with the word on the left allowed to answer
C as well as B (an answer C bounces off the clock and the word is tried again, `c_bounce`).

A descent past a block of u cells leaves the clock `1 0 1 0 1^(u-2) 0 (10)^j`: ⌊(u-2)/4⌋ digits and a remainder of
(u-2) mod 4 ones (`descend_r1`, `descend_r2`, `descend_r3`, `descend_r0` of `DeviceRules.lean`, `descend_two` of
`TripRules.lean`).  It counts the answers B of the word on its left (`clk_step`), and when it is full it lets the head
out by one of the overflow rules `over_r*`.  The theorems `trip_u3` … `trip_u2` are the five classes of u.

Kernel only.
-/

namespace H133770

open TM

/-- `Run P st Q`: from A on the last cell (a 1) of the word `P 1`, the head comes out on the first cell right of the
word, in state `st`, with the word now `Q`, whatever lies right of the word. -/
def Run (P : Tape) (st : St) (Q : Tape) : Prop :=
  ∀ R : Tape, ∃ s, steps s (⟨P, cons true R, .A⟩ : Cfg St) = some ⟨Q, R, st⟩

/-- The word `P 1` answers a clock with B and leaves `Q`, after any number of answers C (each bounces off the
clock's first cell and the word, now `L 1`, is tried again). -/
inductive Rets : Tape → Tape → Prop
  | b {P Q : Tape} : Run P .B Q → Rets P Q
  | c {P L Q : Tape} : Run P .C (cons true L) → Rets L Q → Rets P Q

theorem rets_run {P Q : Tape} (h : Rets P Q) (R : Tape) :
    ∃ s, steps s (⟨P, cons true (cons true R), .A⟩ : Cfg St) = some ⟨Q, cons true R, .B⟩ := by
  induction h with
  | b hr => exact hr (cons true R)
  | c hr _ ih =>
    obtain ⟨s1, h1⟩ := hr (cons true R)
    obtain ⟨s2, h2⟩ := ih
    exact ⟨s1 + 1 + s2, steps_seq trans (steps_seq trans h1 (c_bounce _ R)) h2⟩

/-- A clock of m digits at zero, after 2^m answers B: full, the head on it in B. -/
theorem count (m : Nat) (T : Tape) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Rets (P i) (cons true (P (i + 1)))) :
    ∃ s, steps s (⟨P 0, cons true (clk m 0 T), .A⟩ : Cfg St)
      = some ⟨cons true (P (2 ^ m)), cons true (cons false (cons true (cons false (rep m G1 T)))), .B⟩ := by
  have pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have inv : ∀ k, k < 2 ^ m →
      ∃ s, steps s (⟨P 0, cons true (clk m 0 T), .A⟩ : Cfg St) = some ⟨cons true (P (k + 1)), clk m k T, .B⟩ := by
    intro k
    induction k with
    | zero => intro _; exact rets_run (h 0 pos) (cons false (cons true (cons false (grp m 0 T))))
    | succ k ih =>
      intro hk
      obtain ⟨s1, h1⟩ := ih (by omega)
      obtain ⟨s2, h2⟩ := clk_step m k (P (k + 1)) T hk
      obtain ⟨s3, h3⟩ := rets_run (h (k + 1) hk) (cons false (cons true (cons false (grp m (k + 1) T))))
      exact ⟨s1 + s2 + s3, steps_seq trans (steps_seq trans h1 h2) h3⟩
  obtain ⟨s, hs⟩ := inv (2 ^ m - 1) (by omega)
  have e1 : 2 ^ m - 1 + 1 = 2 ^ m := by omega
  rw [e1] at hs
  have e2 : grp m (2 ^ m - 1) T = rep m G1 T := grp_full m T
  unfold clk at hs; rw [e2] at hs
  exact ⟨s, hs⟩

/-- `1 (1111)^m X = (1111)^m 1 X`. -/
theorem rot1 (m : Nat) (X : Tape) :
    cons true (rep m [true, true, true, true] X) = rep m G0 (cons true X) :=
  rep_rotate m [true] G0 G0 rfl X

/-- A block of 4m+3 cells (remainder 1). -/
theorem trip_u3 (j m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Rets (P i) (cons true (P (i + 1)))) :
    Run (rep j [true, true] (cons false (cons true (cons true (cons true (rep m [true, true, true, true]
        (cons false (cons true (P 0))))))))) .B
      (cons true (rep j [false, true] (cons false (cons true (cons false (rep m [true, true, true, true]
        (cons true (cons false (cons true (P (2 ^ m))))))))))) := by
  intro R
  let T : Tape := cons true (cons false (rep j [true, false] R))
  have hd := descend_r1 j m (P 0) R
  have hd' : steps (2 * j + 4 * m + 12) ⟨rep j [true, true] (cons false (cons true (cons true (cons true
      (rep m [true, true, true, true] (cons false (cons true (P 0)))))))), cons true R, .A⟩
      = some ⟨P 0, cons true (clk m 0 T), .A⟩ := by
    unfold clk; rw [grp_zero]; exact hd
  obtain ⟨s, hs⟩ := count m T P h
  have ho := over_r1 j m (cons true (P (2 ^ m))) R
  exact ⟨_, steps_seq trans (steps_seq trans hd' hs) ho⟩

/-- A block of 4m+5 cells (remainder 3), any odd last block. -/
theorem trip_u5 (j m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Rets (P i) (cons true (P (i + 1)))) :
    Run (rep j [true, true] (cons false (cons true (cons true (cons true (cons true (cons true
        (rep m [true, true, true, true] (cons false (cons true (P 0))))))))))) .B
      (cons true (rep j [false, true] (cons false (cons true (cons true (cons true (cons true
        (rep m [true, true, true, true] (cons true (cons false (cons true (P (2 ^ m))))))))))))) := by
  intro R
  let T : Tape := cons true (cons true (cons true (cons false (rep j [true, false] R))))
  have hd := descend_r3 j m (P 0) R
  have hd' : steps (2 * j + 4 * m + 14) ⟨rep j [true, true] (cons false (cons true (cons true (cons true (cons true
      (cons true (rep m [true, true, true, true] (cons false (cons true (P 0)))))))))), cons true R, .A⟩
      = some ⟨P 0, cons true (clk m 0 T), .A⟩ := by
    unfold clk; rw [grp_zero, ← rot1]; exact hd
  obtain ⟨s, hs⟩ := count m T P h
  have ho := over_r3 j m (cons true (P (2 ^ m))) R
  exact ⟨_, steps_seq trans (steps_seq trans hd' hs) ho⟩

/-- A block of 4m+4 cells (remainder 2), a last block of 2j+3 cells: the block falls apart into single 1s. -/
theorem trip_u4 (j m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Rets (P i) (cons true (P (i + 1)))) :
    Run (rep (j + 1) [true, true] (cons false (cons true (cons true (cons true (cons true
        (rep m [true, true, true, true] (cons false (cons true (P 0)))))))))) .B
      (cons true (rep j [false, true] (cons false (cons true (cons false (cons true (cons false
        (rep m [true, false, true, false] (cons true (cons false (cons true (cons true (P (2 ^ m)))))))))))))) := by
  intro R
  let T : Tape := cons true (cons true (cons false (cons true (cons false (rep j [true, false] R)))))
  have hd := descend_r2 (j + 1) m (P 0) R
  have hd' : steps (2 * (j + 1) + 4 * m + 13) ⟨rep (j + 1) [true, true] (cons false (cons true (cons true (cons true
      (cons true (rep m [true, true, true, true] (cons false (cons true (P 0))))))))), cons true R, .A⟩
      = some ⟨P 0, cons true (clk m 0 T), .A⟩ := by
    unfold clk; rw [grp_zero, ← rot1]; exact hd
  obtain ⟨s, hs⟩ := count m T P h
  have ho := over_r2 j m (P (2 ^ m)) R
  exact ⟨_, steps_seq trans (steps_seq trans hd' hs) ho⟩

/-- A block of 4m+4 cells and a last block of one cell: the head leaves in C, the block one cell longer. -/
theorem trip_u4_end (m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ m → Rets (P i) (cons true (P (i + 1)))) :
    Run (cons false (cons true (cons true (cons true (cons true
        (rep m [true, true, true, true] (cons false (cons true (P 0))))))))) .C
      (cons true (cons true (cons true (cons true (cons true (rep m [true, true, true, true]
        (cons true (cons false (cons true (P (2 ^ m))))))))))) := by
  intro R
  let T : Tape := cons true (cons true (cons false R))
  have hd := descend_r2 0 m (P 0) R
  have hd' : steps (2 * 0 + 4 * m + 13) ⟨cons false (cons true (cons true (cons true
      (cons true (rep m [true, true, true, true] (cons false (cons true (P 0)))))))), cons true R, .A⟩
      = some ⟨P 0, cons true (clk m 0 T), .A⟩ := by
    unfold clk; rw [grp_zero, ← rot1]; exact hd
  obtain ⟨s, hs⟩ := count m T P h
  have ho := over_r2_end m (P (2 ^ m)) R
  exact ⟨_, steps_seq trans (steps_seq trans hd' hs) ho⟩

/-- `1 (1111)^m 1 1 1 X = (1111)^(m+1) X`. -/
theorem rot4 (m : Nat) (X : Tape) :
    cons true (rep m [true, true, true, true] (cons true (cons true (cons true X)))) = rep (m + 1) G0 X := by
  rw [rot1]
  exact (rep_app_comm m G0 X)

/-- A block of 4m+6 cells (remainder 0, m+1 digits), a last block of 2j+3 cells: the block is restored. -/
theorem trip_u6 (j m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ (m + 1) → Rets (P i) (cons true (P (i + 1)))) :
    Run (rep (j + 1) [true, true] (cons false (cons true (cons true (cons true (cons true (cons true (cons true
        (rep m [true, true, true, true] (cons false (cons true (P 0)))))))))))) .B
      (cons true (rep j [false, true] (cons false (cons true (cons false (cons true
        (rep (m + 1) [true, true, true, true] (cons true (cons false (cons true (P (2 ^ (m + 1))))))))))))) := by
  intro R
  let T : Tape := cons false (cons true (cons false (rep j [true, false] R)))
  have hd := descend_r0 (j + 1) m (P 0) R
  have hd' : steps (2 * (j + 1) + 4 * m + 15) ⟨rep (j + 1) [true, true] (cons false (cons true (cons true (cons true
      (cons true (cons true (cons true (rep m [true, true, true, true] (cons false (cons true (P 0))))))))))), cons true R, .A⟩
      = some ⟨P 0, cons true (clk (m + 1) 0 T), .A⟩ := by
    unfold clk; rw [grp_zero, ← rot4]; exact hd
  obtain ⟨s, hs⟩ := count (m + 1) T P h
  have ho := over_r0 j (m + 1) (P (2 ^ (m + 1))) R
  exact ⟨_, steps_seq trans (steps_seq trans hd' hs) ho⟩

/-- A block of 4m+6 cells and a last block of one cell: the head leaves in C, the block one cell shorter. -/
theorem trip_u6_end (m : Nat) (P : Nat → Tape) (h : ∀ i, i < 2 ^ (m + 1) → Rets (P i) (cons true (P (i + 1)))) :
    Run (cons false (cons true (cons true (cons true (cons true (cons true (cons true
        (rep m [true, true, true, true] (cons false (cons true (P 0))))))))))) .C
      (cons true (cons true (cons false (rep (m + 1) [true, true, true, true]
        (cons true (cons false (cons true (P (2 ^ (m + 1)))))))))) := by
  intro R
  let T : Tape := cons false R
  have hd := descend_r0 0 m (P 0) R
  have hd' : steps (2 * 0 + 4 * m + 15) ⟨cons false (cons true (cons true (cons true
      (cons true (cons true (cons true (rep m [true, true, true, true] (cons false (cons true (P 0)))))))))), cons true R, .A⟩
      = some ⟨P 0, cons true (clk (m + 1) 0 T), .A⟩ := by
    unfold clk; rw [grp_zero, ← rot4]; exact hd
  obtain ⟨s, hs⟩ := count (m + 1) T P h
  have ho := over_r0_end (m + 1) (P (2 ^ (m + 1))) R
  exact ⟨_, steps_seq trans (steps_seq trans hd' hs) ho⟩

/-- A block of two cells (a clock with no digit: one answer B), a last block of 2j+3 cells: the block is restored. -/
theorem trip_u2 (j : Nat) (P0 P1 : Tape) (h : Rets P0 (cons true P1)) :
    Run (rep (j + 1) [true, true] (cons false (cons true (cons true (cons false (cons true P0)))))) .B
      (cons true (rep j [false, true] (cons false (cons true (cons false (cons true
        (rep 0 [true, true, true, true] (cons true (cons false (cons true P1)))))))))) := by
  intro R
  let T : Tape := cons false (cons true (cons false (rep j [true, false] R)))
  have hd := descend_two (j + 1) P0 R
  obtain ⟨s, hs⟩ := count 0 T (fun i => if i = 0 then P0 else P1) (by
    intro i hi
    have : i = 0 := by simpa using hi
    subst this; exact h)
  have ho := over_r0 j 0 P1 R
  exact ⟨_, steps_seq trans (steps_seq trans hd hs) ho⟩

/-- A block of two cells and a last block of one cell: the head leaves in C. -/
theorem trip_u2_end (P0 P1 : Tape) (h : Rets P0 (cons true P1)) :
    Run (cons false (cons true (cons true (cons false (cons true P0))))) .C
      (cons true (cons true (cons false (rep 0 [true, true, true, true] (cons true (cons false (cons true P1))))))) := by
  intro R
  let T : Tape := cons false R
  have hd := descend_two 0 P0 R
  obtain ⟨s, hs⟩ := count 0 T (fun i => if i = 0 then P0 else P1) (by
    intro i hi
    have : i = 0 := by simpa using hi
    subst this; exact h)
  have ho := over_r0_end 0 P1 R
  exact ⟨_, steps_seq trans (steps_seq trans hd hs) ho⟩

end H133770
