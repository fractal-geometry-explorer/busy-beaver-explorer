import Thirds

/-! # A restart with a buffer of 2 mod 3 zeros halts

Written by hand.  At the event (x, q) with x = 4 + 2^(q+1) s, s even, the pass does not end: it leaves a wall of pairs, a
buffer of s + 1 zeros, and behind it the event (1, 2), where the run from blank tape has been after 13 steps (`restart_to`).
So the machine replays its own run in front of the wall.  The run takes its new cells on the left by threes, always in
state E (`Thirds.lean`).  If s + 2 = 3m, the cell after m such visits is the last 1 of the wall, and the machine halts there,
provided the run needs more than 3m cells at all.  It does if it came to (x, q) with more than m passes. -/

namespace H161169

open TM Thirds

/-- **A restart.**  The new run stands at the event (1, 2), with s + 1 zeros and then a wall `(10)^(a+1)` on its left. -/
theorem restart_to (L : Tape) (q h : Nat) (hq : 1 ≤ q) : ∃ W,
    RG (ev (cons false (cons false (cons false L))) (4 + 2 ^ (q + 1) * (2 * h)) q)
      (ev (rep (2 * h + 2) [false] (cons true W)) 1 2) 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  generalize hp : 2 ^ (q' + 1 + 1) * (2 * h) = p
  have h1 := ev_sweep L (1 + p) q'
  obtain ⟨a, -, h2⟩ := fr_resets (2 * h) blank L (q' + 1 + 1) 0 0
  rw [hp] at h2
  have e1 : 1 + p + 3 = 4 + p := by omega
  have e2 : 1 + p + 2 = 3 + p := by omega
  have e3 : 0 + (q' + 1 + 1) = q' + 2 := by omega
  rw [e1, e2] at h1
  rw [e3] at h2
  have h3 := fr_cycles (h + 1) L (sep (prs 0 blank)) a 0 1
  have e4 : 1 + 2 * (h + 1) = 3 + 2 * h := by omega
  rw [e4] at h3
  have h4 := restart h (rep (a + (h + 1)) [false, true] L)
  refine ⟨rep (a + (h + 1)) [false, true] L, RG.go (m := 0) (RG.go (RG.go h1 h2) h3) ?_⟩
  have e5 : 0 + (h + 1) = h + 1 := by omega
  rw [e5]
  refine RG.of (n := 11) (h4.trans ?_)
  have e6 : ∀ (n : Nat) (T : Tape), rep n [false, false] T = rep (2 * n) [false] T := fun n T => by
    rw [rep_double_word]; rfl
  have e7 : ∀ T : Tape, cons false (rep (2 * h) [false] (cons false T)) = rep (2 * h + 2) [false] T := fun T => by
    have e8 : rep (2 * h) [false] (cons false T) = rep (2 * h + 1) [false] T := rep_app_comm (2 * h) [false] T
    rw [e8]; rfl
  have e9 := e7 (cons true (rep (a + (h + 1)) [false, true] L))
  rw [← e6] at e9
  show some (_ : Config) = _
  unfold ev
  rw [← e9]
  rfl

/-- The run from blank tape is at the event (1, 2) after 13 steps. -/
theorem start_one : steps 13 init = some (ev blank 1 2) := by
  have h : fsteps 13 (FCfg.blank .A) = some ⟨[false, false, false, false, false, true], [], .C⟩ := by decide +kernel
  exact blank_reaches trans h

/-- From the event (1, 2) to the event (11, 3), with 15 cells taken on the left. -/
theorem one_eleven (L : Tape) : steps 1951 (ev (zs 5 L) 1 2) = some (ev L 11 3) := by
  have h : bsteps trans 1951 ([false, false, false, false, false, true] ++ List.replicate 15 false, List.replicate 40 false, .C) =
      some ([false, false, false, false, false, false] ++ (List.replicate 11 [false, true]).flatten,
        List.replicate 33 false, .C) := by decide +kernel
  have h1 := bsteps_spec trans 1951 h L blank
  have hb : ∀ n, app (List.replicate n false) blank = blank := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => show cons false (app (List.replicate n false) blank) = _; rw [ih, cons_false_blank]
  rw [hb, hb] at h1
  exact h1

/-- The words of the event (11, 3) are in the certificate. -/
theorem inv_eleven : Inv ([false, false, false, false, false, false] ++ (List.replicate 11 [false, true]).flatten) blank .C := by
  have hb : ∀ i, drop i blank = blank := fun i => rfl
  refine ⟨by decide +kernel, fun i => ?_, fun i => ?_⟩
  · by_cases hi : i < 28
    · have : ∀ i, i < 28 → gramsL.contains (lw 6 (([false, false, false, false, false, false] ++
          (List.replicate 11 [false, true]).flatten).drop (i + 1))) = true := by decide +kernel
      exact this i hi
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; decide +kernel
  · rw [hb]; decide +kernel

/-- **A restart with 3m - 1 zeros halts**, if the run came there from the event (11, 3) with k + 5 > m visits to new cells
(k passes, if they are all complete). -/
theorem restart_halts (k q h m : Nat) (hq : 1 ≤ q) (hm : 2 * h + 2 = 3 * (m + 5)) (hk : m < k)
    (hrun : ∀ L, RG (ev (zs k L) 11 3) (ev L (4 + 2 ^ (q + 1) * (2 * h)) q) 0) : HaltsFromBlank := by
  have hz : ∀ k, zs k blank = blank := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show app _ (zs k blank) = _; rw [ih]; exact blank3
  -- the run from blank tape comes to the restart, and the restart to the copy
  have h1 := hrun blank
  rw [hz] at h1
  obtain ⟨W, h2⟩ := restart_to blank q h hq
  rw [blank3] at h2
  have e1 : rep (2 * h + 2) [false] (cons true W) = zs 5 (zs m (cons true W)) := by
    rw [hm]
    have e : ∀ n T, rep (3 * n) [false] T = zs n T := by
      intro n T
      induction n with
      | zero => rfl
      | succ n ih =>
        have : 3 * (n + 1) = 3 + 3 * n := by omega
        rw [this, rep_add, ih]; rfl
    have e' : zs (m + 5) (cons true W) = zs (5 + m) (cons true W) := by rw [Nat.add_comm]
    rw [e, e']; exact rep_add 5 m _ _
  rw [e1] at h2
  have h3 := RG.go (RG.go (RG.go (RG.of start) h1) h2) (RG.of (one_eleven (zs m (cons true W))))
  -- the copy halts
  obtain ⟨n, -, hn⟩ := hrun ones
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d + 1 := ⟨k - m - 1, by omega⟩
  obtain ⟨a, c, ha, hc⟩ := copy_halts (4 + 2 ^ (q + 1) * (2 * h)) q (by omega) W n m d _ _ _ inv_eleven hn
  obtain ⟨b, -, hb⟩ := h3
  exact ⟨b + a, c, steps_seq trans hb ha, hc⟩

/-- **The predicted halt.**  If the run comes from (11, 3) to the event (2270368501379637188, 3) with more than
47,299,343,778,742,437 visits to new cells on the left, the machine halts. -/
theorem last_restart_halts (k : Nat) (hk : 47299343778742437 < k)
    (hrun : ∀ L, RG (ev (zs k L) 11 3) (ev L 2270368501379637188 3) 0) : HaltsFromBlank :=
  restart_halts k 3 70949015668113662 47299343778742437 (by decide) (by decide) hk hrun

end H161169
