import UsedUp

/-!
# The right run is used up first

`F L R p r` is the tape `L (10)^p D> 0 (10)^r R`.  Here the right run is the shorter one, and behind it stand nothing or
one last run of `s ≥ 1` pairs (`N s` is a separator `0` and that run, `O s` a separator `1` and that run).  With enough
pairs on the left:

| behind | `r` | `s` | left run | right side |
|---|---|---|---|---|
| nothing | odd | | `p - r - 2` | `(10)^(2r+4)` |
| nothing | even | | `p - r - 1` | `(10)^(2r+5)` |
| `0 (10)^s` | odd | | `p - r - 3` | `(10)^(2r+s+6)` |
| `0 (10)^s` | even | odd | `p - r - s - 4` | `(10)^(2r+2s+11)` |
| `0 (10)^s` | even | even | `p - r - s - 5` | `(10)^(2r+2s+10)` |
| `1 (10)^s` | even | | `p - r - 3` | `(10)^(2r+s+6)` |
| `1 (10)^s` | odd | `≥ 3` | `(10)^(p-r-2) 1^(4r+5) (10)^(s-2)` | `(10)^11` |

The first two rows are the steps of a doubling chain.  `L` is any tape: nothing further left is read.
-/

namespace H131324

open TM

/-- A separator `0` and a last run. -/
abbrev N (s : Nat) : Tape := cons false (rep s [true, false] blank)

/-- A separator `1` and a last run. -/
abbrev O (s : Nat) : Tape := cons true (rep s [true, false] blank)

theorem from_blank (L : Tape) (p u : Nat) : Reach (G L blank (p + 2) u 0) (F L blank (p + 1) (4 * u + 6)) := by
  have h := right_even p u L
  rw [quads, pair_end] at h
  have e : G L blank (p + 2) u 0
      = ⟨rep (2 * u + 1) [true, true, true, true] (rep (p + 2) [false, true] L), cons true blank, .C⟩ := by
    show (⟨_, cons true (cons false (cons false blank)), _⟩ : Config) = _
    rw [cons_false_blank, cons_false_blank]
  rw [e]
  exact ⟨_, h⟩

theorem from_blank1 (L : Tape) (p u : Nat) : Reach (G L blank (p + 2) u 1) (F L blank (p + 1) (4 * u + 9)) := by
  have h := right_odd p u L
  rw [quads, shift, last_pair] at h
  refine ⟨_, h.trans ?_⟩
  show some (⟨_, cons false (rep 2 [true, false] (rep (4 * u + 2 + 1) [true, false] (rep 4 [true, false] blank))), _⟩ :
    Config) = _
  rw [pairs_blank, pairs_blank, show 2 + (4 * u + 2 + 1 + 4) = 4 * u + 9 by omega]
  rfl

/-- A step of a doubling chain, `r = 2t + 1`. -/
theorem chain_step_odd (L : Tape) (p t : Nat) :
    Reach (F L blank (p + 2 * t + 4) (2 * t + 1)) (F L blank (p + 1) (4 * t + 6)) := by
  have a := runs L blank (p + 2) 0 t
  rw [show p + 2 + 2 * t + 2 = p + 2 * t + 4 by omega, Nat.zero_add] at a
  exact a.join (from_blank L p t)

/-- A step of a doubling chain, `r = 2t + 2`. -/
theorem chain_step_even (L : Tape) (p t : Nat) :
    Reach (F L blank (p + 2 * t + 4) (2 * t + 2)) (F L blank (p + 1) (4 * t + 9)) := by
  have a := runs L blank (p + 2) 1 t
  rw [show p + 2 + 2 * t + 2 = p + 2 * t + 4 by omega, show 1 + 2 * t + 1 = 2 * t + 2 by omega] at a
  exact a.join (from_blank1 L p t)

/-- `r = 2t + 1` and `0 (10)^(s+1)` behind. -/
theorem over0_odd' (L : Tape) (p t s : Nat) :
    Reach (F L (N (s + 1)) (p + 2 * t + 5) (2 * t + 1)) (F L blank (p + 1) (4 * t + s + 9)) := by
  have a := runs L (N (s + 1)) (p + 3) 0 t
  rw [show p + 3 + 2 * t + 2 = p + 2 * t + 5 by omega, Nat.zero_add] at a
  have h := over0_even p s t L
  rw [pairs, last_pair] at h
  refine a.join ⟨_, h.trans ?_⟩
  show some (⟨_, cons false (rep 4 [true, false] (rep (2 * (2 * t + 1)) [true, false] (rep 1 [true, false]
    (rep s [true, false] (rep 2 [true, false] blank))))), _⟩ : Config) = _
  rw [pairs_blank, pairs_blank, pairs_blank, pairs_blank,
    show 4 + (2 * (2 * t + 1) + (1 + (s + 2))) = 4 * t + s + 9 by omega]
  rfl

/-- With `0 (10)^(s+1)` behind one last pair, the inner cycles go on in a run of `s + 3` pairs. -/
theorem go_on (L : Tape) (p u s : Nat) : Reach (G L (N (s + 1)) (p + 2) u 1) (G L blank p (u + 1) (s + 3)) := by
  have h := over0_odd p s u L
  rw [L8, last_pair] at h
  refine ⟨_, h.trans ?_⟩
  show some (⟨_, cons true (cons false (cons false (rep 1 [true, false] (rep s [true, false] (rep 2 [true, false] blank))))),
    _⟩ : Config) = _
  rw [pairs_blank, pairs_blank, show 1 + (s + 2) = s + 3 by omega, show 2 * u + 1 + 2 = 2 * (u + 1) + 1 by omega]
  rfl

/-- `r = 2t + 2` and `0 (10)^(2w+1)` behind. -/
theorem over0_even_odd (L : Tape) (p t w : Nat) :
    Reach (F L (N (2 * w + 1)) (p + 2 * t + 2 * w + 8) (2 * t + 2)) (F L blank (p + 1) (4 * t + 4 * w + 17)) := by
  have a := runs L (N (2 * w + 1)) (p + 2 * w + 6) 1 t
  rw [show p + 2 * w + 6 + 2 * t + 2 = p + 2 * t + 2 * w + 8 by omega, show 1 + 2 * t + 1 = 2 * t + 2 by omega] at a
  have b := cycRN L blank (w + 1) (p + 2) (t + 1) 1
  rw [show p + 2 + 2 * (w + 1) = p + 2 * w + 4 by omega, show 1 + 2 * (w + 1) = 2 * w + 3 by omega] at b
  have c := from_blank1 L p (t + 1 + (w + 1))
  rw [show 4 * (t + 1 + (w + 1)) + 9 = 4 * t + 4 * w + 17 by omega] at c
  exact a.join ((go_on L (p + 2 * w + 4) t (2 * w)).join (b.join c))

/-- `r = 2t + 2` and `0 (10)^(2w+2)` behind. -/
theorem over0_even_even (L : Tape) (p t w : Nat) :
    Reach (F L (N (2 * w + 2)) (p + 2 * t + 2 * w + 10) (2 * t + 2)) (F L blank (p + 1) (4 * t + 4 * w + 18)) := by
  have a := runs L (N (2 * w + 2)) (p + 2 * w + 8) 1 t
  rw [show p + 2 * w + 8 + 2 * t + 2 = p + 2 * t + 2 * w + 10 by omega, show 1 + 2 * t + 1 = 2 * t + 2 by omega] at a
  have b := cycRN L blank (w + 2) (p + 2) (t + 1) 0
  rw [show p + 2 + 2 * (w + 2) = p + 2 * w + 6 by omega, show 0 + 2 * (w + 2) = 2 * w + 1 + 3 by omega] at b
  have c := from_blank L p (t + 1 + (w + 2))
  rw [show 4 * (t + 1 + (w + 2)) + 6 = 4 * t + 4 * w + 18 by omega] at c
  exact a.join ((go_on L (p + 2 * w + 6) t (2 * w + 1)).join (b.join c))

/-- `r = 2t + 2` and `1 (10)^(s+1)` behind. -/
theorem over1_even' (L : Tape) (p t s : Nat) :
    Reach (F L (O (s + 1)) (p + 2 * t + 6) (2 * t + 2)) (F L blank (p + 1) (4 * t + s + 11)) := by
  have a := runs L (O (s + 1)) (p + 4) 1 t
  rw [show p + 4 + 2 * t + 2 = p + 2 * t + 6 by omega, show 1 + 2 * t + 1 = 2 * t + 2 by omega] at a
  have h := over1_odd p s t L
  rw [quads, pair_end, shift] at h
  refine a.join ⟨_, h.trans ?_⟩
  show some (⟨_, cons false (rep 5 [true, false] (rep (4 * t + 2 + 1) [true, false] (rep (s + 1 + 2) [true, false] blank))),
    _⟩ : Config) = _
  rw [pairs_blank, pairs_blank, show 5 + (4 * t + 2 + 1 + (s + 1 + 2)) = 4 * t + s + 11 by omega]
  rfl

/-- `r = 2t + 1` and `1 (10)^(s+3)` behind: a separator `1^(8t+9)` is left behind and a new chain starts at `(10)^11`. -/
theorem over1_odd' (L : Tape) (p t s : Nat) :
    Reach (F L (O (s + 3)) (p + 2 * t + 4) (2 * t + 1))
      (F (ones (4 * t + 4) (cons true (rep p [false, true] L))) blank (s + 1) 11) := by
  have a := runs L (O (s + 3)) (p + 2) 0 t
  rw [show p + 2 + 2 * t + 2 = p + 2 * t + 4 by omega, Nat.zero_add] at a
  refine a.join (reach_of (over1_even (p + 1) s t L) ?_)
  rw [quad, last_pair]
  have e := rep_app_comm (4 * t + 2) [true, true] (cons false (cons true (rep p [false, true] L)))
  show (⟨rep (s + 1) [false, true] (cons true (app [true, true] (rep (2 * (2 * t + 1)) [true, true]
    (app [true, true] (cons false (cons true (rep p [false, true] L))))))),
    cons false (rep 10 [true, false] (rep 1 [true, false] blank)), _⟩ : Config) = _
  rw [pairs_blank, show 2 * (2 * t + 1) = 4 * t + 2 by omega, e]
  rfl

end H131324
