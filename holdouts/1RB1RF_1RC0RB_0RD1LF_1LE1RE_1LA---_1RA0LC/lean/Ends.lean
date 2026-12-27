import Chain
import EndRules

/-!
# Two ways the run can end

Tapes `L (10)^p D> 0 (10)^r R`: a run of `p` pairs left of the head, `r` pairs right of it.  Each inner cycle uses
two pairs of both runs, so the two runs can be used up at the same moment.  That moment can decide the machine:

* `match_halts`: only blank on the left, `p = r` odd, and the separator `1` and another pair behind the right run:
  the machine halts, whatever follows on the right.
* `match_halts_below`: the same with a separator `0` and a run of at least `2r + 2` pairs below on the left.
* `loop_never`: `1 A> (10)^m` on an otherwise blank tape never halts (it gains three pairs each time round).
* `match_even_never`, `match_odd_never`: only blank on the left, nothing behind the right run, and `p = r` (even) or
  `p = r + 1` (`r` odd): the machine reaches that loop and never halts.
-/

namespace H131324

open TM

theorem Reach.halts {a b : Config} (h : Reach a b) (hb : Halts trans b) : Halts trans a :=
  let ⟨n, hn⟩ := h
  let ⟨m, c, hm, hc⟩ := hb
  ⟨n + m, c, steps_seq trans hn hm, hc⟩

/-- Every run length is defined. -/
def Forever (c : Config) : Prop := ∀ n, ∃ c', steps n c = some c'

theorem Forever.never {c : Config} (h : Forever c) : ¬ Halts trans c := not_halts_of_forall trans h

theorem Reach.forever {a b : Config} (h : Reach a b) (hb : Forever b) : Forever a := by
  obtain ⟨n, hn⟩ := h
  apply forall_of_unbounded trans (fun m => ∃ d, m = n + d)
  · exact fun m => ⟨n + m, by omega, m, rfl⟩
  · rintro m ⟨d, rfl⟩
    obtain ⟨c, hc⟩ := hb d
    exact ⟨c, steps_seq trans hn hc⟩

/-- The tape `L (10)^p D> 0 (10)^r R`. -/
def F (L R : Tape) (p r : Nat) : Config := ⟨rep p [false, true] L, cons false (rep r [true, false] R), .D⟩

/-- The frame of the inner cycles with any tape on the right: `L (10)^p 1^(8u+4) C>1 0 0 (10)^r R`. -/
def G (L R : Tape) (p u r : Nat) : Config :=
  ⟨rep (2 * u + 1) [true, true, true, true] (rep p [false, true] L),
   cons true (cons false (cons false (rep r [true, false] R))), .C⟩

theorem frame' (L R : Tape) (p r : Nat) : Reach (F L R (p + 2) (r + 1)) (G L R p 0 r) := ⟨_, frame p r L R⟩

theorem cycR' (L R : Tape) (p u r : Nat) : Reach (G L R (p + 2) u (r + 2)) (G L R p (u + 1) r) :=
  reach_of (cycR p r u L R) (by
    unfold G
    rw [L8, show 2 * u + 1 + 2 = 2 * (u + 1) + 1 by omega])

theorem cycRN (L R : Tape) (t : Nat) : ∀ p u r, Reach (G L R (p + 2 * t) u (r + 2 * t)) (G L R p (u + t) r) := by
  induction t with
  | zero => intro p u r; exact ⟨0, rfl⟩
  | succ t ih =>
    intro p u r
    rw [show p + 2 * (t + 1) = (p + 2 * t) + 2 by omega, show r + 2 * (t + 1) = (r + 2 * t) + 2 by omega]
    have h := ih p (u + 1) r
    rw [show u + 1 + t = u + (t + 1) by omega] at h
    exact (cycR' L R (p + 2 * t) u (r + 2 * t)).join h

/-- From two runs to the frame in which `p` and `r` pairs are left of them. -/
theorem runs (L R : Tape) (p r t : Nat) : Reach (F L R (p + 2 * t + 2) (r + 2 * t + 1)) (G L R p t r) := by
  have h := cycRN L R t p 0 r
  rw [Nat.zero_add] at h
  exact (frame' L R (p + 2 * t) (r + 2 * t)).join h

/-! ## Halting -/

/-- `t` pairs written as `(1010)^n`. -/
theorem pairs (n : Nat) (Z : Tape) : rep n [true, false, true, false] Z = rep (2 * n) [true, false] Z :=
  rep_double n [true, false] Z

/-- Both runs are used up at the separator `1`: one run of `4t + 6` pairs is left, followed by `0 1 1`. -/
theorem meet' (L R : Tape) (t : Nat) :
    Reach (F (cons false (cons false L)) (cons true (cons true R)) (2 * t + 3) (2 * t + 3))
      (F (cons false L) (cons false (cons true (cons true R))) 0 (4 * t + 6)) := by
  have a := runs (cons false (cons false L)) (cons true (cons true R)) 1 2 t
  rw [show 1 + 2 * t + 2 = 2 * t + 3 by omega, show 2 + 2 * t + 1 = 2 * t + 3 by omega] at a
  refine a.join (reach_of (meet t L (cons true R)) ?_)
  have e := rep_app_comm (4 * t + 2) [true, false] (cons false (cons true (cons true R)))
  unfold F
  rw [pairs, show 2 * (2 * t + 1) = 4 * t + 2 by omega]
  show (⟨_, cons false (app [true, false] (app [true, false] (app [true, false]
    (rep (4 * t + 2) [true, false] (app [true, false] (cons false (cons true (cons true R)))))))), _⟩ : Config) = _
  rw [e]
  rfl

/-- The machine stops in state E on a `1`. -/
theorem stop (l r : Tape) : Halts trans ⟨l, cons true r, .E⟩ := ⟨0, _, rfl, rfl⟩

/-- Only blank on the left, both runs equal to `2t + 3` pairs, a separator `1` and a `1` behind: the machine halts. -/
theorem match_halts (R : Tape) (t : Nat) :
    Halts trans (F blank (cons true (cons true R)) (2 * t + 3) (2 * t + 3)) := by
  have a := meet' blank R t
  rw [cons_false_blank, cons_false_blank] at a
  have h := carry_halt (4 * t + 4) blank R
  rw [cons_false_blank, cons_false_blank] at h
  exact a.halts (Reach.halts ⟨_, h⟩ (stop _ R))

/-- The same with `L (10)^n 0` on the left, `n ≥ 4t + 8`: the machine halts. -/
theorem match_halts_below (L R : Tape) (t m : Nat) :
    Halts trans (F (cons false (rep (m + 4 * t + 8) [false, true] L)) (cons true (cons true R)) (2 * t + 3) (2 * t + 3)) := by
  have a := meet' (cons true (rep (m + 4 * t + 7) [false, true] L)) R t
  have b := runs L (cons false (cons true (cons true R))) (m + 2) 1 (2 * t + 2)
  rw [show m + 2 + 2 * (2 * t + 2) + 2 = m + 4 * t + 8 by omega, show 1 + 2 * (2 * t + 2) + 1 = 4 * t + 6 by omega] at b
  exact a.halts (b.halts (Reach.halts ⟨_, frame_halt m (2 * t + 2) L R⟩ (stop _ R)))

/-! ## Never halting -/

/-- The endless loop `1 A> (10)^m`. -/
def Loop (m : Nat) : Config := ⟨cons true blank, rep m [true, false] blank, .A⟩

theorem pair_end (m : Nat) : cons true (rep m [false, true] (cons false (cons true blank))) = rep (m + 2) [true, false] blank := by
  have h := rep_rotate m [true] [false, true] [true, false] rfl (cons false (cons true blank))
  simp only [app] at h
  rw [h, ← rep_app_comm (m + 1) [true, false] blank, ← rep_app_comm m [true, false] (app [true, false] blank)]
  simp only [app, cons_false_blank]

theorem loop_next (m : Nat) : steps (4 * m + 11) (Loop m) = some (Loop (m + 3)) := by
  rw [Loop, loop m, pair_end]
  rfl

theorem loop_forever (m : Nat) : Forever (Loop m) := by
  apply forall_of_unbounded trans (fun n => ∃ k, steps n (Loop m) = some (Loop k))
  · intro n
    induction n with
    | zero => exact ⟨0, Nat.le_refl 0, m, rfl⟩
    | succ n ih =>
      obtain ⟨a, ha, k, hk⟩ := ih
      exact ⟨a + (4 * k + 11), by omega, k + 3, steps_seq trans hk (loop_next k)⟩
  · rintro n ⟨k, hk⟩
    exact ⟨_, hk⟩

theorem loop_never (m : Nat) : ¬ Halts trans (Loop m) := (loop_forever m).never

theorem pairs_blank (n k : Nat) : rep n [true, false] (rep k [true, false] blank) = rep (n + k) [true, false] blank :=
  (rep_add n k [true, false] blank).symm

theorem last_pair : cons true blank = rep 1 [true, false] blank := by
  show cons true blank = cons true (cons false blank)
  rw [cons_false_blank]

/-- Nothing behind the right run, both runs of `2t + 2` pairs: the machine never halts. -/
theorem match_even_never (t : Nat) : ¬ Halts trans (F blank blank (2 * t + 2) (2 * t + 2)) := by
  have a := runs blank blank 0 1 t
  rw [show 0 + 2 * t + 2 = 2 * t + 2 by omega, show 1 + 2 * t + 1 = 2 * t + 2 by omega] at a
  refine (a.forever (Reach.forever (b := Loop (2 + (4 * t + 2 + 5))) ⟨24 * t + 49, ?_⟩ (loop_forever _))).never
  have h := into_loop1 t
  rw [last_pair, pairs] at h
  unfold G
  show steps _ ⟨_, cons true (cons false (cons false (rep 1 [true, false] blank))), _⟩ = _
  refine h.trans ?_
  show some (⟨_, rep 2 [true, false] (rep (2 * (2 * t + 1)) [true, false] (rep 5 [true, false] blank)), _⟩ : Config) = _
  rw [pairs_blank, pairs_blank, show 2 * (2 * t + 1) = 4 * t + 2 by omega, Loop, last_pair]

/-- Nothing behind the right run, runs of `2t + 2` and `2t + 1` pairs: the machine never halts. -/
theorem match_odd_never (t : Nat) : ¬ Halts trans (F blank blank (2 * t + 2) (2 * t + 1)) := by
  have a := runs blank blank 0 0 t
  rw [show 0 + 2 * t + 2 = 2 * t + 2 by omega, show 0 + 2 * t + 1 = 2 * t + 1 by omega] at a
  refine (a.forever (Reach.forever (b := Loop (2 + (4 * t + 2 + 2))) ⟨24 * t + 29, ?_⟩ (loop_forever _))).never
  have h := into_loop0 t
  rw [pairs] at h
  unfold G
  show steps _ ⟨_, cons true (cons false (cons false blank)), _⟩ = _
  rw [cons_false_blank, cons_false_blank]
  refine h.trans ?_
  rw [last_pair]
  show some (⟨_, rep 2 [true, false] (rep (2 * (2 * t + 1)) [true, false] (rep 2 [true, false] blank)), _⟩ : Config) = _
  rw [pairs_blank, pairs_blank, show 2 * (2 * t + 1) = 4 * t + 2 by omega, Loop, last_pair]

end H131324
