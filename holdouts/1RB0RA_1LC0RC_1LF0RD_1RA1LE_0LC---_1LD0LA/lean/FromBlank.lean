import Forever

/-! # The machine's own run enters the odometer

From blank tape the machine reaches, after 2,244,487 steps (the start of sweep 576), a tape of the form `S00` with a
long block of 31.  So `forever` applies to the run from blank tape: the low part goes round its 64-sweep cycle for ever,
or the head is lost beyond the long block at some arrival; and if the machine halts, it has first been lost there.

The first part (`start_run`) is evaluated by compiled code (`native_decide`), the rest is checked by Lean's kernel. -/

namespace H26127

open TM

/-- n copies of the cells w. -/
def reps (n : Nat) (w : List Bool) : List Bool := (List.replicate n w).flatten

theorem app_reps (n : Nat) (w : List Bool) (T : Tape) : app (reps n w) T = rep n w T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reps, List.replicate_succ, List.flatten_cons, ← app_app, rep_succ]
    exact congrArg (app w) ih

theorem app_blanks : ∀ {l : List Bool}, l.all (!·) = true → app l blank = blank
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, app_blanks (l := l) h.2, h.1, cons_false_blank]

/-- What lies behind the long block at the start of sweep 576: `1 6 1 7 01 3 1 1 111 2 01 6 1 1 1111`. -/
def far576 : List Bool :=
  [true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false,
   true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true,
   false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true,
   true, false, true, true, true, true, true, false, true, true, false, true, true, false, true, false, true, true,
   false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, false,
   true, true, true, true, true, true]

/-- The tape at the start of sweep 576, as cells. -/
def cells576 : List Bool :=
  reps 288 [false, true, true, false, true, true] ++ ([true, false, true, true, false, true, true, false, true, true,
   false, true, true, false, true, true, true, true, true] ++ (reps 76 [false, true, true, false, true, true] ++
  ([false, true, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true] ++
  (reps 10 [false, true, true, false, true, true] ++ ([false, true, true, true, false, true, true, false, true, true,
   false, true, true, false, true, true, false, true, true, true, true, true] ++
  (reps 10 [false, true, true] ++ (reps 21 [false, true, true] ++ far576)))))))

theorem start_run : (match fsteps 2244487 (FCfg.blank .A) with
    | some c => c.l.all (!·) && ((c.r.take cells576.length == cells576) && (c.r.drop cells576.length).all (!·)) && (c.st == .D)
    | none => false) = true := by native_decide

theorem cells576_eq : app cells576 blank = (S00 286 74 10 (rep 21 [false, true, true] (app far576 blank))).r := by
  simp only [cells576, ← app_app, app_reps, S00, Nat.reduceAdd, app_cons, app_nil]

/-- After 2,244,487 steps from blank tape the machine is at the start of the cycle. -/
theorem start : steps 2244487 init = some (S00 286 74 10 (rep 21 [false, true, true] (app far576 blank))) := by
  have h := start_run
  cases e : fsteps 2244487 (FCfg.blank .A) with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    obtain ⟨l, r, q⟩ := c
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := h
    have h4 : app r blank = app cells576 blank := by
      have : r = cells576 ++ r.drop cells576.length := by
        have := List.take_append_drop cells576.length r
        rw [h2] at this; exact this.symm
      rw [this, ← app_app, app_blanks h3]
    have := blank_reaches trans e
    show TM.steps trans _ _ = _
    rw [this]
    show some (⟨app l blank, app r blank, .D⟩ : Config) = _
    rw [app_blanks h1, h4, cells576_eq]
    rfl

/-- **The run from blank tape.**  Either the head is lost beyond the long block at some arrival (it halts there or runs
there for ever), or the low part goes round its cycle for ever: for every m there is a later time t at which the tape
is `S00` with n0 = 576 + 64 m and n2 = 153 + 16 m. -/
theorem run_from_blank : Lost init ∨ ∀ m, ∃ t n' Y', m ≤ t ∧
    steps t init = some (S00 (286 + 32 * m) (74 + 8 * m) 10 (rep n' [false, true, true] Y')) := by
  rcases forever 286 74 21 (app far576 blank) (by omega) with h | h
  · exact .inl (h.back start)
  · refine .inr fun m => ?_
    obtain ⟨t, n', Y', h1, _, h2⟩ := h m
    exact ⟨2244487 + t, n', Y', by omega, steps_seq trans start h2⟩

/-- If the machine halts from blank tape, the head has first been lost beyond the long block. -/
theorem lost_of_haltsFromBlank (h : HaltsFromBlank) : Lost init := by
  refine run_from_blank.resolve_right fun hf => not_halts_of_forall trans (fun m => ?_) h
  obtain ⟨t, _, _, h1, h2⟩ := hf m
  obtain ⟨j, rfl⟩ : ∃ j, t = m + j := ⟨t - m, by omega⟩
  exact steps_le trans h2

end H26127
