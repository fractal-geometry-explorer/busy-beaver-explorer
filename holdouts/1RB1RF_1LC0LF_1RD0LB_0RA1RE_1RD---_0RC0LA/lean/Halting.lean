import Cost

/-!
# Made-up tapes with the two real far ends that halt

`Cost.race_far` wins the race of a round for the far ends `a w f w w f` and `g f f` of the later rounds, for any tokens behind them, as
long as the margin lasts along those tokens.  Here the margin does not last: a long gap of W's straight behind the far end, then two or three
clusters that end in `3.3`.  From these frames (an overflow with the old tape used up, as at every overflow of the real runs that has
been checked) **the machine halts**, after 65,051 and 34,393 steps (`halts_A`, `halts_G`).

So no proof can use only the far end and the rules of a pass or a round: "`never halts from every overflow made of the usual tokens`" is
false (`not_all`), also with either real far end in front.  What comes before the long gaps of the two real tapes has to go into a proof.

The runs are done step by step on finite lists (`run`, `run_sound`).  Kernel only (propext, Classical.choice, Quot.sound).
-/

namespace U89727.Halting

open TM U89727 Cost ReadCert

/-- Does the machine halt within `n` steps from the words `l`, `r` on blank tape (nearest cell first, the head on the first of `r`)? -/
def run : Nat → List Bool → List Bool → St → Bool
  | 0, _, _, _ => false
  | n + 1, l, r, s =>
    match trans s (r.headD false) with
    | none => true
    | some (w, .R, s') => run n (w :: l) r.tail s'
    | some (w, .L, s') => run n l.tail (l.headD false :: w :: r.tail) s'

theorem app_head (l : List Bool) : app l blank 0 = l.headD false := by cases l <;> rfl
theorem app_tail (l : List Bool) : tail (app l blank) = app l.tail blank := by cases l <;> rfl

theorem run_sound : ∀ (n : Nat) (l r : List Bool) (s : St), run n l r s = true → Halts trans ⟨app l blank, app r blank, s⟩
  | 0, _, _, _, h => by cases h
  | n + 1, l, r, s, h => by
    rw [run] at h
    split at h
    · rename_i h0
      exact ⟨0, _, rfl, by unfold TM.step; simp only [app_head, h0]⟩
    · rename_i w s' h0
      obtain ⟨m, c, h1, h2⟩ := run_sound n _ _ _ h
      refine ⟨m + 1, c, ?_, h2⟩
      rw [steps_succ_of_step trans m (c' := ⟨app (w :: l) blank, app r.tail blank, s'⟩) (by unfold TM.step; simp only [app_head, app_tail, h0]; rfl)]
      exact h1
    · rename_i w s' h0
      obtain ⟨m, c, h1, h2⟩ := run_sound n _ _ _ h
      refine ⟨m + 1, c, ?_, h2⟩
      rw [steps_succ_of_step trans m (c' := ⟨app l.tail blank, app (l.headD false :: w :: r.tail) blank, s'⟩)
        (by unfold TM.step; simp only [app_head, app_tail, h0]; rfl)]
      exact h1

/-- The groups on the left of the head as a word. -/
def cells : List Grp → List Bool
  | [] => []
  | g :: gs => repw g.2 [true, true] ++ (repw g.1 [true, false] ++ cells gs)

theorem app_repw (w v : List Bool) (S : Tape) : ∀ n, app (repw n w ++ v) S = rep n w (app v S)
  | 0 => rfl
  | n + 1 => by rw [repw_cons, List.append_assoc, ← app_app, app_repw w v S n]; rfl

theorem cells_GL : ∀ gs, app (cells gs) blank = GL gs blank
  | [] => rfl
  | g :: gs => by rw [cells, app_repw, app_repw, cells_GL gs]; rfl

/-- The frame of an overflow: `1.4`, then the tokens `T` (farthest first), on a used-up old tape. -/
def ovf (T : List Grp) : XF := ⟨T.reverse ++ [(1, 4)], []⟩

theorem halts_of_run (n : Nat) (T : List Grp) (h : run n (cells (ovf T).gs) U1 .B = true) : Halts trans (ovf T).cfg := by
  have := run_sound n _ _ _ h
  rw [cells_GL] at this; exact this

/-- Behind the far end `a w f w w f`: 40 W's, and three clusters that end in `3.3`. -/
def tailA : List Grp := runs [((2, 2), 40), ((3, 3), 1), ((2, 2), 3), ((3, 3), 1), ((2, 2), 2), ((3, 3), 1), ((2, 2), 1)]
/-- Behind the far end `g f f`: 30 W's, and two clusters that end in `3.3`. -/
def tailG : List Grp := runs [((2, 2), 30), ((3, 3), 1), ((2, 2), 1), ((3, 3), 1), ((2, 2), 1)]

theorem halts_P : Halts trans (ovf [(3, 3), (2, 2)]).cfg := halts_of_run 802 _ (by decide +kernel)
theorem halts_A : Halts trans (ovf (headA ++ tailA)).cfg := halts_of_run 65052 _ (by decide +kernel)
theorem halts_G : Halts trans (ovf (headG ++ tailG)).cfg := halts_of_run 34394 _ (by decide +kernel)

/-- **No proof from the usual tokens and the far end alone.**  For no far end `H` of the two starts is it true that the machine runs for
ever from every overflow that begins with `H` and goes on with usual tokens. -/
theorem not_all (H : List Grp) (hH : H = headA ∨ H = headG) : ¬ ∀ T, Grow.Good T → ¬ Halts trans (ovf (H ++ T)).cfg := by
  intro h
  rcases hH with rfl | rfl
  · exact h tailA (by unfold Grow.Good; decide) halts_A
  · exact h tailG (by unfold Grow.Good; decide) halts_G

end U89727.Halting
