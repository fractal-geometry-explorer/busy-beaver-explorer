import Fast

/-!
# 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---: the right end of the tape as a source of letters

The cells from the start position to the right are run step by step.  Each time the head leaves them to the left it sends
a letter to the cascade, and it comes back in the state that the letter fixes.  So the right end never needs to know what
is on its left, only which kind of E it sent.
-/

namespace H69753.Cascade

open TM

/-- Run the right end from: cells `a` left of the head (nearest first), cells `b` from the head on, state `q`; `w` are the
letters it is claimed to send. `true` once all of them have been sent. -/
def src : (fuel : Nat) → (w : List Lt) → (a b : List Bool) → (q : St) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, w, a, b, q =>
    match trans q (b.headD false) with
    | none => false
    | some (c, .R, q') => src fuel w (c :: a) b.tail q'
    | some (c, .L, q') =>
      match a with
      | d :: a => src fuel w a (d :: c :: b.tail) q'
      | [] =>
        match w with
        | [] => true
        | x :: w => if x.st = q' then src fuel w [] (c :: b.tail) x.back else false

theorem src_sound {fuel : Nat} {w : List Lt} {a b : List Bool} {q : St} (h : src fuel w a b q = true) {L : Tape}
    (hL : HaltW L w) : Halts trans ⟨app a L, app b blank, q⟩ := by
  induction fuel generalizing w a b q L with
  | zero => cases h
  | succ fuel ih =>
    unfold src at h
    split at h
    · cases h
    · next c q' e =>
      refine halts_after (n := 1) (d := ⟨app (c :: a) L, app b.tail blank, q'⟩) ?_ (ih h hL)
      simp only [steps, TM.steps, TM.step, app_head, e, app_cons, app_tail]
    · next c q' e =>
      have s : steps 1 ⟨app a L, app b blank, q⟩ =
          some ⟨tail (app a L), cons (app a L 0) (cons c (app b.tail blank)), q'⟩ := by
        simp only [steps, TM.steps, TM.step, app_head, e, app_tail]
      split at h
      · next d a => exact halts_after s (ih h hL)
      · split at h
        · exact hL.elim
        · next x w =>
          split at h
          · next hx =>
            subst hx
            rcases hL with hp | ⟨M, hp, hM⟩
            · exact halts_after s (hp _)
            · obtain ⟨n, hn⟩ := hp (cons c (app b.tail blank))
              exact halts_after (steps_seq trans s hn) (ih (a := []) (b := c :: b.tail) h hM)
          · cases h

/-- If the right end sends the word `w` from blank tape, and the machine halts while the blank left side is given `w`,
then the machine halts. -/
theorem halts_of_src {fuel : Nat} {w : Wd} (h : src fuel (den w) [] [] .A = true) (hw : Stops w) : HaltsFromBlank :=
  src_sound h hw

end H69753.Cascade
