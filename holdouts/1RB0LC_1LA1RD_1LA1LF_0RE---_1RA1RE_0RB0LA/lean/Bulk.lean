import Macro

/-!
# 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA: a simulator with an unknown token list on the tape

A configuration is kept as finitely many cells around one block that stands for a token list `js`, blank tape beyond.
The block is on the right of the head (reading `tT js`, or `tW js` just after a sweep to the left) or on its left
(reading `tV js`).  `bstep` makes one ordinary step on the cells near the head, or crosses the block with `rsweep`
or `lsweep`, or re-brackets `010 tW js = tT js 010` with `wt`; it answers `none` when none of these applies.
`bsteps_sound`: a run of `bsteps` is a run of the machine, for every `js`.
-/

namespace H124153

open TM

/-- Cells (nearest first) around one unknown token list. -/
inductive BCfg where
  /-- the list on the right: left cells, right cells before the list, right cells beyond it, state; the flag says
  that the list reads `tW js` instead of `tT js` -/
  | onR (w : Bool) (l r1 r2 : List Bool) (q : St)
  /-- the list on the left: left cells before the list, left cells beyond it, right cells, state -/
  | onL (l1 l2 r : List Bool) (q : St)
  deriving DecidableEq

/-- The list as it reads on the right of the head. -/
def rd (w : Bool) (js : List Nat) : List Bool := if w then tW js else tT js

/-- The machine configuration for a given token list. -/
def BCfg.den (js : List Nat) : BCfg → Config
  | .onR w l r1 r2 q => ⟨app l blank, app r1 (app (rd w js) (app r2 blank)), q⟩
  | .onL l1 l2 r q => ⟨app l1 (app (tV js) (app l2 blank)), app r blank, q⟩

/-- One move. -/
def bstep : BCfg → Option BCfg
  | .onR true l [false, true, false] r2 q => some (.onR false l [] (false :: true :: false :: r2) q)
  | .onR w l (a :: r1) r2 q =>
    match trans q a with
    | none => none
    | some (b, .R, s) => some (.onR w (b :: l) r1 r2 s)
    | some (b, .L, s) => some (.onR w l.tail (l.headD false :: b :: r1) r2 s)
  | .onR false (true :: true :: false :: l) [] r2 .A => some (.onL [true, true, false] l r2 .A)
  | .onR _ _ [] _ _ => none
  | .onL l1 l2 r q =>
    match trans q (r.headD false) with
    | none => none
    | some (b, .R, s) => some (.onL (b :: l1) l2 r.tail s)
    | some (b, .L, s) =>
      match l1, s with
      | x :: l1, s => some (.onL l1 l2 (x :: b :: r.tail) s)
      | [], .A => some (.onR true l2.tail [l2.headD false] (b :: r.tail) .A)
      | [], _ => none

/-- `n` moves. -/
def bsteps : Nat → BCfg → Option BCfg
  | 0, c => some c
  | n + 1, c =>
    match bstep c with
    | none => none
    | some c' => bsteps n c'

theorem one_step {c d : Config} (h : step c = some d) : ∃ n, steps n c = some d :=
  ⟨1, steps_succ_of_step trans 0 h⟩

theorem bstep_sound (js : List Nat) {c d : BCfg} (h : bstep c = some d) :
    ∃ n, steps n (c.den js) = some (d.den js) := by
  unfold bstep at h
  split at h
  · -- re-bracketing
    cases h
    refine ⟨0, ?_⟩
    show some _ = some _
    simp only [BCfg.den, rd, ite_true, Bool.false_eq_true, ite_false]
    rw [wt]; rfl
  · -- a step before the list
    rename_i w l a r1 r2 q _
    split at h
    · cases h
    · rename_i b s ht
      cases h
      exact one_step (by simp [BCfg.den, step, TM.step, ht])
    · rename_i b s ht
      cases h
      exact one_step (by simp [BCfg.den, step, TM.step, ht, app_head, app_tail])
  · -- the sweep to the right
    cases h
    rename_i l r2
    exact ⟨_, rsweep js (app l blank) (app r2 blank)⟩
  · cases h
  · -- the list on the left
    rename_i l1 l2 r q
    split at h
    · cases h
    · rename_i b s ht
      cases h
      rw [List.headD_eq_head?_getD] at ht
      exact one_step (by simp [BCfg.den, step, TM.step, ht, app_head, app_tail])
    · rename_i b s ht
      rw [List.headD_eq_head?_getD] at ht
      split at h
      · cases h
        exact one_step (by simp [BCfg.den, step, TM.step, ht, app_head, app_tail])
      · cases h
        obtain ⟨n, hn⟩ := one_step (c := (BCfg.onL [] l2 r q).den js)
          (d := lcfg (app (tV js) (app l2 blank)) (cons b (app r.tail blank)) .A)
          (by simp [BCfg.den, step, TM.step, ht, app_head, app_tail, lcfg])
        refine ⟨_, steps_seq trans hn ((lsweep js (app l2 blank) (cons b (app r.tail blank))).trans ?_)⟩
        simp [BCfg.den, rd, lcfg, app_head, app_tail]
      · cases h

/-- A run of the simulator is a run of the machine, whatever the token list is. -/
theorem bsteps_sound (js : List Nat) : ∀ (n : Nat) (c d : BCfg), bsteps n c = some d →
    ∃ m, steps m (c.den js) = some (d.den js) := by
  intro n
  induction n with
  | zero => intro c d h; cases h; exact ⟨0, rfl⟩
  | succ n ih =>
    intro c d h
    simp only [bsteps] at h
    split at h
    · cases h
    · rename_i c' hc
      obtain ⟨a, ha⟩ := bstep_sound js hc
      obtain ⟨b, hb⟩ := ih c' d h
      exact ⟨a + b, steps_seq trans ha hb⟩

/-- Drop the blank cells at the far end. -/
def trim : List Bool → List Bool
  | [] => []
  | a :: w =>
    match a, trim w with
    | false, [] => []
    | a, w' => a :: w'

theorem app_trim (w : List Bool) : app (trim w) blank = app w blank := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [app_cons, ← ih]
    simp only [trim]
    split
    · rename_i h; rw [h]; exact cons_false_blank.symm
    · rfl

end H124153
