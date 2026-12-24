import Walk
import StageChange

/-! # Every change of stage of classes D and A on a wide chain reaches an event, for
1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

The change of stage starts with the first crossing (`first_cross_*_wide`, `StageChange.lean`): the C-wave comes back onto
the event cell in state D (phase 2 or 3 of item 0) or A (phase 1).  A few steps later the head stands on the boundary of
the left words, in a start node of the automaton of `Walk.lean`, which leads to the next event for **any**
left words made of digits and separators up to the top.  This replaces the case lists of `StageTrans.lean`,
which need the nearest left units to be digits.  Not covered: narrow items, and left words with a junction cell. -/

namespace H64715
open TM

/-- An event is reached after at least one step. -/
def REp (c : Config) : Prop := ∃ s c', steps (s + 1) c = some c' ∧ Ev c'

theorem REp.of {t : Nat} {c c' : Config} (h : steps t c = some c') (ne : c ≠ c') (H : RE c') : REp c := by
  obtain ⟨s, d, e, v⟩ := H
  cases t with
  | zero => exact absurd (Option.some.inj h) ne
  | succ t => exact ⟨t + s, d, by rw [show t + s + 1 = t + 1 + s by omega]; exact steps_seq trans h e, v⟩

/-- **Class D, a = 2.** -/
theorem stage_D2_wide (BL : Tape) {us : List LU} (g : Good us) (xs : List WItem) (b : Ph) (w m : Nat) :
    REp ⟨cons false (lenc BL us), cons false (inItem .two b w m (chainIn xs)), .A⟩ := by
  obtain ⟨t, c⟩ := first_cross_D2_wide xs b w m (lenc BL us)
  refine REp.of c (fun e => by cases congrArg TM.Cfg.st e) ?_
  rw [crossD_split]
  exact walk_D2 g BL _

/-- **Class D, a = 3.** -/
theorem stage_D3_wide (BL : Tape) {us : List LU} (g : Good us) (xs : List WItem) (b : Ph) (w m : Nat) :
    REp ⟨cons false (lenc BL us), cons false (inItem .three b w m (chainIn xs)), .A⟩ := by
  obtain ⟨t, c⟩ := first_cross_D3_wide xs b w m (lenc BL us)
  refine REp.of c (fun e => by cases congrArg TM.Cfg.st e) ?_
  rw [crossD_split]
  exact walk_D3 g BL _

/-- **Class A.** -/
theorem stage_A_wide (BL : Tape) {us : List LU} (g : Good us) (xs : List WItem) (b : Ph) (w m : Nat) :
    REp ⟨cons false (lenc BL us), cons false (inItem .one b (wA b w) m (chainIn xs)), .A⟩ := by
  obtain ⟨t, c⟩ := first_cross_A_wide xs b (wA b w) m (lenc BL us)
  refine REp.of c (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) ?_
  rw [newItem_A]
  exact walk_A g BL _

end H64715
