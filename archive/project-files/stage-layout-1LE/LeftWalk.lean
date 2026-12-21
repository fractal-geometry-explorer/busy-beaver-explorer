import Stage

/-! # The left walk in E over zero digits and separators, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

After a change of stage with a separator next to the event cell, the head walks left in state E across the left words
(`symwalk.py`, `crosstab.py` in /mnt/project-files/stage-layout-1LE).  At each unit boundary it reads `00`; a digit 0
is crossed in 7 steps and a separator in 4, both back in E at the next boundary, leaving `101` and `1000` behind;
a digit 1 sends the head on in F (3 steps) and a digit 2 in A (11 steps). -/

namespace H64715
open TM

theorem ew_d0 (BL X : Tape) (us : List LU) :
    steps 7 ⟨lenc BL (.d0 :: us), cons false (cons false X), .E⟩ =
      some ⟨lenc BL us, cons false (cons false (cons true (cons false (cons true X)))), .E⟩ := rfl

theorem ew_sep (BL X : Tape) (us : List LU) :
    steps 4 ⟨lenc BL (.sep :: us), cons false (cons false X), .E⟩ =
      some ⟨lenc BL us, cons false (cons false (cons true (cons false (cons false (cons false X))))), .E⟩ := rfl

theorem ew_d1 (BL X : Tape) (us : List LU) :
    steps 3 ⟨lenc BL (.d1 :: us), cons false (cons false X), .E⟩ =
      some ⟨lenc BL us, cons false (cons true (cons false (cons false (cons false X)))), .F⟩ := rfl

theorem ew_d2 (BL X : Tape) (us : List LU) :
    steps 11 ⟨lenc BL (.d2 :: us), cons false (cons false X), .E⟩ =
      some ⟨lenc BL us, cons true (cons true (cons false (cons true (cons false X)))), .A⟩ := rfl

/-- The units the E walk passes: digits 0 and separators. -/
def EZ : LU → Prop
  | .d0 => True
  | .sep => True
  | _ => False

/-- What the E walk leaves behind, the last unit crossed nearest. -/
def wins : List LU → Tape → Tape
  | [], X => X
  | .d0 :: ws, X => wins ws (cons true (cons false (cons true X)))
  | .sep :: ws, X => wins ws (cons true (cons false (cons false (cons false X))))
  | _ :: ws, X => wins ws X

/-- **The E walk** over any run of digits 0 and separators. -/
theorem ewalk (BL : Tape) (us : List LU) : ∀ (ws : List LU) (X : Tape), (∀ u ∈ ws, EZ u) →
    ∃ t, steps t ⟨lenc BL (ws ++ us), cons false (cons false X), .E⟩ =
      some ⟨lenc BL us, cons false (cons false (wins ws X)), .E⟩
  | [], X, _ => ⟨0, rfl⟩
  | u :: ws, X, h => by
    have hw : ∀ v ∈ ws, EZ v := fun v hv => h v (List.mem_cons_of_mem u hv)
    cases u with
    | d0 =>
      obtain ⟨t, ht⟩ := ewalk BL us ws _ hw
      exact ⟨_, steps_seq trans (ew_d0 BL X (ws ++ us)) ht⟩
    | sep =>
      obtain ⟨t, ht⟩ := ewalk BL us ws _ hw
      exact ⟨_, steps_seq trans (ew_sep BL X (ws ++ us)) ht⟩
    | d1 => exact absurd (h _ List.mem_cons_self) id
    | d2 => exact absurd (h _ List.mem_cons_self) id
    | top => exact absurd (h _ List.mem_cons_self) id
    | rest => exact absurd (h _ List.mem_cons_self) id

end H64715
