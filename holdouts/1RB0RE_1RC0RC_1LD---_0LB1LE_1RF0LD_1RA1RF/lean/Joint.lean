import Twin

/-!
# The two machines together: a break happens exactly when one of them halts

`Twin.lean` proves that this machine (1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF, "M") is a slowed copy of
1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF ("T", the Pascal machine) up to the first *break* (T in B with a 1 in one of
the two cells ahead), and that with no break neither halts.  Here the converse, with no assumption:

* `halts_or_iff_break`: M halts or T halts **if and only if** T's run reaches a break.
* `neither_iff_noBreak`: neither halts if and only if no break ever comes.

At the first break the two part ways: on `B> 1` T halts and M goes on (`break_one`), on `B> 0 1` M halts and T goes
on (`break_zero_one`).  So this file is as far as the tie goes: "M halts iff T halts" is **not** proved, and the
experiments in the README suggest it is false.  In machine-like orbits of the Pascal list program that fail, T halts at
`B> 1 0` and M runs on (17 of 17 failures that halted T, M still running after 3·10^8 steps).

What *is* one question: "does at least one of the two halt?"  A non-halting proof of T through its list program
(`not_halts_of_arun` in `NoBreak.lean`) settles M too; a halt of T does not.
-/

namespace H121862

open TM

/-- A break in T's run, with M simulating it there, makes one of the two halt. -/
theorem halts_of_break {n : Nat} {c : Config} {d : Twin.Config} (hr : Run n c d) (hs : Sim c d) (hb : Break d) :
    HaltsFromBlank ∨ Twin.HaltsFromBlank := by
  obtain ⟨hB, h01⟩ := hb
  obtain ⟨hd, m, _, _, hc⟩ := hr
  cases hx : d.r 0
  · have hy : d.r 1 = true := by simpa [hx] using h01
    obtain ⟨_, c', h1, h2⟩ := break_zero_one hs hB hx hy
    exact .inl ⟨m + 1, c', steps_seq trans hc (by simp [TM.steps, h1] : TM.steps trans 1 c = some c'), h2⟩
  · exact .inr ⟨n, d, hd, (break_one hs hB hx).1⟩

/-- **One of the two halts if and only if T's run reaches a break.** -/
theorem halts_or_iff_break : (HaltsFromBlank ∨ Twin.HaltsFromBlank) ↔ ¬ NoBreak := by
  constructor
  · intro h nb
    obtain ⟨n, c, d, hr, hs, hb⟩ := break_of_halts h
    exact nb n c d hr hs hb
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h fun n c d hr hs hb => hn (halts_of_break hr hs hb)

/-- **Neither halts if and only if no break ever comes.** -/
theorem neither_iff_noBreak : (¬ HaltsFromBlank ∧ ¬ Twin.HaltsFromBlank) ↔ NoBreak := by
  constructor
  · intro ⟨h₁, h₂⟩
    apply Classical.byContradiction
    intro hnb
    rcases halts_or_iff_break.mpr hnb with h | h
    · exact h₁ h
    · exact h₂ h
  · exact not_halts_of_noBreak

end H121862
