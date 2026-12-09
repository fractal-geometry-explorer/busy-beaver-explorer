import TwinE

/-!
# The two machines together: a break happens exactly when one of them halts

`TwinE.lean` proves that this machine (1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA, "M") is a slowed copy of
1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF ("P") up to the first *break* (P in D with a 1 in one of the two cells
ahead), and that with no break neither halts.  Here the converse, with no assumption (the port of the slow twin's
`Joint.lean` to this start):

* `halts_or_iff_break`: M halts or P halts **if and only if** P's run reaches a break.
* `neither_iff_noBreak`: neither halts if and only if no break ever comes.

At the first break the two part ways: on `D> 1` P halts and M goes on (`break_one`), on `D> 0 1` M halts and P goes
on (`break_zero_one`).  So "M halts iff P halts" is **not** proved; what is one question is "does at least one of
the two halt?".  A non-halting proof of P through its list program (`not_halts_of_arun` in `NoBreakE.lean`) settles M
too; a halt of P does not.
-/

namespace H139893

open TM

/-- A break in P's run, with M simulating it there, makes one of the two halt. -/
theorem halts_of_break {n : Nat} {c : Config} {d : Twin.Config} (hr : Run n c d) (hs : Sim c d) (hb : Break d) :
    HaltsFromBlank ∨ Twin.HaltsFromBlank := by
  obtain ⟨hD, h01⟩ := hb
  obtain ⟨hd, m, _, _, hc⟩ := hr
  cases hx : d.r 0
  · have hy : d.r 1 = true := by simpa [hx] using h01
    obtain ⟨_, c', h1, h2⟩ := break_zero_one hs hD hx hy
    exact .inl ⟨m + 1, c', steps_seq trans hc (by simp [TM.steps, h1] : TM.steps trans 1 c = some c'), h2⟩
  · exact .inr ⟨n, d, hd, (break_one hs hD hx).1⟩

/-- **One of the two halts if and only if P's run reaches a break.** -/
theorem halts_or_iff_break : (HaltsFromBlank ∨ H58953.HaltsFromBlank) ↔ ¬ NoBreak := by
  constructor
  · intro h nb
    obtain ⟨n, c, d, hr, hs, hb⟩ := break_of_halts h
    exact nb n c d hr hs hb
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h fun n c d hr hs hb => hn (halts_of_break hr hs hb)

/-- **Neither halts if and only if no break ever comes.** -/
theorem neither_iff_noBreak : (¬ HaltsFromBlank ∧ ¬ H58953.HaltsFromBlank) ↔ NoBreak := by
  constructor
  · intro ⟨h₁, h₂⟩
    apply Classical.byContradiction
    intro hnb
    rcases halts_or_iff_break.mpr hnb with h | h
    · exact h₁ h
    · exact h₂ h
  · exact not_halts_of_noBreak

end H139893
