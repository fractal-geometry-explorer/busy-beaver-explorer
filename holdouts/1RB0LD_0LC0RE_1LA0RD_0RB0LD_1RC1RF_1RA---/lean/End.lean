import Front
import TM.FrontEnd

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H122751.End

open TM TM.Push TM.Front H122751.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := List.replicate 244 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d1] ++ List.replicate 7 .sep ++ [.d1] ++ List.replicate 12 .sep ++ [.d2] ++ List.replicate 18 .sep ++ [.d2] ++ List.replicate 19 .sep ++ [.d1] ++ List.replicate 57 .sep ++ [.d2, .sep, .sep, .d0] ++ List.replicate 15 .sep ++ [.d1, .sep, .sep, .sep, .sep, .d1, .sep, .d2, .sep, .sep, .sep, .sep, .d0] ++ List.replicate 10 .sep ++ [.d2, .sep, .d0, .sep, .sep, .sep]

theorem still_P : Still one P 28269553036454149273332760011886696253239742350009903329945699220681916416 0 := still_ok (by decide +kernel)

theorem word_200 : Start one [.d2] 10000 200 P Q (28269553036454149273332760011886696253239742350009903329945699220681916416 + 0)
    208241087755762856324805240200270467410819085104398648163120326745636402206371679609511005733148313699953409395182 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end (oneC_fits (by decide) (by decide)) (oneC_any _ _) still_P word_200 a b

end H122751.End
