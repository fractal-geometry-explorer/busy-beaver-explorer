import Front
import TM.FrontEnd

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H61234.End

open TM TM.Push TM.Front H61234.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := List.replicate 173 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d1] ++ List.replicate 13 .sep ++ [.d2] ++ List.replicate 6 .sep ++ [.d1] ++ List.replicate 6 .sep ++ [.d1] ++ List.replicate 28 .sep ++ [.d1] ++ List.replicate 30 .sep ++ [.d0] ++ List.replicate 33 .sep ++ [.d2] ++ List.replicate 20 .sep ++ [.d2] ++ List.replicate 19 .sep ++ [.d2] ++ List.replicate 14 .sep ++ [.d1, .sep, .sep, .sep, .sep, .d0] ++ List.replicate 14 .sep ++ [.d0] ++ List.replicate 11 .sep ++ [.d2, .sep, .sep, .sep, .sep, .d1] ++ List.replicate 8 .sep ++ [.d0, .sep, .sep, .sep, .sep, .sep, .d2, .sep, .sep, .d2, .sep, .sep, .d2, .sep, .sep, .d2, .d0, .d2, .sep, .sep]

theorem still_P : Still one P 11972621413014756705924586149611790497021399392059392 0 := still_ok (by decide +kernel)

theorem word_200 : Start one [.d2] 10000 200 P Q (11972621413014756705924586149611790497021399392059392 + 0)
    15869614979100964511873589407123187578937592219509119456499145857717545994358815814612538491313480402027212729 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end (oneD_fits (by decide) (by decide)) (oneD_any _ _) still_P word_200 a b

end H61234.End
