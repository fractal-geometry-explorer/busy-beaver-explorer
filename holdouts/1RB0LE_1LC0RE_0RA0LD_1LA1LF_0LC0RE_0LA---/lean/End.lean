import Front
import TM.FrontEnd

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H2327.End

open TM TM.Push TM.Front H2327.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := [.sep, .sep, .d0, .sep, .sep, .sep, .sep, .sep, .d0, .sep, .sep, .d0] ++ List.replicate 228 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d2] ++ List.replicate 6 .sep ++ [.d0] ++ List.replicate 40 .sep ++ [.d0] ++ List.replicate 14 .sep ++ [.d0] ++ List.replicate 10 .sep ++ [.d0] ++ List.replicate 13 .sep ++ [.d0] ++ List.replicate 8 .sep ++ [.d0] ++ List.replicate 29 .sep ++ [.d2] ++ List.replicate 8 .sep ++ [.d0] ++ List.replicate 7 .sep ++ [.d0] ++ List.replicate 10 .sep ++ [.d0] ++ List.replicate 6 .sep ++ [.d0, .sep, .d1, .sep, .d1, .sep, .d1, .sep, .d1, .d0, .sep, .sep, .sep, .sep]

theorem still_P : Still one P 12940774400232307101440167241769422723345829322819474790929732919623680 0 := still_ok (by decide +kernel)

theorem word_200 : Start one [.d2] 10000 200 P Q (12940774400232307101440167241769422723345829322819474790929732919623680 + 0)
    75318680467217468288775043475213566048473338073060853646961923736124277966993542110907463589915531535190779013 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end oneG_fits oneG_any still_P word_200 a b

end H2327.End
