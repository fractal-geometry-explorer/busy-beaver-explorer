import Front
import TM.FrontEnd

/-!
# 1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H22247.End

open TM TM.Push TM.Front H22247.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := List.replicate 12 .sep ++ [.d0, .sep, .sep, .d0] ++ List.replicate 32 .sep ++ [.d0] ++ List.replicate 93 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d2] ++ List.replicate 113 .sep ++ [.d2] ++ List.replicate 9 .sep ++ [.d1] ++ List.replicate 47 .sep ++ [.d1] ++ List.replicate 20 .sep ++ [.d1, .sep, .sep, .sep, .sep, .d1] ++ List.replicate 16 .sep ++ [.d1] ++ List.replicate 7 .sep ++ [.d0, .sep, .sep, .sep, .sep, .d0] ++ List.replicate 7 .sep ++ [.d0] ++ List.replicate 16 .sep ++ [.d0] ++ List.replicate 14 .sep

theorem still_P : Still one P 25833103022087847364804044308994532048896 0 := still_ok (by decide +kernel)

theorem word_200 : Start one [.d2] 10000 200 P Q (25833103022087847364804044308994532048896 + 0)
    34736504689736654117137743537233992553408525919787883839288502203509243304842975248352159977322173904373810362878 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end oneB_fits oneB_any still_P word_200 a b

end H22247.End
