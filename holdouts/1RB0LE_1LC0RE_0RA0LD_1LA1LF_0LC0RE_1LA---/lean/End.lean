import Front
import TM.FrontEnd

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H60779.End

open TM TM.Push TM.Front H60779.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := [.sep, .sep, .d0, .sep, .sep, .sep, .d0] ++ List.replicate 182 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d2] ++ List.replicate 11 .sep ++ [.d0] ++ List.replicate 15 .sep ++ [.d0] ++ List.replicate 8 .sep ++ [.d0] ++ List.replicate 8 .sep ++ [.d0] ++ List.replicate 19 .sep ++ [.d0] ++ List.replicate 16 .sep ++ [.d0] ++ List.replicate 21 .sep ++ [.d0] ++ List.replicate 10 .sep ++ [.d0] ++ List.replicate 18 .sep ++ [.d1] ++ List.replicate 28 .sep ++ [.d1] ++ List.replicate 43 .sep ++ [.d2] ++ List.replicate 11 .sep

theorem still_P : Still one P 36779892980781332600600328651607420406849738932406452224 0 := still_ok (by decide +kernel)

theorem word_200 : Start one [.d2] 10000 200 P Q (36779892980781332600600328651607420406849738932406452224 + 0)
    29283902965654151670675736903163034479646433842806059897941128762139775234790129243210138398313191189527775616458 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end oneE_fits oneE_any still_P word_200 a b

end H60779.End
