import Front
import TM.FrontEnd

/-!
# 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H139516.End

open TM TM.Push TM.Front H139516.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := List.replicate 26 .sep ++ [.d0] ++ List.replicate 59 .sep ++ [.d0] ++ List.replicate 78 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d0] ++ List.replicate 92 .sep ++ [.d2] ++ List.replicate 64 .sep ++ [.d2, .sep, .sep, .sep, .sep, .d1] ++ List.replicate 26 .sep ++ [.d1] ++ List.replicate 22 .sep ++ [.d2, .sep, .sep, .sep, .sep, .d1] ++ List.replicate 14 .sep ++ [.d0, .sep, .sep, .sep, .d2, .sep, .sep, .d1, .sep, .sep]

theorem still_P : Still one P 1299112605232929674741163006846065732146874548224 0 := still_ok (by decide +kernel)

theorem word_200 : Start one [.d1, .d2] 10000 200 P Q (1299112605232929674741163006846065732146874548224 + 0)
    312361640942746331979601297709539208973339569672422078304157366628230805778039887179298628119576195828376614593964 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d1, .d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end (oneC_fits (by decide) (by decide)) (oneC_any _ _) still_P word_200 a b

end H139516.End
