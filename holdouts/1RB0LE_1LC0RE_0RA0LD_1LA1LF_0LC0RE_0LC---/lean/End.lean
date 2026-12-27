import Front
import TM.FrontEnd

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H9169.End

open TM TM.Push TM.Front H9169.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := [.sep, .sep, .d0, .sep, .sep, .sep, .sep, .sep, .d0, .sep, .sep, .sep, .sep, .d0, .sep, .sep, .sep, .sep, .d0] ++ List.replicate 95 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d2] ++ List.replicate 115 .sep ++ [.d2] ++ List.replicate 6 .sep ++ [.d0] ++ List.replicate 59 .sep ++ [.d2] ++ List.replicate 20 .sep ++ [.d0] ++ List.replicate 9 .sep ++ [.d0] ++ List.replicate 6 .sep ++ [.d0, .sep, .sep, .sep, .d1, .sep, .d2] ++ List.replicate 11 .sep ++ [.d0, .d0] ++ List.replicate 15 .sep ++ [.d0, .sep, .sep, .sep, .sep, .sep, .d1] ++ List.replicate 11 .sep ++ [.d0] ++ List.replicate 6 .sep ++ [.d2, .sep, .sep, .sep, .sep, .sep, .d2, .sep, .sep, .d1, .sep, .sep, .d1, .sep, .d2, .sep, .sep, .sep, .sep, .d0, .sep, .sep, .d0, .d2, .d1, .d1, .sep, .sep]

theorem still_P : Still one P 24956871191993266341966344355840 0 := still_ok (by decide +kernel)

theorem word_200 : Start one [.d2] 10000 200 P Q (24956871191993266341966344355840 + 0)
    5650192507614479145462805473320633598458005042346386054620343215803036915680601212987259829590633299009054 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end oneF_fits oneF_any still_P word_200 a b

end H9169.End
