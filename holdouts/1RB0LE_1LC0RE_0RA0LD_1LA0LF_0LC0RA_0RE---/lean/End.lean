import Front
import TM.FrontEnd

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H43701.End

open TM TM.Push TM.Front H43701.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := [.sep, .d1, .sep, .sep, .sep, .sep, .sep, .d1, .sep, .d0, .d1] ++ List.replicate 151 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d2] ++ List.replicate 35 .sep ++ [.d0] ++ List.replicate 7 .sep ++ [.d1] ++ List.replicate 45 .sep ++ [.d2, .sep, .sep, .d0] ++ List.replicate 8 .sep ++ [.d1, .sep, .sep, .sep, .sep, .d1, .sep, .sep, .sep, .sep, .sep, .d1, .sep, .d1] ++ List.replicate 7 .sep ++ [.d0, .sep, .d1, .d1, .sep, .d1] ++ List.replicate 63 .sep ++ [.d0] ++ List.replicate 43 .sep ++ [.d1, .sep, .d2, .sep, .sep, .d1, .sep, .sep, .sep, .sep, .sep, .d2, .d0, .sep, .sep, .sep, .sep, .d0, .sep, .sep]

theorem still_P : Still one P 8563486156235759286349715816696970818296479744 8563486156235759286349715816696970818296479744 := stillA_ok (by decide) (by decide +kernel)

theorem word_200 : Start one [.d2] 10000 200 P Q (8563486156235759286349715816696970818296479744 + 8563486156235759286349715816696970818296479744)
    286706911243523284638341214874784150596040484434490903806078619936793961501302006021937782513242611718314250 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end oneA_fits oneA_any still_P word_200 a b

end H43701.End
