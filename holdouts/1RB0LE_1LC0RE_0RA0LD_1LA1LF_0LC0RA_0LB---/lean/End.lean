import Front
import TM.FrontEnd

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---: a halt needs a round whose front almost reaches the end of the word

An instance of `tools/lean/TM/FrontEnd.lean`, written by `tools/py/bbtools/front_end.py`.  Kernel only.
-/

namespace H66280.End

open TM TM.Push TM.Front H66280.Front

/-- The beginning of the word after 200 rounds; no later round of a run without a halt changes it. -/
def P : List Tok := List.replicate 192 .sep ++ [.d0] ++ List.replicate 22 .sep ++ [.d0] ++ List.replicate 9 .sep

/-- The rest of that word, up to the last block of digits. -/
def Q : List Tok := [.d2] ++ List.replicate 59 .sep ++ [.d0, .sep, .sep, .sep, .sep, .d0] ++ List.replicate 7 .sep ++ [.d1] ++ List.replicate 14 .sep ++ [.d2] ++ List.replicate 9 .sep ++ [.d0] ++ List.replicate 13 .sep ++ [.d0] ++ List.replicate 7 .sep ++ [.d1, .sep, .sep, .sep, .sep, .sep, .d0, .sep, .sep, .sep, .sep, .d1, .sep, .sep, .sep, .d2] ++ List.replicate 21 .sep ++ [.d1, .sep, .sep, .d0] ++ List.replicate 6 .sep ++ [.d0, .sep, .sep, .sep, .sep, .d1] ++ List.replicate 7 .sep ++ [.d2, .sep, .sep, .d1, .sep, .sep, .d0, .sep, .d0, .sep, .sep, .sep]

theorem still_P : Still one P 1497774814841702210814834171501090592979841356807809582284011121664 0 := still_ok (by decide +kernel)

theorem word_200 : Start one [.d2] 10000 200 P Q (1497774814841702210814834171501090592979841356807809582284011121664 + 0)
    15869614979100964511873589407123187578937592219509118134670596232503255097009077505823673981828860615770967425 := by
  decide +kernel

/-- **If this machine halts from blank tape, then in some round `r ≥ 200` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`.**  By then the last block has more than 200 digits, and a front that goes that far has to
find the right digit at almost every place of it. -/
theorem halt_near_end (h : HaltsFromBlank) : ∃ r w s, 200 ≤ r ∧ Reach one [.d2] r w ∧ Goes one ⟨.F, 1, w⟩ s ∧
    3 ^ s.l.length < 250 * (r + 1) ^ 2 :=
  let ⟨_, _, a, b⟩ := stop_of_halts h
  stop_near_end (oneD_fits (by decide) (by decide)) (oneD_any _ _) still_P word_200 a b

end H66280.End
