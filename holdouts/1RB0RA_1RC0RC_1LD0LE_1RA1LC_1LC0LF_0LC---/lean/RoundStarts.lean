import Round
import Starts

/-!
# The round theorem for the three other starts of this table

`Round.lean` proves for this machine (start A) that it never halts if the round map `next` is defined on every
round word from `VKQ` (`nonhalt_of_rounds`).  `next_sound` is about the table, not the start, so the same holds for
the three holdouts that are this table started in another state (`Starts.lean`), each from its own first round word:

| holdout | start | first round word | theorem |
|---|---|---|---|
| 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- | B | `KQ`, step 8 | `startB_nonhalt_of_rounds` |
| 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA--- (mirrored) | C | `KVQ`, step 22 | `startC_nonhalt_of_rounds` |
| 1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB--- (mirrored) | E | `VQQ`, step 34 | `startE_nonhalt_of_rounds` |

and the round map is defined for 50 rounds from each of these words (`native_decide`, `roundsB_50` and so on).
-/

namespace H130046

open TM

theorem roundB : steps 8 (blankCfg .B) = some (rcfg (cellsW [.K, .Q])) := by
  have h := blank_reaches trans (n := 8) (q := .B)
    (c := ⟨[false, false, false, true], [], .A⟩) (by decide)
  refine h.trans ?_
  show some (⟨app [false, false, false, true] blank, blank, .A⟩ : Config) = _
  have e : app [false, false, true, false] blank = app [false, false, true] blank := by
    show cons false (cons false (cons true (cons false blank))) = _
    rw [cons_false_blank]; rfl
  simp only [rcfg, cellsW, Tok.cells, List.append_nil, List.cons_append, List.nil_append, e]
  rfl

theorem roundC : steps 22 (blankCfg .C) = some (rcfg (cellsW [.K, .V, .Q])) := by
  have h := blank_reaches trans (n := 22) (q := .C)
    (c := ⟨[false, false, false, true, true, false, false, true], [], .A⟩) (by decide)
  refine h.trans ?_
  show some (⟨app [false, false, false, true, true, false, false, true] blank, blank, .A⟩ : Config) = _
  have e : app [false, false, true, true, false, false, true, false] blank =
      app [false, false, true, true, false, false, true] blank := by
    show cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons false blank))))))) = _
    rw [cons_false_blank]; rfl
  simp only [rcfg, cellsW, Tok.cells, List.append_nil, List.cons_append, List.nil_append, e]
  rfl

theorem roundE : steps 34 (blankCfg .E) = some (rcfg (cellsW [.V, .Q, .Q])) := by
  have h := blank_reaches trans (n := 34) (q := .E)
    (c := ⟨[false, true, true, false, false, true, false, true], [], .A⟩) (by decide)
  refine h.trans ?_
  show some (⟨app [false, true, true, false, false, true, false, true] blank, blank, .A⟩ : Config) = _
  have e : app [true, true, false, false, true, false, true, false] blank =
      app [true, true, false, false, true, false, true] blank := by
    show cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false blank))))))) = _
    rw [cons_false_blank]; rfl
  simp only [rcfg, cellsW, Tok.cells, List.append_nil, List.cons_append, List.nil_append, e]
  rfl

/-- The table started in `q` never halts if the round map is defined on every round word from `u0`, a round word
the run reaches. -/
theorem nonhalt_from {q : St} {n : Nat} {u0 : List Tok} (h0 : steps n (blankCfg q) = some (rcfg (cellsW u0)))
    (hall : ∀ k, ∃ u, iterF next k u0 = some u) : ¬ Halts trans (blankCfg q) :=
  frames_no_halt trans (fun u => rcfg (cellsW u)) next (fun _ => True)
    (fun u u' _ h => next_sound u u' h) (fun _ _ _ _ => trivial) h0 trivial hall

/-- **1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- never halts if the round map is defined on every round word from
`KQ`.** -/
theorem startB_nonhalt_of_rounds (hall : ∀ k, ∃ u, iterF next k [.K, .Q] = some u) :
    ¬ Halts startB (blankCfg .A) := by
  rw [show (blankCfg .A : Cfg St) = blankCfg (toStartB .B) from rfl,
    TM.halts_rename trans startB toStartB startB_table .B]
  exact nonhalt_from roundB hall

/-- **1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA--- never halts if the round map is defined on every round word from
`KVQ`.** -/
theorem startC_nonhalt_of_rounds (hall : ∀ k, ∃ u, iterF next k [.K, .V, .Q] = some u) :
    ¬ Halts startC (blankCfg .A) := by
  rw [show (blankCfg .A : Cfg St) = blankCfg (toStartC .C) from rfl,
    TM.halts_mirror trans startC toStartC startC_table .C]
  exact nonhalt_from roundC hall

/-- **1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB--- never halts if the round map is defined on every round word from
`VQQ`.** -/
theorem startE_nonhalt_of_rounds (hall : ∀ k, ∃ u, iterF next k [.V, .Q, .Q] = some u) :
    ¬ Halts startE (blankCfg .A) := by
  rw [show (blankCfg .A : Cfg St) = blankCfg (toStartE .E) from rfl,
    TM.halts_mirror trans startE toStartE startE_table .E]
  exact nonhalt_from roundE hall

/-- The round map is defined for 50 rounds from each first round word (word lengths 39,592, 42,978 and 49,576
tokens).  Evaluated with `native_decide`. -/
theorem roundsB_50 : (iterF next 50 [.K, .Q]).map List.length = some 39592 := by native_decide
theorem roundsC_50 : (iterF next 50 [.K, .V, .Q]).map List.length = some 42978 := by native_decide
theorem roundsE_50 : (iterF next 50 [.V, .Q, .Q]).map List.length = some 49576 := by native_decide

end H130046
