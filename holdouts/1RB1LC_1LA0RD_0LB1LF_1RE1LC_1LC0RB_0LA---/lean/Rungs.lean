import Nest
import Ladder

/-! # The pattern of the ladder of 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---, for every length

In the rules of `Nest.lean` the words of the ladder are lists: `10 (111)^k 11` is `[3k + 2]` (written A(k) below) and
`10 (111)^k 11011` is `[3k + 1, 2]` (B(k)).  When the head goes into such a word, `n` blocks of the main block behind it:

    A(k), k even       ->  A(3k/2 + 1)                       the head comes back               `A_even`
    A(k), k odd        ->  B((3k + 1)/2)                     and the main block turns into 1s  `A_odd`
    B(k), k even       ->  A(3k/2 + 2)                       the head comes back               `B_even`
    B(k), k = 3 mod 4  ->  A((9k + 21)/4)                    in two visits                     `B_three`
    B(k), k = 1 mod 4  ->  [3k' + 1, 25, 2], k' = (9k - 17)/4  in two visits (k >= 5)          `B_one`

So the ladder follows the map of the machine itself, `k -> 3k/2 + const` by the parity of `k`.  In the last line the new word is
a number with another tail, and what it becomes depends on the next binary digits of `k`: the same question one level down.

`not_halts_blank_rules`, `not_halts_sister1_rules`, `not_halts_sister2_rules`: the three holdouts with this table never halt if
the rules never run out.  This needs no list of words found by computing (compare `Graph` in `Ladder.lean`).

Kernel only. -/

namespace H65944

open TM

/-- The main block of `m` blocks alone, left end `e`. -/
abbrev top (m : Nat) (e : Bool) : Lft := ⟨[], m, e⟩

/-- The main block with one level in front. -/
abbrev two (n : Nat) (j : J) (m : Nat) (e : Bool) : Lft := ⟨[(n, j)], m, e⟩

/-- **The inner loop**: six 1s become three blocks, for one block of the main block. -/
theorem loop (c : Nat) : ∀ (n m : Nat) (e : Bool) (r : Nat) (L : List Nat), (r = 0 → L ≠ []) →
    ∃ k, rules k (.go (two n .z (m + c) e) (6 * c + r) L) = some (.go (two (n + 3 * c) .z m e) r L) := by
  induction c with
  | zero => intro n m e r L _; exact ⟨0, by rw [show 6 * 0 + r = r by omega]; rfl⟩
  | succ c ih =>
    intro n m e r L hr
    obtain ⟨k, hk⟩ := ih (n + 3) m e r L hr
    refine ⟨3 + k, rules_add ?_ (hk.trans ?_)⟩
    · rw [show 6 * (c + 1) + r = 6 * c + r + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      have h : ∀ q, (q = 0 → L ≠ []) → rules 3 (.go (two n .z (m + (c + 1)) e) (q + 1 + 1 + 1 + 1 + 1 + 1) L) =
          some (.go (two (n + 3) .z (m + c) e) q L) := by
        intro q hq
        cases q with
        | succ q => rfl
        | zero =>
          cases L with
          | nil => exact absurd rfl (hq rfl)
          | cons N L => rfl
      exact h _ (fun h0 => hr (by omega))
    · rw [show n + 3 + 3 * c = n + 3 * (c + 1) by omega]

theorem push_rule (l : Lft) {N : Nat} {L : List Nat} (h : N = 0 → L ≠ []) :
    rules 1 (.go l 0 (N :: L)) = some (.go (l.push 0 .z) N L) := by
  cases N with
  | succ N => rfl
  | zero =>
    cases L with
    | nil => exact absurd rfl (h rfl)
    | cons N L => rfl

/-- A word is entered, the loop runs `c` times, and `b` more rules end the visit. -/
theorem enter {c r m b : Nat} {e : Bool} {L : List Nat} {N : Nat} {s : Sk} (hN : N = 6 * c + r) (hr : r = 0 → L ≠ [])
    (h : rules b (.go (two (3 * c) .z m e) r L) = some s) : Run (.go (top (m + c) e) 0 (N :: L)) s := by
  subst hN
  obtain ⟨k, hk⟩ := loop c 0 m e r L hr
  rw [Nat.zero_add] at hk
  exact ⟨1 + (k + b), by omega, rules_add (push_rule _ (fun h0 => hr (by omega))) (rules_add hk h)⟩

/-- A(2h) becomes A(3h + 1). -/
theorem A_even (h m : Nat) (e : Bool) :
    Run (.go (top (m + h) e) 0 [3 * (2 * h) + 2]) (.go (top m !e) 0 [3 * (3 * h + 1) + 2]) :=
  enter (r := 2) (b := 3) (by omega) (by omega) rfl

/-- A(2h + 1) becomes B(3h + 2), and the main block turns into 1s. -/
theorem A_odd (h m : Nat) (e : Bool) :
    Run (.go (top (m + 1 + h) e) 0 [3 * (2 * h + 1) + 2]) (.cv (top m e) 0 [3 * (3 * h + 2) + 1, 2]) :=
  enter (r := 5) (b := 4) (by omega) (by omega) rfl

/-- B(2h) becomes A(3h + 2). -/
theorem B_even (h m : Nat) (e : Bool) :
    Run (.go (top (m + h) e) 0 [3 * (2 * h) + 1, 2]) (.go (top m !e) 0 [3 * (3 * h + 2) + 2]) :=
  enter (r := 1) (b := 4) (by omega) (by omega) rfl

/-- B(2h + 1) becomes [9h + 4, 7, 2]. -/
theorem B_odd (h m : Nat) (e : Bool) :
    Run (.go (top (m + 1 + h) e) 0 [3 * (2 * h + 1) + 1, 2]) (.go (top m !e) 0 [3 * (3 * h + 1) + 1, 7, 2]) :=
  enter (r := 4) (b := 12) (by omega) (by omega) rfl

/-- The word after B(4h + 3): it becomes A(9h + 12). -/
theorem C_three (h m : Nat) (e : Bool) :
    Run (.go (top (m + 1 + (3 * h + 2)) e) 0 [18 * h + 13, 7, 2]) (.go (top m !e) 0 [3 * (9 * h + 12) + 2]) := by
  have h1 : rules 8 (.go (two (9 * h + 6) .z (m + 1) e) 1 [7, 2]) = some (.go (top m !e) 0 [3 * (9 * h + 12) + 2]) := rfl
  exact enter (r := 1) (b := 8) (by omega) (by omega) (by rw [show 3 * (3 * h + 2) = 9 * h + 6 by omega]; exact h1)

/-- **B(k) for k = 3 mod 4** comes to A((9k + 21)/4) in two visits. -/
theorem B_three (h m : Nat) (e : Bool) :
    Run (.go (top (m + 5 * h + 5) e) 0 [3 * (4 * h + 3) + 1, 2]) (.go (top m e) 0 [3 * (9 * h + 12) + 2]) := by
  have h1 := B_odd (2 * h + 1) (m + 1 + (3 * h + 2)) e
  have h2 := C_three h m (!e)
  rw [Bool.not_not] at h2
  rw [show m + 1 + (3 * h + 2) + 1 + (2 * h + 1) = m + 5 * h + 5 by omega,
    show 3 * (2 * (2 * h + 1) + 1) + 1 = 3 * (4 * h + 3) + 1 by omega,
    show 3 * (3 * (2 * h + 1) + 1) + 1 = 18 * h + 13 by omega] at h1
  exact h1.trans h2

/-- The word after B(4h + 5). -/
theorem C_one (h m : Nat) (e : Bool) :
    Run (.go (top (m + 1 + (3 * h + 3)) e) 0 [18 * h + 22, 7, 2]) (.go (top m !e) 0 [3 * (9 * h + 7) + 1, 25, 2]) := by
  have h1 : rules 22 (.go (two (9 * h + 9) .z (m + 1) e) 4 [7, 2]) =
      some (.go (top m !e) 0 [3 * (9 * h + 7) + 1, 25, 2]) := rfl
  exact enter (r := 4) (b := 22) (by omega) (by omega) (by rw [show 3 * (3 * h + 3) = 9 * h + 9 by omega]; exact h1)

/-- **B(k) for k = 1 mod 4**, k >= 5: after two visits the word is a pair again, with k -> (9k - 17)/4 and 25, 2 behind it. -/
theorem B_one (h m : Nat) (e : Bool) :
    Run (.go (top (m + 5 * h + 7) e) 0 [3 * (4 * h + 5) + 1, 2]) (.go (top m e) 0 [3 * (9 * h + 7) + 1, 25, 2]) := by
  have h1 := B_odd (2 * h + 2) (m + 1 + (3 * h + 3)) e
  have h2 := C_one h m (!e)
  rw [Bool.not_not] at h2
  rw [show m + 1 + (3 * h + 3) + 1 + (2 * h + 2) = m + 5 * h + 7 by omega,
    show 3 * (2 * (2 * h + 2) + 1) + 1 = 3 * (4 * h + 5) + 1 by omega,
    show 3 * (3 * (2 * h + 2) + 1) + 1 = 18 * h + 22 by omega] at h1
  exact h1.trans h2

/-! ## The three holdouts -/

theorem knee_cfg (m : Nat) (e : Bool) : (Sk.cv (top m e) 1 []).cfg = Knee m e (app [true] blank) := rfl

theorem not_halts_rules {q : St} {n m : Nat} {e : Bool} (hs : steps n (blankCfg q) = some (Knee m e (app [true] blank)))
    (h : ∀ n, rules n (.cv (top m e) 1 []) ≠ none) : ¬ TM.Halts trans (blankCfg q) :=
  not_halts_back hs (not_halts_of_rules _ h)

/-- **If the rules never run out from 23 blocks and the word 1 on, the machine never halts from blank tape.** -/
theorem not_halts_blank_rules (h : ∀ n, rules n (.cv (top 23 true) 1 []) ≠ none) : ¬ HaltsFromBlank :=
  not_halts_rules blank_start h

/-- The same for 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA, from 5 blocks. -/
theorem not_halts_sister1_rules (h : ∀ n, rules n (.cv (top 5 true) 1 []) ≠ none) : ¬ TM.Halts sis1 (blankCfg .A) :=
  not_halts_map ren ren_step (not_halts_rules sister1_start h)

/-- The same for 1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---, from 6 blocks. -/
theorem not_halts_sister2_rules (h : ∀ n, rules n (.cv (top 6 false) 1 []) ≠ none) : ¬ TM.Halts sis2 (blankCfg .A) := by
  refine not_halts_map mir mir_step ?_
  have e : mir (blankCfg .A) = blankCfg .B := by
    show (⟨tail blank, cons false blank, .B⟩ : Config) = _
    rw [cons_false_blank]; rfl
  rw [e]
  exact not_halts_rules sister2_start h

end H65944
