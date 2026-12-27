import Stack

/-! # The two holdouts with this table never halt if the rules always have an answer

`Stack.lean` turns the table of 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC into rules on a stack of numbers.  Here are the first
stages of the two holdouts with this table from which the rules are followed, each reached from blank tape (checked by the
kernel), and the conditions that follow from them.  Whatever stands left of the levels stays as it is while the rules have an answer. -/

namespace H99408

open TM

/-- The run of `n` steps from blank tape in state `q`, cell by cell. -/
theorem start_of {q : St} {n : Nat} {l : List Bool} (h : fsteps n (FCfg.blank q) = some ⟨l, [], .B⟩) :
    steps n (blankCfg q) = some ⟨app l blank, blank, .B⟩ := blank_reaches trans h

/-- `n` copies of a word. -/
def pw (n : Nat) (w : List Bool) : List Bool := (List.replicate n w).flatten

def wM : Mk → List Bool
  | .a => [true, true, true, true, false, true] ++ pw 7 [true, false]
  | .b => [false, true, false, true] ++ pw 7 [true, false]
  | .c => [true, true, false, true, true, false]

/-- The cells of the levels, of `(0111)^x 01 01 01 1011 01`, and of `w` left of them, written backwards. -/
def cellsOf (lv : List (Nat × Mk)) (x : Nat) (w : List Bool) : List Bool :=
  [true, false, true, true, false, true] ++ pw 3 [true, false] ++ pw x [true, true, true, false] ++
    lv.flatMap (fun p => wM p.2 ++ pw p.1 [true, true, true, false]) ++ w

/-- The first stage of the run from blank tape: `111`, then the runs 9 b, 4 c, 1 b, 12 c, and 12 with the list 3, 1. -/
def first1 : Sk := .up [(12, .c), (1, .b), (4, .c), (9, .b)] 12 3 [1]

set_option maxRecDepth 10000 in
theorem blank_start : steps 21931 init = some (first1.cfg (app [true, true, true] blank)) :=
  start_of (l := cellsOf [(12, .c), (1, .b), (4, .c), (9, .b)] 12 [true, true, true]) (by decide +kernel)

/-- **If the rules always have an answer from the first stage on, the machine never halts from blank tape.** -/
theorem not_halts_blank_rules (h : ∀ n, rules n first1 ≠ none) : ¬ HaltsFromBlank := fun hh =>
  not_halts_of_rules _ first1 ⟨by decide, by decide⟩ h ((halts_iff_of_steps' trans blank_start).mp hh)

/-! ## The sister 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB

It is this table with other names of the states, started in our state C. -/

/-- The table of 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB. -/
def sis : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .L, .F)
  | .B, false => some (false, .R, .C) | .B, true => some (true, .R, .D)
  | .C, false => some (false, .L, .D) | .C, true => some (false, .R, .A)
  | .D, false => some (true, .R, .C) | .D, true => some (false, .R, .E)
  | .E, false => some (true, .R, .F) | .E, true => none
  | .F, false => some (true, .L, .A) | .F, true => some (false, .L, .B)

/-- Our name of a state of `sis`. -/
def nm : St → St
  | .A => .C | .B => .D | .C => .F | .D => .E | .E => .A | .F => .B

def ren (c : Config) : Config := ⟨c.l, c.r, nm c.st⟩

theorem ren_step (c : Config) : step (ren c) = (TM.step sis c).map ren := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h : r 0 <;> simp [step, TM.step, ren, nm, trans, sis, h]

theorem not_halts_sis {c : Config} (h : ¬ TM.Halts trans (ren c)) : ¬ TM.Halts sis c := by
  rintro ⟨n, d, hn, hd⟩
  refine h ⟨n, ren d, ?_, by show step (ren d) = none; rw [ren_step, hd]; rfl⟩
  clear h hd
  induction n generalizing c with
  | zero => cases hn; rfl
  | succ n ih =>
    cases hs : TM.step sis c with
    | none => simp [TM.steps, hs] at hn
    | some c1 =>
      have h1 : TM.steps sis n c1 = some d := by simpa [TM.steps, hs] using hn
      exact (steps_succ_of_step trans n (show TM.step trans (ren c) = some (ren c1) by
        rw [show TM.step trans (ren c) = _ from ren_step c, hs]; rfl)).trans (ih h1)

/-- The first stage of the sister's run: the runs 1 b, 4 c, 1 b, and 6 with the list 3, 1. -/
def first2 : Sk := .up [(1, .b), (4, .c), (1, .b)] 6 3 [1]

/-- The word left of these levels, written backwards. -/
def pre2 : List Bool := [true, true, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true,
  false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false,
  true, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, false, true,
  false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false,
  true, true, true, false, true, true, true, false, true, true, true, false, true, true, true]

theorem sister_start : steps 14025 (blankCfg .C) = some (first2.cfg (app pre2 blank)) :=
  start_of (l := cellsOf [(1, .b), (4, .c), (1, .b)] 6 pre2) (by decide +kernel)

/-- The same condition for 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB. -/
theorem not_halts_sister_rules (h : ∀ n, rules n first2 ≠ none) : ¬ TM.Halts sis (blankCfg .A) :=
  not_halts_sis (c := blankCfg .A) fun hh =>
    not_halts_of_rules _ first2 ⟨by decide, by decide⟩ h ((halts_iff_of_steps' trans sister_start).mp hh)

end H99408
