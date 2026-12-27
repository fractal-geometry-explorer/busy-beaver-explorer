import Clock

/-!
# The first layer of the right half of `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`

`Clock.lean` reduces the third machine to its right half: started at `counter 1 0`, it never halts if the right half
answers `3 * 2^k` visits in `A` and then `3 * 2^k` visits in `E`, for every width `k`. This file peels off the first
twelve cells of that right half, for every width and whatever stands behind them.

From width 2 on, the twelve cells read `P0 = 0110 1100 1101`. They divide the clock's visits by three:

* `a0`, `a1`, `a2`: in an `A` phase the first word counts the visits `0110`, `0010`, `1110`; every third visit sends the
  head on into the tape `X` behind, twice in state `E`, and the cells are `P0` again;
* `e0`, `e1`, `e2`: in an `E` phase the cells go `P0`, `Q1 = 0110 1101 1101`, `Q2 = 0110 1100 0101`, `P0`; the first
  of three visits stays in the cells, the other two go on into `X` in state `F`.

Each visit into `X` must come back in state `C` (`Ans`). So (`phaseA`, `phaseE`, `never_halts3`) the machine never
halts if `X` answers, for every width `k`, first `2 * 2^k` visits in `E`, then `2 * 2^k` visits in `F`, each back in
`C`. `start3'`: from blank tape the machine reaches width 2 with `P0` followed by `X0 = 1001 1001 1001 1` after 508
steps, and halts exactly if it halts from there. The tape `X0` is the block of `nd` digits of `FullBlock.lean`, which
counts the `E` visits; what the `F` visits do to it is not proved here.
-/

namespace Trio

open TM

def bits (l : List Nat) : List Bool := l.map (· == 1)

def P0 : List Bool := bits [0,1,1,0, 1,1,0,0, 1,1,0,1]
def P1 : List Bool := bits [0,0,1,0, 1,1,0,0, 1,1,0,1]
def P2 : List Bool := bits [1,1,1,0, 1,1,0,0, 1,1,0,1]
def Q1 : List Bool := bits [0,1,1,0, 1,1,0,1, 1,1,0,1]
def Q2 : List Bool := bits [0,1,1,0, 1,1,0,0, 0,1,0,1]

/-- A visit to `X` in state `s` that comes back in `C` after `j` steps and leaves `Y`. -/
def Ans (s : St) (X Y : Tape) (j : Nat) : Prop := ∀ L, steps j ⟨L, X, s⟩ = some (onL L Y .C)

/-- `n` such visits in a row, all in state `s`. -/
inductive Answers (s : St) : Nat → Tape → Tape → Prop where
  | zero (X) : Answers s 0 X X
  | succ {n j X Y Z} : Ans s X Y j → Answers s n Y Z → Answers s (n + 1) X Z

/-! ## The six visits -/

theorem a0 (X : Tape) : ∀ L, steps 3 ⟨L, app P0 X, .A⟩ = some (onL L (app P1 X) .B) := fun _ => rfl

theorem a1 (X : Tape) : ∀ L, steps 3 ⟨L, app P1 X, .A⟩ = some (onL L (app P2 X) .D) := fun _ => rfl

theorem a2 {X X' Y : Tape} {j j' : Nat} (h : Ans .E X X' j) (h' : Ans .E X' Y j') :
    ∀ L, steps (14 + j + 1 + j' + 12) ⟨L, app P2 X, .A⟩ = some (onL L (app P0 Y) .B) := by
  intro L
  have s1 : steps 14 ⟨L, app P2 X, .A⟩ = some ⟨app (bits [0,1,0,1,1,1,0,1,1,0,1,1]) L, X, .E⟩ := rfl
  have s2 : steps 1 (onL (app (bits [0,1,0,1,1,1,0,1,1,0,1,1]) L) X' .C) =
      some ⟨app (bits [1,1,0,1,1,1,0,1,1,0,1,1]) L, X', .E⟩ := rfl
  have s3 : steps 12 (onL (app (bits [1,1,0,1,1,1,0,1,1,0,1,1]) L) Y .C) = some (onL L (app P0 Y) .B) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 (h _)) s2) (h' _)) s3

theorem e0 (X : Tape) : ∀ L, steps 25 ⟨L, app P0 X, .E⟩ = some (onL L (app Q1 X) .B) := fun _ => rfl

theorem e1 {X Y : Tape} {j : Nat} (h : Ans .F X Y j) :
    ∀ L, steps (14 + j + 20) ⟨L, app Q1 X, .E⟩ = some (onL L (app Q2 Y) .B) := by
  intro L
  have s1 : steps 14 ⟨L, app Q1 X, .E⟩ = some ⟨app (bits [1,1,0,1,1,1,0,0,1,0,1,1]) L, X, .F⟩ := rfl
  have s2 : steps 20 (onL (app (bits [1,1,0,1,1,1,0,0,1,0,1,1]) L) Y .C) = some (onL L (app Q2 Y) .B) := rfl
  exact steps_seq trans (steps_seq trans s1 (h _)) s2

theorem e2 {X Y : Tape} {j : Nat} (h : Ans .F X Y j) :
    ∀ L, steps (22 + j + 12) ⟨L, app Q2 X, .E⟩ = some (onL L (app P0 Y) .B) := by
  intro L
  have s1 : steps 22 ⟨L, app Q2 X, .E⟩ = some ⟨app (bits [1,1,0,1,1,1,0,1,1,0,1,1]) L, X, .F⟩ := rfl
  have s2 : steps 12 (onL (app (bits [1,1,0,1,1,1,0,1,1,0,1,1]) L) Y .C) = some (onL L (app P0 Y) .B) := rfl
  exact steps_seq trans (steps_seq trans s1 (h _)) s2

/-! ## Whole phases -/

theorem phaseA3 (n : Nat) : ∀ X Z, Answers .E (2 * n) X Z → ∃ K, Visits .A (3 * n) K (app P0 X) (app P0 Z) := by
  induction n with
  | zero => intro X Z h; cases h; exact ⟨0, .zero _⟩
  | succ n ih =>
    intro X Z h
    rw [(by omega : 2 * (n + 1) = 2 * n + 1 + 1)] at h
    rw [(by omega : 3 * (n + 1) = 3 * n + 1 + 1 + 1)]
    cases h with
    | succ h1 h =>
      cases h with
      | succ h2 h =>
        obtain ⟨K, hK⟩ := ih _ _ h
        exact ⟨_, .succ (.inl rfl) (a0 X) (.succ (.inr rfl) (a1 X) (.succ (.inl rfl) (a2 h1 h2) hK))⟩

theorem phaseE3 (n : Nat) : ∀ X Z, Answers .F (2 * n) X Z → ∃ K, Visits .E (3 * n) K (app P0 X) (app P0 Z) := by
  induction n with
  | zero => intro X Z h; cases h; exact ⟨0, .zero _⟩
  | succ n ih =>
    intro X Z h
    rw [(by omega : 2 * (n + 1) = 2 * n + 1 + 1)] at h
    rw [(by omega : 3 * (n + 1) = 3 * n + 1 + 1 + 1)]
    cases h with
    | succ h1 h =>
      cases h with
      | succ h2 h =>
        obtain ⟨K, hK⟩ := ih _ _ h
        exact ⟨_, .succ (.inl rfl) (e0 X) (.succ (.inl rfl) (e1 h1) (.succ (.inl rfl) (e2 h2) hK))⟩

/-- **The first layer.** If the tape behind `P0` answers `2 * 2^k` visits in `E` and then `2 * 2^k` visits in `F`, each
back in `C`, for every width `k ≥ 2`, the machine never halts from width 2. -/
theorem never_halts3 (X Y : Nat → Tape)
    (hE : ∀ j, Answers .E (2 * 2 ^ (2 + j)) (X j) (Y j))
    (hF : ∀ j, Answers .F (2 * 2 ^ (2 + j)) (Y j) (X (j + 1))) :
    ¬ Halts trans ⟨counter 2 0, app P0 (X 0), .A⟩ :=
  never_halts 2 (fun j => app P0 (X j)) (fun j => app P0 (Y j))
    (fun j => phaseA3 _ _ _ (hE j)) (fun j => phaseE3 _ _ _ (hF j))

def x0 : List Bool := bits [1,0,0,1, 1,0,0,1, 1,0,0,1, 1]

/-- The tape behind `P0` at the start of width 2: the digits `1001 1001 1001` (`nd 0`) and a top digit `1` followed by
blank tape, which reads as `1000` (`nd 1`). -/
def X0 : Tape := app x0 blank

theorem start3' : steps 508 (blankCfg .A) = some ⟨counter 2 0, app P0 X0, .A⟩ := by
  have h : steps 508 (blankCfg .A) = some ⟨counter 2 0, app (P0 ++ x0) blank, .A⟩ :=
    blank_reaches trans (c := ⟨cells 2 0, P0 ++ x0, .A⟩) (by decide +kernel)
  rw [h, X0, app_app]

/-- `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` halts from blank tape exactly if it halts from width 2 with `P0 X0`. -/
theorem machine3' : Halts trans (blankCfg .A) ↔ Halts trans ⟨counter 2 0, app P0 X0, .A⟩ :=
  halts_iff_of_steps trans start3'

/-- So `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` never halts if the tape `X0` answers the divided schedule. -/
theorem machine3_of_answers (X Y : Nat → Tape) (h0 : X 0 = X0)
    (hE : ∀ j, Answers .E (2 * 2 ^ (2 + j)) (X j) (Y j))
    (hF : ∀ j, Answers .F (2 * 2 ^ (2 + j)) (Y j) (X (j + 1))) :
    ¬ Halts trans (blankCfg .A) := by
  rw [machine3', ← h0]
  exact never_halts3 X Y hE hF

end Trio
