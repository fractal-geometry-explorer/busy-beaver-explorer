-- Copied by tools/cafit/twinport.py from holdouts/1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/lean/Bounce.lean, imports renamed; do not edit by hand.
import P121862.Machine
import P121862.watch.Pascal

/-!
# One bounce of this machine's zone is one row of Pascal's triangle mod 2 (no assumption)

`Twin.lean` shows that this machine (bbchallenge 121862) runs like its twin, the Pascal machine
1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF, slowed down, up to the first "break" at the right end.  Here the bulk is
proved directly from this machine's own table, with no break hypothesis: at a right turn, E on a frozen block `1 1 1`
with the zone (a word of 4-cell letters `u = 1110`, `v = 1111`) to its left, one bounce brings the head back to a right
turn with the zone `tmap ws`: the running XOR of `ws 1` read from the right, one row further down Pascal's triangle
mod 2, exactly as `H75625.bounce` says for the twin.  The list functions (`zl`, `tmap`, `sweepR`, ...) are those of
`watch/Pascal.lean` (identical to the twin's `Pascal.lean`), so `closed_form` (Lucas' theorem) applies as it stands.

The only difference from the twin is the leftward sweep.  The twin walks left over 1s in D; this machine carries a
hole (a 0) left in B, C, D, three steps a cell, and fills it when the walk ends.  So at even parity the head is in B
and the cell to its right is the hole (`hole false R` is `R` with its first cell, a 1, replaced by 0); at odd parity
it is in D, like the twin's C, on identical tape.  Per letter (`msweep1`): D on `u` 10 steps, D on `v` 4, B on `u` 6,
B on `v` 12; the letters it leaves are the twin's.  The rightward sweep (F, A, E) is the twin's step for step.

Kernel only (no `native_decide`).  This file is the CA-fit bulk of the slow-twin table; its four relatives
(1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD, 1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD,
1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA, 1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE) get it through
`tools/cafit/twinport.py`.
-/

namespace H121862

open TM
open H75625W (lt zl sx tmap ol rl sweepR par rsweepL pre npre titer)

/-- The head on the first cell of the tape `X` to its left. -/
def onL (X R : Tape) (q : St) : Config := ⟨tail X, cons (X 0) R, q⟩

theorem eta (X : Tape) : X = cons (X 0) (tail X) := by
  funext n; cases n <;> rfl

/-- The state of the leftward sweep: D at odd parity (`true`), B at even parity (`false`). -/
def mst : Bool → St
  | true => .D
  | false => .B

/-- The tape right of the head: as the twin's at odd parity; at even parity its first cell (a 1) is the hole. -/
def hole : Bool → Tape → Tape
  | true, R => R
  | false, R => cons false (tail R)

/-- Steps for one letter `a` at parity `q`. -/
def mk : Bool → Bool → Nat
  | true, true => 10
  | false, true => 4
  | true, false => 6
  | false, false => 12

/-- One letter of the leftward sweep. -/
theorem msweep1 (a q : Bool) (Y R : Tape) (hR : q = false → R 0 = true) :
    steps (mk a q) (onL (app (lt a) Y) (hole q R) (mst q)) =
      some (onL Y (hole (bne q a) (app (ol (bne q a)) R)) (mst (bne q a))) := by
  rw [eta Y]
  cases q
  · have h1 : R = cons true (tail R) := by rw [← hR rfl]; exact eta R
    rw [h1]
    cases a <;> cases h : Y 0 <;> rfl
  · cases a <;> cases h : Y 0 <;> rfl

/-- Steps of the leftward sweep over a word. -/
def msteps : Bool → List Bool → Nat
  | _, [] => 0
  | q, a :: ws => mk a q + msteps (bne q a) ws

/-- The leftward sweep over the whole zone. -/
theorem msweep (ws : List Bool) (S : Tape) :
    ∀ (q : Bool) (R : Tape), (q = false → R 0 = true) →
      steps (msteps q ws) (onL (zl ws S) (hole q R) (mst q)) =
        some (onL S (hole (par q ws) (sweepR q ws R)) (mst (par q ws))) := by
  induction ws with
  | nil => intro q R _; rfl
  | cons a ws ih =>
    intro q R hR
    have h2 := ih (bne q a) (app (ol (bne q a)) R) (fun h => by rw [h]; rfl)
    exact steps_seq trans (msweep1 a q (zl ws S) R hR) h2

/-- At even parity the sweep's output starts with a 1 (the newest letter is `v = 1111`). -/
theorem sweepR_head (ws : List Bool) :
    ∀ (q : Bool) (R : Tape), (q = false → R 0 = true) → par q ws = false → sweepR q ws R 0 = true := by
  induction ws with
  | nil => intro q R hR hp; exact hR hp
  | cons a ws ih =>
    intro q R _ hp
    exact ih (bne q a) (app (ol (bne q a)) R) (fun h => by rw [h]; rfl) hp

/-- Steps at the left end. -/
def mlsteps : Bool → Bool → Nat
  | false, true => 7
  | false, false => 5
  | true, true => 3
  | true, false => 9

/-- The left end: in B the hole is filled; either way F starts the rightward sweep after `1 1`, prefix as the twin's. -/
theorem mlend (p q : Bool) (R : Tape) (hR : q = false → R 0 = true) :
    steps (mlsteps p q) (onL (pre p) (hole q R) (mst q)) = some ⟨app [true, true] (pre (bne p q)), R, .F⟩ := by
  cases q
  · have h1 : R = cons true (tail R) := by rw [← hR rfl]; exact eta R
    rw [h1]
    cases p
    · show steps 5 ⟨tail blank, cons (blank 0) (cons false (tail (cons true (tail R)))), .B⟩ =
        some ⟨cons true (cons true blank), cons true (tail R), .F⟩
      rw [tail_blank]; rfl
    · show steps 9 ⟨tail (cons true blank), cons true (cons false (tail (cons true (tail R)))), .B⟩ =
        some ⟨cons true (cons true (cons true blank)), cons true (tail R), .F⟩
      rw [tail_cons]; rfl
  · cases p
    · show steps 7 ⟨tail blank, cons (blank 0) R, .D⟩ = some ⟨cons true (cons true (cons true blank)), R, .F⟩
      rw [tail_blank]
      show steps 7 ⟨blank, cons false R, .D⟩ = some ⟨cons true (cons true (cons true blank)), R, .F⟩
      rfl
    · show steps 3 ⟨tail (cons true blank), cons true R, .D⟩ = some ⟨cons true (cons true blank), R, .F⟩
      rw [tail_cons]; rfl

/-- One letter of the rightward sweep (F, A, E as in the twin). -/
theorem rsweep1 (c : Bool) (L R : Tape) :
    steps 4 ⟨L, app (ol c) R, .F⟩ = some ⟨app (rl c) L, R, .F⟩ := by
  cases c <;> rfl

/-- The rightward sweep over everything the leftward sweep left. -/
theorem rsweep (ws : List Bool) :
    ∀ (q : Bool) (L R : Tape), steps (4 * ws.length) ⟨L, sweepR q ws R, .F⟩ = some ⟨rsweepL q ws L, R, .F⟩ := by
  induction ws with
  | nil => intro q L R; rfl
  | cons a ws ih =>
    intro q L R
    have h1 := ih (bne q a) L (app (ol (bne q a)) R)
    have h2 := rsweep1 (bne q a) (rsweepL (bne q a) ws L) R
    have e : 4 * (a :: ws).length = 4 * ws.length + 4 := by simp [List.length]; omega
    rw [e]
    exact steps_seq trans h1 h2

/-- **One bounce.**  From a right turn with zone `ws` (prefix `p`) and frozen tape `1 1 1 R`, the machine comes back to
a right turn with zone `tmap ws`, prefix `npre p ws`, and frozen tape `1 R`: the twin's `bounce`, with this machine's
step count. -/
theorem bounce (ws : List Bool) (p : Bool) (R : Tape) :
    steps (1 + msteps true ws + mlsteps p (par true ws) + 4 * ws.length + 2)
      ⟨zl ws (pre p), cons true (cons true (cons true R)), .E⟩ =
      some ⟨zl (tmap ws) (pre (npre p ws)), cons true R, .E⟩ := by
  have h0 : steps 1 ⟨zl ws (pre p), cons true (cons true (cons true R)), .E⟩ =
      some (onL (zl ws (pre p)) (hole true (cons false (cons true (cons true R)))) (mst true)) := rfl
  have h1 := msweep ws (pre p) true (cons false (cons true (cons true R))) (fun h => by cases h)
  have hh := sweepR_head ws true (cons false (cons true (cons true R))) (fun h => by cases h)
  have h2 := mlend p (par true ws) (sweepR true ws (cons false (cons true (cons true R)))) hh
  have h3 := rsweep ws true (app [true, true] (pre (bne p (par true ws)))) (cons false (cons true (cons true R)))
  have h4 : steps 2 ⟨rsweepL true ws (app [true, true] (pre (bne p (par true ws)))), cons false (cons true (cons true R)), .F⟩ =
      some ⟨cons false (cons true (rsweepL true ws (app [true, true] (pre (bne p (par true ws)))))), cons true R, .E⟩ := rfl
  have e : cons false (cons true (rsweepL true ws (app [true, true] (pre (bne p (par true ws)))))) =
      zl (tmap ws) (pre (npre p ws)) := by
    rw [H75625W.regroup]; rfl
  rw [e] at h4
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h3) h4

/-- `k` bounces against a frozen block of `2k + 1` cells. -/
theorem bounces (k : Nat) : ∀ (ws : List Bool) (p : Bool) (R : Tape), ∃ n p',
    steps n ⟨zl ws (pre p), cons true (rep k [true, true] R), .E⟩ =
      some ⟨zl (titer k ws) (pre p'), cons true R, .E⟩ := by
  induction k with
  | zero => intro ws p R; exact ⟨0, p, rfl⟩
  | succ k ih =>
    intro ws p R
    obtain ⟨n, p', h⟩ := ih (tmap ws) (npre p ws) R
    exact ⟨_ + n, p', steps_seq trans (bounce ws p (rep k [true, true] R)) h⟩

end H121862
