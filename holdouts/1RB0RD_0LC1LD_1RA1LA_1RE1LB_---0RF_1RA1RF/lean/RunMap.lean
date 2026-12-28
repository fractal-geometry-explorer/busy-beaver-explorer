/-!
# 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF as a program on two lists of runs

Between moves the tape is runs of 1s with single 0s between them.  A side is the list of its runs, nearest to the head
first; a stretch of single 1s (`10101...`) is one entry.  `next` makes one move; `RunMapProof.lean` proves that it follows
the machine and that the number it returns is at most the number of machine steps.
-/

namespace H8646

/-- `run r L`: a run of `r` ones and the gap behind it.  `ones m L`: `m + 1` single ones, each with the gap behind it. -/
inductive Runs where
  | nil
  | run (r : Nat) (L : Runs)
  | ones (m : Nat) (L : Runs)

/-- `m + 1` single ones on top. -/
@[inline] def pushOnes (m : Nat) (L : Runs) : Runs :=
  match L with
  | .ones k T => .ones (k + m + 1) T
  | L => .ones m L

/-- `n` single ones on top. -/
@[inline] def pushN (n : Nat) (L : Runs) : Runs :=
  if n = 0 then L else pushOnes (n - 1) L

/-- A run of `r` on top. -/
@[inline] def push (r : Nat) (L : Runs) : Runs :=
  if r = 1 then pushOnes 0 L else .run r L

/-- Off with the nearest run: `K` gets its length and what is left (length 0 at the end of the tape). -/
@[inline] def pop {α : Type} (L : Runs) (K : Nat → Runs → α) : α :=
  match L with
  | .nil => K 0 .nil
  | .run r T => K r T
  | .ones m T => K 1 (if m = 0 then T else .ones (m - 1) T)

/-- One move and a lower bound of its machine steps.  `next false k L R`: C on the last cell of a run of `k + 1`.
`next true x L R`: F on the first cell of a run of `x`, or on the gap if `x = 0`.  `K` gets the next position and the steps,
`z` is the result where no rule applies (a halt, or a case that does not occur). -/
@[inline] def next {α : Type} (z : α) (K : Bool → Nat → Runs → Runs → Nat → α) (f : Bool) (x : Nat) (L R : Runs) : α :=
  if f then
    match R with
    | .nil => K false (x + 1) L .nil (x + 3)
    | .run r R => if 2 ≤ r then K false x L (push (r - 1) R) (x + 4) else z
    | .ones m R =>
      pop R fun r R' =>
        if m % 2 = 0 then
          if 1 ≤ r then K true (r - 1) (pushOnes m (push (x + 1) L)) R' (x + 2 * m) else z
        else if 2 ≤ r then K false 0 (pushN m (push (x + 1) L)) (push (r - 1) R') (x + 2 * m)
        else match R with
          | .nil => K false 1 (pushN m (push (x + 1) L)) .nil (x + 2 * m)
          | _ => z
  else
    -- C zigzags over its run and joins the run behind it, `y`; the head arrives at the next gap in state B or D
    let R := pushN (x / 2) R
    pop L fun y T =>
      if (x + y) % 2 = 0 then
        match T with
        | .nil => K true (y + x % 2 + 3) (.ones 0 .nil) R (2 * x + 4)
        | T => pop T fun k T' => if k = 0 then z else K false (k - 1) T' (push (y + x % 2 + 2) R) (2 * x + 4)
      else pop T fun k T' => K true (y + x % 2 + 1) (push (k + 1) T') R (2 * x + 4)

/-- Moves until `n` steps are counted. -/
def go (n : Nat) : Nat → Bool → Nat → Runs → Runs → Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, f, x, L, R, t =>
    next false (fun f x L R d => if n ≤ t + d then true else go n fuel f x L R (t + d)) f x L R

/-- Is there no halt in the first `n` steps?  The start is the tape after 138 steps: F on `111`, `10` on its left. -/
def goBlank (n fuel : Nat) : Bool := go n fuel true 3 (.ones 0 .nil) (.run 6 (.ones 0 (.run 4 .nil))) 138

end H8646
