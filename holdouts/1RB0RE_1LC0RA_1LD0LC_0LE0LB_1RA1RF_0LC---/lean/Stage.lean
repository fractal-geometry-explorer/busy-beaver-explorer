/-!
# 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---: the counter's stage rule, and why low pairs can be skipped

The outside halting proof (shok-ing/bb6) describes each bounce as one update of a counter of pairs of 3-cell blocks
(`a = 010`, `b = 011`), each pair `bb`, `ba`, `ab` or `aa` (states `Q0..Q3`, `q = 2x + y` with `a = 1`). A signal
enters the lowest pair; each pair updates and passes a signal up or stops it. The wall sends `O0` when its length is
odd and `E` when it is even, and grows by one block each bounce, so the signals entering alternate `O0, E, O0, ...`.

This file states that rule (as in their README, written out here) and checks, for small depths, the fact their GPU
run is built on: the lowest `k` pairs return to their state after `4^k` bounces, from every starting state and either
parity (their Rocq file `Period.v` proves this for every `k`), and a row of `ab`/`aa` pairs passes exactly `3^k`
signals up in that time. Here it is checked by evaluation: by Lean's kernel for `k ≤ 3`, by compiled code for `k ≤ 6`. That the machine follows this
rule is their Rocq proof (`Counter.v`, `Sweep.v`), not checked in Lean here.
-/

namespace H45361Stage

inductive Sg where
  | E | O0 | O1 | N
  deriving DecidableEq, Repr

/-- A pair: `Q0 = bb`, `Q1 = ba`, `Q2 = ab`, `Q3 = aa`. -/
inductive Q where
  | Q0 | Q1 | Q2 | Q3
  deriving DecidableEq, Repr

/-- One pair receives a signal: its new state and the signal it passes up (`N` = none).
`O0`: unchanged, passes `O1` if y = a, `O0` if y = b. `O1`: x flips; if x was a, passes `O1` if y = a, `O0` if
y = b; if x was b, stops. `E`: if x = b, unchanged and passes `E`; if x = a, y flips, and `E` passes on if y was a. -/
def stage : Q → Sg → Q × Sg
  | q, .N => (q, .N)
  | .Q0, .E => (.Q0, .E)   | .Q1, .E => (.Q1, .E)   | .Q2, .E => (.Q3, .N)   | .Q3, .E => (.Q2, .E)
  | .Q0, .O0 => (.Q0, .O0) | .Q1, .O0 => (.Q1, .O1) | .Q2, .O0 => (.Q2, .O0) | .Q3, .O0 => (.Q3, .O1)
  | .Q0, .O1 => (.Q2, .N)  | .Q1, .O1 => (.Q3, .N)  | .Q2, .O1 => (.Q0, .O0) | .Q3, .O1 => (.Q1, .O1)

/-- One bounce through a row of pairs (lowest first): the new row and the signal leaving the top. -/
def bounce : List Q → Sg → List Q × Sg
  | [], s => ([], s)
  | q :: qs, s => let (q', s') := stage q s; let (qs', t) := bounce qs s'; (q' :: qs', t)

/-- `n` bounces from wall parity `odd`: the final row and the number of signals that left the top. -/
def bounces : Nat → Bool → List Q → List Q × Nat
  | 0, _, row => (row, 0)
  | n + 1, odd, row =>
    let (row', t) := bounce row (if odd then .O0 else .E)
    let (row'', c) := bounces n (!odd) row'
    (row'', c + (if t == .N then 0 else 1))

/-- All rows of `k` pairs. -/
def rows : Nat → List (List Q)
  | 0 => [[]]
  | k + 1 => (rows k).flatMap fun r => [.Q0, .Q1, .Q2, .Q3].map (· :: r)

/-- Rows of `k` pairs whose every pair is `ab` or `aa` (the state of a fresh counter: unused pairs are `ab`). -/
def rowsA : Nat → List (List Q)
  | 0 => [[]]
  | k + 1 => (rowsA k).flatMap fun r => [.Q2, .Q3].map (· :: r)

/-- The period fact at depth `k`: every row of `k` pairs, from either parity, is back after `4^k` bounces; and a row
of `ab`/`aa` pairs passes exactly `3^k` signals up in that time. (Rows with `bb` or `ba` pairs pass more: a pair
whose first block is `b` lets every `O0` and `E` through.) -/
def periodOk (k : Nat) : Bool :=
  (rows k).all (fun r => [true, false].all fun odd => (bounces (4 ^ k) odd r).1 == r) &&
  (rowsA k).all (fun r => [true, false].all fun odd => (bounces (4 ^ k) odd r).2 == 3 ^ k)

theorem period_kernel : periodOk 1 = true ∧ periodOk 2 = true ∧ periodOk 3 = true := by decide +kernel

theorem period_native : periodOk 4 = true ∧ periodOk 5 = true ∧ periodOk 6 = true := by native_decide

/-- `4^k` is the least common period: starting with an `E`, after `4^(k-1)` bounces some row of `k` pairs is
elsewhere (k = 1..4). -/
theorem period_least : (List.range 4).all (fun j =>
    (rows (j + 1)).any fun r => (bounces (4 ^ j) false r).1 != r) = true := by decide +kernel

end H45361Stage
