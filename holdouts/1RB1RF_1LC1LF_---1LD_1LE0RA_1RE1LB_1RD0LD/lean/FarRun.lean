import LongRun

/-!
Runs the simulator of `LongRun.lean` as far as one likes and prints the size of the state after every block of operations
(computed, no theorem).  After `check.sh`, in this folder:
`LEAN_PATH=../../../tools/lean/out:out lean --run FarRun.lean 1000000 300`.
-/

def main (a : List String) : IO Unit := do
  let n := a[0]!.toNat!
  let mut s := H25899.first
  for i in [0:a[1]!.toNat!] do
    match H25899.rrun n s with
    | none => IO.println "halt"; return
    | some q =>
      s := q
      IO.println s!"{(i + 1) * n} operations: {q.L.length} + {q.R.length} runs, more than 2^{q.t.log2} moves"
