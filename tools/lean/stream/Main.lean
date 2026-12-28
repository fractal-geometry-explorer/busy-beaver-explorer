import TM.Stream

/-! Tries the program of `TM/Stream.lean` on a machine given as text (`try.sh`).  The runs it reports are not theorems. -/

open TM TM.Stream
def tab (m : String) : Table := 
  let cs := m.toList.toArray
  let a := (Array.range 12).map fun i => 
    let j := (i / 2) * 7 + (i % 2) * 3
    if cs[j]! == '-' then none else some (cs[j]! == '1', if cs[j+1]! == 'R' then Dir.R else Dir.L, cs[j+2]!.toNat - 65)
  fun q b => a.getD (2 * q + (if b then 1 else 0)) none
def main (a : List String) : IO Unit := do
  let m := a[0]!
  let δ := tab m
  let mut T := a[3]!.toNat!
  let mut go := true
  while go do
    let t0 ← IO.monoMsNow
    let (r, σ) := run δ a[1]!.toNat! a[2]!.toNat! (2 ^ T) 100000000
    IO.println s!"{m} {a[1]!}.{a[2]!} 2^{r.1.log2} ops {σ.ops} nodes {σ.cnt} cut {σ.cut.log2} {(← IO.monoMsNow) - t0} ms {if r.1 < 2 ^ T then "STOP" else ""}"
    (← IO.getStdout).flush
    if r.1 < 2 ^ T || a.length < 5 then go := false
    T := T * 2
