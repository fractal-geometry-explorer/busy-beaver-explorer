import CertIO
import Tail
open H58953

/-- certmain START|- HINTS HINT2 N EXPECT|- muT loX hiX sLo sChunk blkSteps blkSweeps mu0 D per [skip]
Runs `segRun` for `N` list steps from the packed state START (or the start of the run) and compares with EXPECT.
`skip`: hints of this many list steps to drop from both hint files. -/
def main (args : List String) : IO UInt32 := do
  let a := args.toArray
  if a[0]! == "tail" then
    -- certmain tail STATE: the last stretch (`firstRun`) from the packed state STATE
    let ps ← readPS a[1]!
    let t0 ← IO.monoMsNow
    let r := firstRun ps
    IO.println s!"firstRun: {r}"
    IO.println s!"({(← IO.monoMsNow) - t0} ms)"
    return (if r then 0 else 1)
  let ps ← if a[0]! == "-" then pure P0 else readPS a[0]!
  let N := a[3]!.toNat!
  let g := fun (i : Nat) => a[i]!.toNat!
  let P : Par := { muT := g 5, loX := g 6, hiX := g 7, sLo := g 8, sChunk := g 9, blkSteps := g 10, blkSweeps := g 11,
                   mu0 := g 12, D := g 13, per := g 14, rnd := 65536 }
  let skip := if a.size > 15 then g 15 else 0
  let H := (← readNat a[1]! 16) >>> skip
  let H2 := (← readNat a[2]! 16) >>> skip
  let t0 ← IO.monoMsNow
  IO.println s!"start: {descr ps}"
  match segRun P N H H2 ps with
  | none =>
    IO.println "segRun: none"
    return 1
  | some r =>
    let t1 ← IO.monoMsNow
    IO.println s!"after {N} list steps: {descr r}   ({t1 - t0} ms)"
    if a[4]! == "-" then return 0
    let e ← readPS a[4]!
    if r = e then
      IO.println "EQUAL to the expected packed state"
      return 0
    else
      IO.println s!"DIFFERENT: expected {descr e}; st equal {decide (r.st = e.st)} u equal {decide (r.u = e.u)} sN equal {decide (r.sN = e.sN)}"
      return 2
