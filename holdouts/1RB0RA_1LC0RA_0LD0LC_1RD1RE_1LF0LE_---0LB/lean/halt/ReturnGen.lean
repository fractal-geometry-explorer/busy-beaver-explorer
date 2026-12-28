import TM.ReturnParts

/-! # Writes the words for `ReturnParts.lean`: `gen IN D OUT` runs from the state in IN (`start`: the seed) to `10^D` returns -/

open TM.ReturnWalk

def main (a : List String) : IO Unit := do
  let [i, d, o] := a | throw (IO.userError "usage: gen IN|start D OUT")
  let t0 ← IO.monoMsNow
  let (n, w) ← if i == "start" then pure (0, seedF) else do
    let (n, ts) ← readState i
    pure (n, wordOf ts)
  let goal := 10 ^ d.toNat!
  if goal ≤ n then throw (IO.userError "already past it")
  let t1 ← IO.monoMsNow
  match run (10 ^ 15) (goal - n) w with
  | none => throw (IO.userError "stopped: halt or out of fuel")
  | some t =>
    let t2 ← IO.monoMsNow
    writeState o goal t
    IO.println s!"to 10^{d} returns: read {t1 - t0} ms, run {t2 - t1} ms, write {(← IO.monoMsNow) - t2} ms"
