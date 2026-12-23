import Orbit

/-!
# How far the orbit map answers

`lean --run OrbitProbe.lean N` (with `LEAN_PATH` as `tools/lean/check.sh` sets it) applies `orbitStep` from the visit
after the first reset, up to `N` times, and prints the first reset it has no answer for.  This is a run of Lean's
interpreter, not a proof; `lean/check.sh` does not build it.
-/

open H140963
partial def go (i N : Nat) (ks : List (Nat × Nat)) : IO Unit := do
  if i % 250 == 0 then IO.println s!"reset {i+1} done, runs={ks.length}"; (← IO.getStdout).flush
  if i ≥ N then IO.println s!"all {N} answered" else
  match orbitStep 1000000000000 ks with
  | some ks' => go (i+1) N ks'
  | none => IO.println s!"NO ANSWER at orbit step {i+1} (reset {i+2}); runs={ks.length}; last runs={ks.reverse.take 12 |>.reverse}"
def main (args : List String) : IO Unit := do
  match resetMap 1000000000000 [] 0 with
  | some ks => go 0 args.head!.toNat! ks
  | none => IO.println "no first"
