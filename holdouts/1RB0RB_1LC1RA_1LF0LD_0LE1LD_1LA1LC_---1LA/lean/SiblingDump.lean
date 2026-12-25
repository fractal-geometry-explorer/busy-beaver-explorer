import Zone

/-!
# 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB: write a state of its zone orbit

Not part of `check.sh`.  After `check.sh` has built `out/`, run from this folder
`LEAN_PATH=$LEANLIB:../../../tools/lean/out:out lean SiblingDump.lean > state.txt`: one line `t n r Z` as from
`DumpState.lean`, for this table started in state E (which is that machine in a mirror), after 10,000 zone steps.
It is read by `c/window.c` and by `c/zone_ends.c` in the folder of `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB`.
-/

open H50378

def dump (k : Nat) : String :=
  match crun k (5, 1, [], []) with
  | none => "halt"
  | some (t, n, Z, r) => s!"{t} {n} {r.length} " ++ String.ofList (Z.map (fun b => if b then '1' else '0'))

#eval IO.println (dump 10000)
