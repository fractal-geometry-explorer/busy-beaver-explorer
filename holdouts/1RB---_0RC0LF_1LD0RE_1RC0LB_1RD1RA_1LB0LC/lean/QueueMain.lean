import QueueRun

/-! Runs `QueueRun.lean` from the empty tape: `lean --run QueueMain.lean A|C|D GOAL CYCLES`, where GOAL is the exact step
of a cycle start. Prints a line every tenth of the run. Not part of a proof. -/

open H29687 TM
def main (a : List String) : IO Unit := do
  let q : St := match a.head! with | "C" => .C | "D" => .D | _ => .A
  let goal := a[1]!.toNat!
  let r := a[2]!.toNat!
  match go goal goal (begin q) with
  | none => IO.println "halts"
  | some s =>
    match startQ r s with
    | none => IO.println s!"not a cycle start, step {s.n}"
    | some t =>
      let mut t := t
      for i in [0:r] do
        match stepQ (r - 1 - i) t with
        | some t' => t := t'
        | none => IO.println s!"stuck in cycle {i + 1}: counter {t.N}, blocks {t.c}, cells {t.W.length}"; return
        if (i + 1) % (max 1 (r / 10)) = 0 then
          IO.println s!"cycles {i + 1}: counter {t.N}, blocks {t.c}, cells behind them {t.W.length}, steps counted {t.n}"
