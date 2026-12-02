import TM.RSim
/-! # The checked accelerated simulator `TM/RSim.lean` as a compiled program, for sweeps

`rsim_sweep.sh` builds it.  `rsim_sweep MACHINE SECONDS` runs `runTo` from blank tape (in chunks of 20,000
iterations) until the time is up, a halt, or a stuck move, and prints the number of digits of the steps reached.
The run is the one `run_ok` is about, but this program proves nothing: a bound is a theorem only in a file that
evaluates it with `native_decide` (`holdouts/rsim_deep.py` writes those). -/

open TM TM.RS

def parseT (m : String) : Fin 6 → Bool → Option (Bool × Dir × Fin 6) := fun q b =>
  let rows := (m.splitOn "_").toArray
  let row := (rows.getD q.val "------").toList
  let t := if b then row.drop 3 else row.take 3
  match t with
  | [w, d, s] =>
    if w = '-' then none else
    some (w = '1', if d = 'R' then .R else .L, ⟨(s.toNat - 65) % 6, Nat.mod_lt _ (by decide)⟩)
  | _ => none

def digits (n : Nat) : Nat := (toString n).length

partial def loop (δ : Fin 6 → Bool → Option (Bool × Dir × Fin 6)) (st : RunSt δ (blankCfg 0)) (t0 lim : Nat) : IO (RunSt δ (blankCfg 0)) := do
  let st := runTo δ (10 ^ 100000) 20000 st
  let t ← IO.monoMsNow
  if st.halted || st.stuck || t - t0 > lim then return st else loop δ st t0 lim

def main (args : List String) : IO Unit := do
  let m := args.getD 0 ""
  let lim := (args.getD 1 "60").toNat! * 1000
  let δ := parseT m
  let t0 ← IO.monoMsNow
  let st ← loop δ (TM.RS.init δ 0) t0 lim
  let t ← IO.monoMsNow
  IO.println s!"{m} digits {digits st.n} jumps {st.njump} halted {st.halted} stuck {st.stuck} ms {t - t0}"
