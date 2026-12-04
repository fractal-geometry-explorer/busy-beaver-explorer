import RSimExact
/-! # Configurations of the checked accelerated simulator, for the cross-check of deep bounds

`rsim_dump MACHINE SECONDS E1,E2,...` runs `runTo` of `tools/lean/TM/RSim.lean` from blank tape (in chunks of 2,000
iterations, as `tools/lean/sweep/RSimSweep.lean` does) and, at the first chunk end past 10^E for each E, prints
`P <steps in hex> <hash>`: the step count `st.n` and the hash of the configuration `st.c` that the run state proves
(`RunSt.h : steps δ n start = some (c.den v0)`).  The hash is that of `crosscheck/deep/cfghash.py`.  At the end it
prints the last configuration the same way, as `F ...`.  This program proves nothing by itself: its configurations
are the ones `run_ok` is about, but it is the compiled sweep code, not a checked evaluation. -/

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

def HP : Nat := 2 ^ 127 - 1
def HB : Nat := 0x3C6EF372FE94F82BA54FF53A5F1D36F1 % HP

partial def powm (b e : Nat) : Nat :=
  if e == 0 then 1 % HP else
  let h := powm (b * b % HP) (e / 2)
  if e % 2 == 1 then h * b % HP else h

def geo (r n : Nat) : Nat :=
  if r == 1 then n % HP else
  (powm r (n % (HP - 1)) + HP - 1) % HP * powm ((r + HP - 1) % HP) (HP - 2) % HP

/-- (hash of w nearest first, B^|w|) -/
def wordH (w : List Bool) : Nat × Nat := Id.run do
  let mut h := 0
  let mut o := 1
  for c in w do
    if c then h := (h + o) % HP
    o := o * HB % HP
  return (h, o)

/-- hash of the runs, nearest first -/
def runsH (rs : List (List Bool × Nat)) : Nat := Id.run do
  let mut h := 0
  let mut off := 1
  for (w, n) in rs do
    if n != 0 && !w.isEmpty then
      let (hw, bl) := wordH w
      if hw != 0 then h := (h + hw * geo bl n % HP * off) % HP
      off := off * powm bl (n % (HP - 1)) % HP
  return h

def hex32 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (32 - s.length) '0') ++ s

def cfgH (c : SCfg (Fin 6)) : String :=
  let side (buf : List Bool) (s : RS.Side) : List (List Bool × Nat) :=
    (buf, 1) :: s.map (fun (w, n) => (w, n.ev v0))
  s!"{c.q.val}:{hex32 (runsH (side c.ll c.L))}:{hex32 (runsH (side c.rr c.R))}"

def hexN (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

partial def loop (δ : Fin 6 → Bool → Option (Bool × Dir × Fin 6)) (st : RunSt δ (blankCfg 0)) (t0 lim : Nat)
    (es : List Nat) : IO (RunSt δ (blankCfg 0)) := do
  let st := runTo δ (10 ^ 10000000) 2000 st
  let mut es := es
  let mut go := true
  while go do
    match es with
    | e :: rest =>
      if 10 ^ e ≤ st.n then
        IO.println s!"P {hexN st.n} {cfgH st.c}"
        es := rest
      else go := false
    | [] => go := false
  (← IO.getStdout).flush
  let t ← IO.monoMsNow
  if st.halted || st.stuck || t - t0 > lim || es.isEmpty then return st else loop δ st t0 lim es

def parseHex (s : String) : Nat :=
  (s.drop 2).foldl (fun acc ch => acc * 16 + (if ch.isDigit then ch.toNat - 48 else ch.toLower.toNat - 87)) 0

/-- Run to each target exactly, in increasing order; print `T <target> <hash>` or `T <target> FAIL ...`. -/
partial def exactLoop (δ : Fin 6 → Bool → Option (Bool × Dir × Fin 6)) (st : RunSt δ (blankCfg 0)) (t0 lim : Nat)
    (ts : List Nat) : IO (RunSt δ (blankCfg 0)) := do
  match ts with
  | [] => return st
  | t :: rest =>
    let st' := TM.RS.X.runExact δ t 20 st
    if st'.n = t then
      IO.println s!"T {hexN t} {cfgH st'.c}"
      (← IO.getStdout).flush
      exactLoop δ st' t0 lim rest
    else if st'.halted || st'.stuck || st'.n > t then
      IO.println s!"T {hexN t} FAIL n={hexN st'.n} halted={st'.halted} stuck={st'.stuck}"
      return st'
    else
      let tm ← IO.monoMsNow
      if tm - t0 > lim then return st' else exactLoop δ st' t0 lim ts

def main (args : List String) : IO Unit := do
  let m := args.getD 0 ""
  let lim := (args.getD 1 "60").toNat! * 1000
  let arg := args.getD 2 ""
  let δ := parseT m
  let t0 ← IO.monoMsNow
  let st ← if arg.startsWith "@" then do
      let lines ← IO.FS.lines (arg.drop 1).toString
      let ts := (lines.toList.filter (fun l => l.startsWith "0x")).map (fun l => parseHex ((l.splitOn " ").headD ""))
      exactLoop δ (TM.RS.init δ 0) t0 lim ts
    else loop δ (TM.RS.init δ 0) t0 lim ((arg.splitOn ",").filterMap String.toNat?)
  let t ← IO.monoMsNow
  IO.println s!"F {hexN st.n} {cfgH st.c}"
  IO.println s!"END {m} log10 {(Nat.log2 st.n) * 30103 / 100000} jumps {st.njump} halted {st.halted} stuck {st.stuck} ms {t - t0}"
