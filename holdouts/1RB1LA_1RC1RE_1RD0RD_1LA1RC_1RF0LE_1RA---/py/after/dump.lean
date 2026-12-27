/- Writes the tape of the simulator of lean/Chain.lean every 10,000 moves and near the end (argument: an output folder ending in /, then optionally a file to go on from).
   Run it with the compiled library of check_long.sh loaded: lean --load-dynlib=lib.so --run dump.lean out/ -/
import FromBlank
open H60438 TM
def show1 : Sg → String | .u n => s!"u^{n}" | .w n => s!"w^{n}" | .lit l => s!"[{l.length}]"++ (String.ofList ((l.take 60).map fun b => if b then '1' else '0'))
def ser (x : Run) (i z : Nat) : String := s!"{i} {z} {x.v} {x.g}\n" ++ "\n".intercalate (x.T.map fun | .u n => s!"u {n}" | .w n => s!"w {n}" | .lit l => "l " ++ String.ofList (l.map fun b => if b then '1' else '0'))
def des (s : String) : Nat × Nat × Run :=
  match s.splitOn "\n" with
  | h :: t => match (h.splitOn " ").map String.toNat! with
    | [i, z, v, g] => (i, z, ⟨v, g, t.map fun l => match l.splitOn " " with
        | ["u", n] => .u n.toNat! | ["w", n] => .w n.toNat! | [_, c] => .lit (c.toList.map (· == '1')) | _ => .lit [], []⟩)
    | _ => (0, 0, ⟨0,0,[],[]⟩)
  | _ => (0, 0, ⟨0,0,[],[]⟩)
partial def loop (dir : String) (i z : Nat) (x : Run) (last : Nat) (t0 : Nat) : IO Unit := do
  if x.log.length != last then
    let t ← IO.monoMsNow
    IO.println s!"{t-t0}ms i={i} {x.log.head!} v={x.v} segs={x.T.length} edge={z}"; (← IO.getStdout).flush
  if i % 10000 = 0 || i ≥ 453137 then
    IO.println s!"   at {(← IO.monoMsNow)-t0}ms i={i} v={x.v} T={(x.T.take 8).map show1}"; (← IO.getStdout).flush
    IO.FS.writeFile s!"{dir}{i}.txt" (ser x i z)
  match next 100000000 x with
  | some y => loop dir (i+1) z y x.log.length t0
  | none => match next 100000000 {x with T := padZ x.T} with
    | some y => IO.println s!"EDGE i={i} v={x.v} g={x.g} T={(x.T.take 30).map show1}"; (← IO.getStdout).flush; loop dir (i+1) (z+1) y x.log.length t0
    | none => IO.println s!"stop i={i} v={x.v} g={x.g} log={x.log.length} T={(x.T.take 40).map show1} n={x.T.length}"
def main (a : List String) : IO Unit := do
  let dir := a.head!
  if let [_, p] := a then
    let (i, z, x) := des (← IO.FS.readFile p)
    loop dir i z x 0 (← IO.monoMsNow)
    return
  let t0 ← IO.monoMsNow
  match frun 699995313 Memo.empty .A true [] [] with
  | some (.D, true, L, []) =>
    let F := ofF L
    IO.println s!"{(← IO.monoMsNow) - t0}ms fast run done, runs={L.length} segs={F.length} last={(F.reverse.take 3).map show1}"; (← IO.getStdout).flush
    match cutS tailD F with
    | some T => loop dir 0 0 ⟨0,0,T,[]⟩ 0 t0
    | none => IO.println "tail"
  | _ => IO.println "bad"
