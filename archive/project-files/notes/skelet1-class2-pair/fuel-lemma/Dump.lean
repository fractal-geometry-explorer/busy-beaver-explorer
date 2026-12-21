import ARun
import Early
namespace H83065
def toA' : It → AIt
  | .d k u v => .d k (.ex u) (.ex v)
  | .M => .M
  | .Y n => .Y n
  | .I => .I
def vis0' : List AIt := (its5000.take 36).map toA'
def avs (v : AV) : String := match v with | .ex n => toString n | .ge n => "g" ++ toString n
def its (x : AIt) : String := match x with
  | .d k u v => (if k then "1" else "0") ++ ":" ++ avs u ++ ":" ++ avs v
  | .M => "M" | .Y n => "Y" ++ toString n | .I => "I"
/-- one event with details: m, kind, lengths -/
def dstep (bound : Nat) (vis : List AIt) : Option (List AIt × String) :=
  let ds := (splDA vis.reverse).1
  let top := (splDA vis.reverse).2.reverse
  match nextKA ds with
  | none => none
  | some m =>
    match ffOKA ds m with
    | some true =>
      match step0A (top ++ segA (ffA ds m)) with
      | none => none
      | some r =>
        let va := visAfter bound r
        let kd := match r.2 with | .carry => "c" | .over t => if t.isGe then "o" else "v"
        match normA (va.length + 3) va with
        | none => none
        | some nv =>
          let cv := cutA nv
          some (cv, s!"{m} {kd} {vis.length} {ds.length} {va.length} {nv.length} {cv.length} {(va.getLast?.map its).getD "-"}")
    | _ => none
partial def loop (h : IO.FS.Handle) (n N : Nat) (vis : List AIt) : IO Unit := do
  if n ≥ N then return
  if n % 100000 == 0 then
    h.putStrLn ("S " ++ toString n ++ " " ++ String.intercalate " " (vis.map its))
  match dstep (2^28) vis with
  | none => h.putStrLn s!"FAIL {n}"
  | some (v', s) => h.putStrLn s; loop h (n+1) N v'
end H83065
open H83065 in
#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/user/w/vis.txt" .write
  loop h 0 4468400 vis0'
  h.flush
