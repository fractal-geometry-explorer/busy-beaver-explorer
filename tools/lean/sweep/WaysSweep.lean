import TM.Ways

/-!
How far the run in blocks (`TM/Ways.lean`) gets for a machine, for several block sizes.  The same functions as in the proved run, with a time limit.
Prints the logarithm (base 2) of the number of blocks on the tape, the jumps by look-up, the different ways and the moves made to find them.  STUCK: a
move could not be made (a halt, or a run of blocks that never ends); WIDE: more than 400 runs of blocks, so this block size does not fit.
-/

open TM.Ways

structure Seen where
  a : S
  y : Way

partial def loop (k : Nat) (T : Memo) (stop : Nat) (h : Std.HashMap UInt64 Seen) (s : S) (v : Array Nat) (look miss moves : Nat) : IO String := do
  if (look + miss) % 16 = 0 ∧ (← IO.monoMsNow) > stop then return s!"{(len v s.L + len v s.R).log2} look {look} miss {miss} moves {moves}"
  let key := fullKey s
  match (match h[key]? with
      | some e => if e.a = s then match e.y.app v with | some w => rename e.y.s w | none => none else none
      | none => none) with
  | some (s, v) => loop k T stop h s v (look + 1) miss moves
  | none =>
    let y := search k T v 200000 s 0 0 {}
    if y.ok k T s then match y.app v with
      | some w => match rename y.s w with
        | some (s', v') => 
          if y.n = 0 then return s!"{(len v s.L + len v s.R).log2} STUCK look {look} miss {miss} moves {moves}"
          if s'.L.length + s'.R.length > 400 then return s!"{(len v s.L + len v s.R).log2} WIDE look {look} miss {miss} moves {moves}"
          loop k T stop (h.insert key ⟨s, y⟩) s' v' look (miss + 1) (moves + y.n)
        | none => return "bad1"
      | none => return "bad2"
    else return "bad3"

def parse (m : String) : Tab :=
  let a := (m.splitOn "_").toArray.map fun r => (r.toList.toArray)
  let t : Array (Option (Bool × Bool × Nat)) := Array.ofFn (n := 12) fun i =>
    let r := a.getD (i.val / 2) #[]
    let j := 3 * (i.val % 2)
    if r.getD j '-' = '-' then none else some (r.getD j '0' = '1', r.getD (j + 1) 'R' = 'R', (r.getD (j + 2) 'A').toNat - 65)
  fun q b => t.getD (2 * q + b.toNat) none

def main (a : List String) : IO Unit := do
  let ms := (a.headD "1000").toNat!
  let ks := (a.getD 1 "1,2,3,4,5,6").splitOn "," |>.map (·.toNat!)
  for m in a.drop 2 do
    for k in ks do
      let T := memo (parse m) k
      let r ← loop k T ((← IO.monoMsNow) + ms) {} ⟨0, true, 0, [], []⟩ #[0] 0 0 0
      IO.println s!"{m} k={k} log2 {r}"
    (← IO.getStdout).flush
