/- Lists the old row from its right end, item by item, as the simulator of lean/Chain.lean settles it: `lev n` a digit with a block of n words, `ink n` an inert string, `stockA m` and `stockB m` a stock
   of m words from which many rounds follow at once.  A round A takes 11 words and gives 2 digits, a round B 27 words and 4 digits, as long as 20 or 40 words are left.
   About 25 minutes with the compiled library of check_long.sh: lean --load-dynlib=lib.so --run items.lean > items.txt; python3 count_items.py items.txt -/
import FromBlank
open H60438 TM TM.MR
def str (l : List Bool) : String := String.ofList (l.map fun b => if b then '1' else '0')
partial def loop (i z : Nat) (x : Run) : IO Unit := do
  if i % 1000 = 0 then (← IO.getStdout).flush
  match next 100000000 x with
  | some y => do
    match stock (BL 0) x.T, stock botB x.T with
    | some (m,_), _ => IO.println s!"i={i} v={x.v} stockA {m}"
    | _, some (m,_) => IO.println s!"i={i} v={x.v} stockB {m}"
    | _, _ => match bulk x.T with
      | .lev n M _ => IO.println s!"i={i} v={x.v} lev n={n+1} m3={str M.m3} m0={str M.m0}"
      | .ink n I _ => IO.println s!"i={i} v={x.v} ink n={n+1} I={str I}"
      | .no => match inner x.T with
        | some (n,m,X0,_) => IO.println s!"i={i} v={x.v} inn n={n+1} m={m+1} X0={str X0}"
        | none => pure ()
    loop (i+1) z y
  | none => match next 100000000 {x with T := padZ x.T} with
    | some y => loop (i+1) (z+1) y
    | none => IO.println s!"stop i={i} v={x.v}"
def main (_ : List String) : IO Unit := do
  match frun 699995313 Memo.empty .A true [] [] with
  | some (.D, true, L, []) =>
    let F := ofF L
    match cutS tailD F with
    | some T => loop 0 0 ⟨0,0,T,[]⟩
    | none => IO.println "tail"
  | _ => IO.println "bad"
