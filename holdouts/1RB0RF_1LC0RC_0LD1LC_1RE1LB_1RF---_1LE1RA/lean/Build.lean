import Cert

/-! Search for the relations of `Cert.lean` (nothing here needs a proof: `closed` checks the result). -/

set_option autoImplicit false
namespace H49956.Dfa
open Std

partial def bfs {α : Type} [BEq α] [Hashable α] [Inhabited α] (next : α → Array α) (todo : Array α) (seen : HashSet α) : HashSet α := Id.run do
  let mut seen := seen
  let mut stack := #[]
  for x in todo do
    if !seen.contains x then
      seen := seen.insert x; stack := stack.push x
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    for y in next x do
      if !seen.contains y then
        seen := seen.insert y; stack := stack.push y
  return seen

def build (D : Dfa) : Rel := Id.run do
  let l3 (a : Array T3) := a.filter (fun x => x.1 < D.n)
  let l2 (a : Array (Nat × Nat)) := a.filter (fun x => x.1 < D.n)
  let C := bfs (fun x => l3 #[D.st x true, D.st x false]) (l3 #[(0, true, D.run 0 [true, true])]) {}
  let ps := Array.range D.n
  let H := bfs (fun x => l2 #[(D.ss x.1, D.ss x.2)])
    (l2 (ps.map fun p => (D.δ (D.δ p true) false, D.δ (D.ss p) false))) {}
  let mut n0 : Array T3 := #[]
  for x in H do
    let a : T3 := (D.δ x.1 true, false, x.2)
    let b := D.st a true
    n0 := n0 ++ l3 #[D.st (D.st a false) false, D.st b true, D.st (D.st b false) false]
  let N := bfs (fun x => l3 #[D.st x true, D.st (D.st x false) false]) n0 {}
  let us := (ps.map fun p => D.δ p false).push 0
  let J := bfs (fun x => l2 #[(D.δ x.1 true, D.ss x.2)]) (l2 (us.map fun p => (D.δ p true, D.ss p))) {}
  let mut z0 : Array (Nat × Nat) := #[]
  for x in J do z0 := z0 ++ l2 #[(D.δ x.1 false, D.δ x.2 false)]
  let Z := bfs (fun x => l2 #[(D.ss x.1, D.ss x.2)]) z0 {}
  return ⟨C, N, H, J, Z⟩

end H49956.Dfa
