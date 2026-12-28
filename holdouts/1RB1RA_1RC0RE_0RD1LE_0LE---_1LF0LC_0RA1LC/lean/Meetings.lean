import Fronts

/-!
# Where two fronts meet, how far is the third?

A program, no proof: the run of `Fronts.lean` from blank tape to 2^K trips, which records every join of two fronts and the length of the word between them
and the next front.  A step that is tried again counts its joins again.

    ./check_long.sh meetings K
-/

open H23160

abbrev Rec := IO.Ref (Array (Nat × Nat × Nat))   -- by size of the trip number: joins, smallest distance to the third front, joins with a third front
/-- `arrive`, recording for each join of two fronts the distance to the next one -/
partial def arr (c : Rec) (g : Nat) (M : Mem false) (fs : List Fr) (N : Nat) (A : Acc) : IO (Mem false × Option (Acc × List Fr)) := do
  if N = 0 then return (M, some (A, fs))
  match fs with
  | [] => return (M, some (⟨A.n + N, max A.g (A.n - A.len), push A.e (.p 0 N), A.len + N⟩, []))
  | x :: r =>
    if x.f = 1 then arr c g M r N ⟨A.n, A.g, pushes (pushes A.e x.v.fr.reverse) x.v.bk, A.len + lenB x.v.fr + lenB x.v.bk⟩ else
    let v := x.v.flip
    let mut M := M; let mut T := N; let mut one := false
    for _ in [0:2000] do
      let N1 := if one then 1 else T
      let (M', m) := if one then stepNear M x.f v N1 else step₁ M x.f v N1
      M := M'
      match m with
      | none => if one then break else one := true; continue
      | some m =>
        let (M', m) := if one then (M, m.all) else m.all.more 100 M
        M := M'
        let (M', B) ← if m.d = 0 then pure (M, some (⟨0,0,[],0⟩, r)) else arr c g M r m.d ⟨0,0,[],0⟩
        M := M'
        match B with
        | none => if one then break
        | some (B, r) =>
          if B.g ≤ m.s then
            let (y, r) := m.after B.e r
            return ← arr c g M (y :: r) (N - m.n) ⟨A.n + m.n, max A.g (m.g + A.n - A.len), pushes A.e m.e, A.len + m.len⟩
          else if one then break
        T := m.n / 4
        if T = 0 then one := true
    match join x.f v r with
    | none => return (M, none)
    | some (y, r) =>
      let l := lenB y.v.fr + lenB y.v.bk
      c.modify fun a => a.modify g fun (k, m, t) => if r.isEmpty then (k + 1, m, t) else (k + 1, min m l, t + 1)
      arr c g M (y :: r) N A
partial def go (N : Nat) (c : Rec) (s : Sta) (lg : Nat) : IO Unit := do
  let g := s.n.log2 / 10
  if g > lg then
    let (k, m, t) := (← c.get)[lg]!
    IO.println s!"trips 2^{10*lg} to 2^{10*lg+10}: {k} joins, {t} with a third front, at least 2^{m.log2} ({if m < 1000000 then toString m else "..."}) away"; (← IO.getStdout).flush
  if N ≤ s.n then return
  let v := s.x.v.flip
  let mut T := N - s.n + 64
  let mut L := s.L; let mut M := s.M
  for _ in [0:1000] do
    let (L', o) := step₁ L s.x.f v T
    L := L'
    match o with
    | none => break
    | some m =>
      let (L', m) := m.all.more 100 L
      L := L'
      let (M', B) ← arr c g M s.fs m.d ⟨0,0,[],0⟩
      M := M'
      match B with
      | none => pure ()
      | some (B, r) => if B.g ≤ m.s then
          let (y, r) := m.after B.e r
          return ← go N c ⟨L, M, y, r, s.n + m.n⟩ g
      T := m.n / 4
      if T = 0 then break
  let s' := run (s.n + 1) 1000000 { s with L := L, M := M }
  if s'.n = s.n then IO.println "stuck" else go N c s' g
def main (a : List String) : IO Unit := do
  let c ← IO.mkRef (Array.replicate 100 (0, 10 ^ 400, 0))
  go (2 ^ a[0]!.toNat!) c sta 0
