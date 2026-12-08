import Abs

/-!
# The visible step on abstract items

The visible part of the tape is a list of abstract items (`AIt`); below it lies the hidden part, which this file
does not represent.  One visible event (`avstep`):

1. `m` arrivals come up from the hidden part: the bottom run of visible digits takes `m` plain carries
   (`ffA`, checked by `ffOKA`).
2. The next sweep passes the whole hidden part and the passable visible digits, and stops at a visible blocker (or
   the top of the tape).  The rule is that of `stepR` with the passed digits `os = osH ++ osV`; here only `osV`
   is known.  For carry-type rules the hidden part is not seen again.  For overflow-type rules (`bsh`) the open
   value `t` goes down into the hidden part.  The new item at the hidden part's top is `d0 t U`, with `U` the hidden
   top's first block, at least `bound`; it is visible when `t` is exact.
3. `normalize`, on the visible items; a last item `d1 u 0` merges into the hidden part.
4. The cut: the first item with both values abstract, and everything after it, belong to the hidden part.
-/

namespace H83065

inductive AIt where
  | d (k : Bool) (u v : AV)
  | M
  | Y (n : Nat)
  | I
  deriving DecidableEq, Repr

def AV.eqC (c : Nat) : AV → Option Bool
  | .ex n => some (n == c)
  | .ge n => if c < n then some false else none

def AV.isGe : AV → Bool
  | .ge _ => true
  | _ => false

/-- A passed digit `d1 (x + 2) (y + 1)` as `(x, y)`; `some none` if the item is not passed. -/
def passA : AIt → Option (Option (AV × AV))
  | .d true u v =>
    match u.leC 2, v.leC 1 with
    | some true, some true => some (some (u.subc 2, v.subc 1))
    | some false, _ => some none
    | _, some false => some none
    | _, _ => none
  | _ => some none

/-- `spl`: the passed digits (least significant first) and the rest, blocker first. -/
def splA : List AIt → Option (List (AV × AV) × List AIt)
  | [] => some ([], [])
  | x :: xs =>
    match passA x with
    | none => none
    | some none => some ([], x :: xs)
    | some (some o) => (splA xs).map fun r => (o :: r.1, r.2)

def cdA (o : AV × AV) : AIt := .d false (o.1.addc 2) o.2

def bshA (y0 : AV) : List (AV × AV) → List AIt × AV
  | [] => ([], y0)
  | o :: os => ((bshA y0 os).1 ++ [.d false (bshA y0 os).2 (o.1.addc 2)], o.2)

def insLastA : AIt → Option (List AIt)
  | .M => some [.d false (.ex 0) (.ex 1)]
  | .Y n => some [.d true (.ex n) (.ex 1)]
  | .d k u v =>
    match v.leC 1 with
    | some true => some [.d k u (v.subc 1), .M]
    | _ => none
  | _ => none

def insA (P : List AIt) : Option (List AIt) :=
  match P.getLast? with
  | none => some [.d true (.ex 1) (.ex 1)]
  | some x => (insLastA x).map (P.dropLast ++ ·)

/-- How the special sweep ends: `carry` (the hidden part maps by `cd`) or `over t` (rebuilt below the open value `t`). -/
inductive Kind where
  | carry
  | over (t : AV)
  deriving Repr

abbrev ARes := List AIt × Kind

def stepWalkA (os : List (AV × AV)) (u v : AV) (W : List (AV × AV)) (rest2 : List AIt) : Option ARes :=
  match rest2 with
  | .d false x y :: prevR3 =>
    match y.leC 2 with
    | some true =>
      some (prevR3.reverse ++ [.d true (x.addc 1) (y.subc 1)] ++ (((u, v.addc 1) :: W).map cdA).reverse ++ (bshA (.ex 0) os).1,
        .over (bshA (.ex 0) os).2)
    | _ => none
  | .d true u1 V :: prevR3 =>
    match u1.eqC 1, V.leC 1 with
    | some true, some true =>
      match insA prevR3.reverse with
      | none => none
      | some P' => some (P' ++ (bshA (V.subc 1) ((u, v.addc 1) :: W)).1 ++ [.d false (v.addc 1) (.ex 0)] ++ (os.map cdA).reverse, .carry)
    | _, _ => none
  | _ => none

def stepMA (os : List (AV × AV)) (prevR : List AIt) : Option ARes :=
  match prevR with
  | .d k u v :: prevR2 =>
    match k, u.eqC 1, u.leC 2, v.leC 1 with
    | true, some true, _, some true =>
      if prevR2 = [] then some ([.d true (.ex 1) (.ex 1), .d false v (.ex 0)] ++ (os.map cdA).reverse, .carry) else
      match insA prevR2.reverse with
      | none => none
      | some P' => some (P' ++ [.d false v (.ex 0)] ++ (os.map cdA).reverse, .carry)
    | false, _, _, some true =>
      some (prevR2.reverse ++ [.d true (u.addc 1) v] ++ (bshA (.ex 0) os).1, .over (bshA (.ex 0) os).2)
    | true, some false, some true, some true =>
      match splA prevR2 with
      | none => none
      | some (W, rest2) => stepWalkA os (u.subc 2) (v.subc 1) W rest2
    | _, _, _, _ => none
  | _ => none

def stepBA (os : List (AV × AV)) (blk : AIt) (prevR : List AIt) : Option ARes :=
  match blk with
  | .d false u v =>
    match v.leC 1, v.eqC 0, u.leC 1 with
    | some true, _, _ => some (prevR.reverse ++ [.d true (u.addc 1) (v.subc 1)] ++ (os.map cdA).reverse, .carry)
    | some false, some true, some true =>
      match os.getLast?, u with
      | some top, .ex (n + 1) =>
        some (prevR.reverse ++ [.Y n, .d true (.ex 1) (top.1.addc 2)] ++ (bshA top.2 os.dropLast).1,
          .over (bshA top.2 os.dropLast).2)
      | _, _ => none
    | _, _, _ => none
  | .d true u V =>
    match u.eqC 1, V.leC 1 with
    | some true, some true =>
      match insA prevR.reverse with
      | none => none
      | some P' => some (P' ++ (bshA (V.subc 1) os).1, .over (bshA (V.subc 1) os).2)
    | _, _ => none
  | .M => stepMA os prevR
  | _ => none

def stepTopA (os : List (AV × AV)) : Option ARes :=
  match os.getLast? with
  | none => none
  | some top => some ([.d true (.ex 1) (top.1.addc 2)] ++ (bshA top.2 os.dropLast).1, .over (bshA top.2 os.dropLast).2)

/-- The special sweep on the visible items (most significant first), with the hidden part passed below them. -/
def step0A (its : List AIt) : Option ARes :=
  match splA its.reverse with
  | none => none
  | some (os, []) => stepTopA os
  | some (os, blk :: prevR) => stepBA os blk prevR

/-! ## `normalize` -/

/-- What `scan` does at the head of a list: merge (giving the new list), go on to the tail, or undecided. -/
inductive Hd where
  | merge (l : List AIt)
  | next
  | undecided

/-- Patterns 2 to 6 of `scan` at the head `x :: r` (the hidden part lies below the last item). -/
def scanHd (x : AIt) (r : List AIt) : Hd :=
  match x with
  | .d true u v =>
    match v.eqC 0 with
    | none => .undecided
    | some true =>
      match r with
      | [] => .merge []
      | .d k u' v' :: r' => .merge (.d k (u'.add u) v' :: r')
      | _ => scanHd2 x r
    | some false => scanHd2 x r
  | _ => scanHd2 x r
where
  scanHd2 (x : AIt) (r : List AIt) : Hd :=
    match x, r with
    | .d k u' v', .d true u0 v :: r2 =>
      match u0.eqC 0 with
      | some true => .merge (.d k u' (v'.add v) :: r2)
      | some false => .next
      | none => .undecided
    | _, _ => .next

/-- `scan` on visible items (`some none`: no merge). -/
def scanA : List AIt → Option (Option (List AIt))
  | [] => some none
  | x :: r =>
    match scanHd x r with
    | .merge l => some (some l)
    | .undecided => none
    | .next => (scanA r).map fun o => o.map (x :: ·)

def norm1A (its : List AIt) : Option (Option (List AIt)) :=
  match its with
  | .I :: r => some (some (.d false (.ex 0) (.ex 1) :: r))
  | .d true (.ex 1) (.ex 0) :: .M :: r => some (some (.d false (.ex 0) (.ex 1) :: .d false (.ex 0) (.ex 1) :: r))
  | _ => scanA its

/-- `normalize` to a fixed point within `n` changes (`none` if not reached or undecided). -/
def normA : Nat → List AIt → Option (List AIt)
  | 0, _ => none
  | n + 1, its =>
    match norm1A its with
    | none => none
    | some none => some its
    | some (some its') => normA n its'

/-! ## One visible event -/

def adigOf : AIt → Option ADig
  | .d k u v => some (k, u, v)
  | _ => none

def splDA : List AIt → List ADig × List AIt
  | [] => ([], [])
  | x :: xs =>
    match adigOf x with
    | some d => (d :: (splDA xs).1, (splDA xs).2)
    | none => ([], x :: xs)

def segA (ds : List ADig) : List AIt := (ds.map fun d => AIt.d d.1 d.2.1 d.2.2).reverse

/-- The cut: items before the first one with both values abstract. -/
def cutA : List AIt → List AIt
  | [] => []
  | .d k u v :: r => if u.isGe && v.isGe then [] else .d k u v :: cutA r
  | x :: r => x :: cutA r

/-- The visible items after the special sweep: if the overflow leaves an exact value `t`, the hidden digit that
takes it (with a hidden token, at least `bound`) becomes visible. -/
def visAfter (bound : Nat) (r : ARes) : List AIt :=
  match r.2 with
  | .carry => r.1
  | .over t => if t.isGe then r.1 else r.1 ++ [.d false t (.ge bound)]

/-- One visible event; `bound` is the least value of a hidden token. -/
def avstep (bound : Nat) (vis : List AIt) : Option (List AIt) :=
  let ds := (splDA vis.reverse).1
  let top := (splDA vis.reverse).2.reverse
  match nextKA ds with
  | none => none
  | some m =>
    match ffOKA ds m with
    | some true =>
      match step0A (top ++ segA (ffA ds m)) with
      | none => none
      | some r => (normA ((visAfter bound r).length + 3) (visAfter bound r)).map cutA
    | _ => none

def avrun (bound : Nat) : Nat → List AIt → Option (List AIt)
  | 0, vis => some vis
  | n + 1, vis => (avstep bound vis).bind (avrun bound n)

end H83065
