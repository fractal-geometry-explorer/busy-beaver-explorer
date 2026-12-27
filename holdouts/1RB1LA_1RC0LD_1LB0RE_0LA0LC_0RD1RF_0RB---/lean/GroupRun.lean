import ManyRules

/-! # 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---: a program for whole groups of runs

The tape at a snapshot (E on the blank cell behind the tape) is a list of cells, runs of t = 110 and stretches of
defects D whose runs are kept in groups (length, how often), as whole levels of the counter have equal runs.

* `round` runs the machine from one snapshot to the next.  The head crosses a run or a whole stretch in one move,
  everything else is done cell by cell, so births, merges and the generator need no rules of their own.
* `jump` does many rounds at once: a marker (slow or fast) eating a run, a marker crossing a group of equal runs, and the
  generator making a group of runs of 13.

`GroupSound.lean` proves that the machine makes every move of the program. -/

namespace H162730

open TM

/-- A piece of the tape: one cell, a run of n words t, or a stretch `D t^(w₁+2) D … t^(wₖ+2) D`, its runs w given in
groups (w, how often), the first list from the end nearest the right end of the tape, the second from the other end. -/
inductive It where
  | b (x : Bool)
  | t (n : Nat)
  | m (h k : List (Nat × Nat))
  deriving Repr, DecidableEq

/-- n words t in front of a tape. -/
def consT (n : Nat) (l : List It) : List It :=
  if n = 0 then l else match l with
    | .t k :: l => .t (n + k) :: l
    | l => .t n :: l

/-- One more group in front of a list of groups. -/
def addG (w m : Nat) (k : List (Nat × Nat)) : List (Nat × Nat) :=
  if m = 0 then k else match k with
    | (w', m') :: k' => if w = w' then (w, m + m') :: k' else (w, m) :: k
    | [] => [(w, m)]

/-- A stretch of defects in front of a tape; it is joined to a stretch that follows. -/
def consM (h k : List (Nat × Nat)) (l : List It) : List It :=
  match l with
  | .t (w + 2) :: .m h' k' :: l => .m h (k' ++ (h'.reverse ++ addG w 1 k)) :: l
  | l => .m h k :: l

/-- One cell in front of a tape, with t and D recognised. -/
def pushb (x : Bool) (l : List It) : List It :=
  match x, l with
  | false, .b true :: .b true :: l => consT 1 l
  | false, .b true :: .b false :: .b true :: .t 2 :: .b false :: l => consM [] [] l
  | false, [] => []
  | x, l => .b x :: l

/-- The first stretch of a list of runs, the rest of the stretch behind it. -/
def popM (h k : List (Nat × Nat)) (l : List It) : Option (List It) :=
  match h with
  | (w, m + 1) :: h => some (.t (w + 2) :: .m (if m = 0 then h else (w, m) :: h) k :: l)
  | (_, 0) :: _ => none
  | [] => match k.reverse with
    | [] => some l
    | (w, m + 1) :: h => some (.t (w + 2) :: .m (if m = 0 then h else (w, m) :: h) [] :: l)
    | (_, 0) :: _ => none

/-- The first cell on the left, and the rest. -/
def popL : List It → Option (Bool × List It)
  | [] => some (false, [])
  | .b x :: l => some (x, l)
  | .t 0 :: _ => none
  | .t (n + 1) :: l => some (false, .b true :: .b true :: consT n l)
  | .m h k :: l => (popM h k l).map fun l => (false, .b true :: .b false :: .b true :: .t 2 :: .b false :: l)

/-- The first cell on the right, and the rest. -/
def popR : List It → Option (Bool × List It)
  | [] => some (false, [])
  | .b x :: r => some (x, r)
  | .t 0 :: _ => none
  | .t (n + 1) :: r => some (false, .b true :: .b false :: if n = 0 then r else .t n :: r)
  | .m _ _ :: _ => none

def pushR (x : Bool) (r : List It) : List It :=
  match x, r with
  | false, [] => []
  | x, r => .b x :: r

/-- One step of the machine. -/
def cell (l : List It) (q : St) (r : List It) : Option (List It × St × List It) :=
  match popR r with
  | none => none
  | some (h, r) => match trans q h with
    | none => none
    | some (w, .R, q) => some (pushb w l, q, r)
    | some (w, .L, q) => match popL l with
      | none => none
      | some (x, l) => some (l, q, pushR x (pushR w r))

/-- One move: a step, or the head crosses a run or a stretch of defects. -/
def move (l : List It) (q : St) (r : List It) : Option (List It × St × List It) :=
  match q, l, r with
  | .D, .t n :: l, .b true :: r => some (l, .D, .b true :: consT n r)
  | .D, .m h k :: l, .b true :: r => some (l, .D, .b true :: .m h k :: r)
  | .D, l, .t n :: r => match popL l with
    | some (false, l) => some (.b false :: consT n l, .D, r)
    | _ => cell l .D (.t n :: r)
  | .D, l, .m h k :: .t (n + 2) :: r => match popL l with
    | some (false, l) => some (.b false :: consM h k (consT 2 l), .D, consT n r)
    | _ => none
  | q, l, r => cell l q r

/-- Moves until E stands on the blank cell behind the tape. -/
def go : Nat → List It → St → List It → Option (List It)
  | 0, _, _, _ => none
  | n + 1, l, q, r => match move l q r with
    | none => none
    | some (l, .E, []) => some l
    | some (l, q, r) => go n l q r

/-- The first defect is written out as cells when fewer than two t are to the right of it. -/
def split (l : List It) : Option (List It) :=
  match l with
  | .t 1 :: .m h k :: l => (popM h k l).map fun l =>
    .t 1 :: .b false :: .b true :: .b false :: .b true :: .t 2 :: .b false :: l
  | .m h k :: l => (popM h k l).map fun l => .b false :: .b true :: .b false :: .b true :: .t 2 :: .b false :: l
  | l => some l

def round (l : List It) : Option (List It) := (split l).bind fun l => go 100000 l .E []

/-- Many rounds at once. -/
def jump (l : List It) : Option (List It) :=
  match l with
  | .t b :: .b true :: .t a :: l => some (consT (b + 3 * a) (.b true :: l))
  | .t b :: .b false :: .b true :: .t a :: l =>
    let j := a / 2
    if j = 0 then none else some (.t (b + 3 * j) :: .b false :: .b true :: consT (a - 2 * j) l)
  | .t c :: .m h k :: .t b :: .b true :: .t a :: l =>
    let j := min ((c - 1) / 2) a
    if j = 0 then none else some (.t (c - 2 * j) :: .m h k :: .t (b + 5 * j) :: .b true :: consT (a - j) l)
  | .t c :: .m h k :: .t b :: .b false :: .b true :: .t a :: l =>
    let j := min (c - 1) (a / 2)
    if j = 0 then none else some (.t (c - j) :: .m h k :: .t (b + 4 * j) :: .b false :: .b true :: consT (a - 2 * j) l)
  | .t c :: .m h k :: .t b :: .b false :: .m ((w, n) :: h') k' :: l =>
    if 6 ≤ w ∧ 1 ≤ n ∧ 18 ≤ c ∧ 10 ≤ b then
      let j := min n ((c - 18) / (2 * w - 3))
      if b + 12 = 5 * w ∧ 1 ≤ j then
        some (.t (c - j * (2 * w - 3)) :: .m h (addG (5 * w - 6) j k) :: .t b :: .b false ::
          .m (if n - j = 0 then h' else (w, n - j) :: h') k' :: l)
      else
        some (.t (c - 9) :: .m h (addG (b + 6) 1 k) :: .t 18 :: .b false ::
          consT (w - 6) (.m (if n - 1 = 0 then h' else (w, n - 1) :: h') k' :: l))
    else none
  | [.t c, .m h k, .t 13, .b false, .b true, .b false, .b true, .t 1, .b false, .b true] =>
    let j := (c - 6) / 6
    if j = 0 then none else
      some [.t (c - 6 * j), .m h (addG 11 j k), .t 13, .b false, .b true, .b false, .b true, .t 1, .b false, .b true]
  | _ => none

end H162730
