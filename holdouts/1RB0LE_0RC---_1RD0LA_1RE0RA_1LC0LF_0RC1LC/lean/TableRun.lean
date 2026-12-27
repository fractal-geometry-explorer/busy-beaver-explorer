import RunQueue

/-! # The rule table as a program

The wall of `Table.lean` is kept as its block lengths, nearest first, with the words `1 5 1 5 ..` stored as one item.  `ret` is the
calculus `Ret` of `Table.lean` read as a function, `bounces` makes one bounce after another.  The wall is held open at the place where
the last bounce turned round, so a bounce costs only the way to the next break.  Between the marker and the right end the wall is, for most
of its length, runs of the value 1 with single values 2 and 3 between them, by turns; there a whole pass of the head is one move (`pass`),
with the runs in the queue of `RunQueue.lean`.  Everything here is ordinary code; `TableRunProof.lean`,
`Pass.lean` and `MovesProof.lean` prove that what it says is what the machine does. -/

namespace H36703

/-- A stretch of values is kept as two lists, one for each end.  If the list `A` for the end where a value is wanted is empty, it gets half
of the other one. -/
@[inline] def balance (A B : List (Nat × Nat)) : List (Nat × Nat) × List (Nat × Nat) :=
  if A.isEmpty then let m := B.length / 2; ((B.drop m).reverse, B.take m) else (A, B)

/-- `one n` is a block of n ones; `alt b k` is k+1 blocks, by turns of five ones (`true`) and a single 1, the nearest one being `b`;
`vals D N` is a stretch of values, each with a separator on its near side: the values N, nearest first, then the values D, farthest first
(a pair (v, k) stands for k times the value v+1); `clean q` is what a flip has made of the regular stretch q. -/
inductive Item
  | one (n : Nat)
  | alt (b : Bool) (k : Nat)
  | vals (D N : List (Nat × Nat))
  | clean (q : Queue)
  deriving Repr, Inhabited

abbrev Wall := List Item

@[inline] def pushVal (v k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | (v', k') :: R => if v = v' then (v, k + k') :: R else (v, k) :: (v', k') :: R
  | [] => [(v, k)]

@[inline] def putVal (v k : Nat) (R : List (Nat × Nat)) : List (Nat × Nat) :=
  if k = 0 then R else pushVal v k R

/-- The first value of a list and the rest. -/
def firstVal : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (_, 0) :: R => firstVal R
  | (v, 1) :: R => some (v, R)
  | (v, k + 2) :: R => some (v, (v, k + 1) :: R)

/-- k+1 blocks of five and one, by turns, the nearest being `b`, are put on the wall. -/
@[inline] def pushAlt (b : Bool) (k : Nat) : Wall → Wall
  | .alt b' k' :: r => if (b' == b) = (k % 2 == 1) then .alt b (k + 1 + k') :: r else .alt b k :: .alt b' k' :: r
  | r => .alt b k :: r

@[inline] def push (n : Nat) (r : Wall) : Wall :=
  if n = 1 then pushAlt false 0 r else if n = 5 then pushAlt true 0 r else .one n :: r

/-- k single 1s. -/
def zeros : Nat → Wall → Wall
  | 0, r => r
  | k + 1, r => pushAlt false 0 (zeros k r)

/-- What a flip makes of k values 1. -/
@[inline] def flipOnes (k : Nat) (r : Wall) : Wall :=
  match k with
  | 0 => r
  | k + 1 => pushAlt false (2 * k + 1) r

/-- What a flip makes of the value c+1. -/
@[inline] def flipOne (c : Nat) (r : Wall) : Wall := zeros (2 * c + 1) (push 5 r)

/-- The flip of the runs `ks`, each with its value 2 or 3 behind it (`e` more runs follow on the right; the last value of all is a 3). -/
def flipRuns (e : Nat) : List Nat → Wall → Wall
  | [], r => r
  | k :: ks, r => flipRuns e ks (flipOne (if (ks.length + e) % 2 = 0 then 2 else 1) (flipOnes k r))

/-- The nearest block and the rest; `(0, [])` for the empty wall. -/
def pop : Wall → Nat × Wall
  | [] => (0, [])
  | .one n :: r => (n, r)
  | .alt b 0 :: r => (if b then 5 else 1, r)
  | .alt b (k + 1) :: r => (if b then 5 else 1, .alt (!b) k :: r)
  | .vals D N :: r =>
    let (N, D) := balance N D
    match firstVal N with
    | some (v, N) => (1, .one (4 * v + 5) :: if N.isEmpty && D.isEmpty then r else .vals D N :: r)
    | none => (match firstVal D.reverse with
      | some (v, N) => (1, .one (4 * v + 5) :: if N.isEmpty then r else .vals [] N :: r)
      | none => pop r)
  | .clean q :: r =>
    -- does not happen in the long run
    match q.runs.reverse with
    | [] => pop r
    | k :: ks => (1, zeros 4 (push 5 (flipOnes k (flipRuns 1 ks.reverse r))))

/-- m more ones on the nearest block. -/
@[inline] def grow (m : Nat) (r : Wall) : Wall := let (n, s) := pop r; push (m + n) s

/-- The nearest block has at least one 1. -/
def solid : Wall → Bool
  | .clean q :: r => !q.isEmpty || solid r
  | .vals ((_, _ + 1) :: _) _ :: _ => true
  | r => (pop r).1 != 0

/-- The flip of the values R. -/
def flipVals : List (Nat × Nat) → Wall → Wall
  | [], Y => Y
  | (v, k) :: R, Y => flipVals R (if v = 0 then flipOnes k Y else k.repeat (flipOne v) Y)

/-- How the head comes back: after an ordinary bounce, after a flip, or just behind a marker. -/
inductive Out
  | D (Y : Wall)
  | B (Y : Wall)
  | M (Y : Wall)

/-- The way back across a marker `<s>` with a separator before it and the value c+1 behind it. -/
def mark (s c : Nat) : Out → Option Out
  | .D Y => match s with
    | 0 => match c with
      | 0 => some (.M (zeros 3 (grow 4 Y)))
      | c + 1 => some (.D (push (4 * c + 1) (push 2 (zeros 2 (grow 4 Y)))))
    | 1 => some (.B (zeros (2 * c + 1) (push 6 (zeros 3 (grow 4 Y)))))
    | s + 2 => some (.B (flipOne c (zeros (2 * s + 1) (push 2 (zeros 3 (grow 4 Y))))))
  | .B Y => match s with
    | 0 => some (.B (zeros (2 * c + 1) (push 6 Y)))
    | s + 1 => some (.B (flipOne c (zeros (2 * s + 1) (push 2 Y))))
  | .M _ => none

/-- A is not longer than B. -/
def shorter {α : Type} : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | _ :: A, _ :: B => shorter A B

/-- A stretch of values right of the wall r; two stretches side by side become one. -/
@[inline] def putVals (D N : List (Nat × Nat)) : Wall → Wall
  | .vals D' N' :: r =>
    if shorter D N' && shorter N N' || shorter D D' && shorter N D' then .vals D' (N ++ (D.reverse ++ N')) :: r
    else .vals (D' ++ (N'.reverse ++ D)) N :: r
  | r => if D.isEmpty && N.isEmpty then r else .vals D N :: r

@[inline] def consVal (v k : Nat) : Wall → Wall
  | .vals D N :: r => .vals D (pushVal v k N) :: r
  | r => .vals [(v, k)] [] :: r

/-- A single 1 is put on the wall.  Left of a marker (`l`) the values are gathered in stretches. -/
@[inline] def sep (l : Bool) (Y : Wall) : Wall :=
  if l then
    match Y with
    | .one n :: r => if n % 4 = 1 && n != 1 then consVal (n / 4 - 1) 1 r else pushAlt false 0 Y
    | .alt true k :: r => if k % 2 = 1 then consVal 0 ((k + 1) / 2) (.alt false 0 :: r) else consVal 0 (k / 2 + 1) r
    | _ => pushAlt false 0 Y
  else pushAlt false 0 Y

/-- The way back across the value c+1 and its separator. -/
@[inline] def back (l : Bool) (c : Nat) : Out → Out
  | .D Y => .D (push (4 * c + 5) (sep l Y))
  | .B Y => .B (flipOne c Y)
  | .M Y => .D (push (4 * c + 6) Y)

/-- The way back across a marker `<s>`, s at least 1, with a value right before it, when the wall left of it has been flipped twice. -/
def markAgain (l : Bool) (s c : Nat) (Z : Wall) : Option Out :=
  match s with
  | 0 => none
  | 1 => some (back l c (.M Z))
  | s + 2 => let (z, Z') := pop Z; if z = 1 then some (back l c (.D (push (4 * s + 1) (push 2 Z')))) else none

/-- The way back across k values 1. -/
@[inline] def backOnes : Nat → Out → Out
  | 0, o => o
  | k + 1, .D Y => .D (pushAlt true (2 * k + 1) Y)
  | k + 1, .B Y => .B (pushAlt false (2 * k + 1) Y)
  | 1, .M Y => .D (push 6 Y)
  | k + 2, .M Y => .D (pushAlt true (2 * k + 1) (push 6 Y))

/-- The value c+1 right of the wall T has been read: how the head comes back. -/
def ret : Bool → Nat → Wall → Nat → Option Out
  | _, 0, _, _ => none
  | l, f + 1, T, c =>
    match T with
    | .vals D N :: r =>
      if !solid r then none else
      let (D, N) := balance D N
      match firstVal D with
      | none => if (firstVal N).isNone then ret l f r c else none
      | some (v, D) =>
        match ret l f r v with
        | some (.D Y) => some (.D (push (4 * c + 5) (putVals D N (sep l Y))))
        | some (.B Y) => some (.B (flipOne c (flipVals (D ++ N.reverse) Y)))
        | some (.M Y) =>
          match firstVal (D ++ N.reverse) with
          | none => some (.D (push (4 * c + 6) Y))
          | some (v, D) => some (.D (push (4 * c + 5) (putVals D [] (pushAlt false 0 (push (4 * v + 6) Y)))))
        | none => none
    | .alt false (k + 2) :: r =>
      -- at least one pair 1 5 in front
      let j := (k + 1) / 2
      let r' := if k % 2 = 1 then r else .alt false 0 :: r
      if solid r' then (ret l f r' 0).map fun o => back l c (backOnes j o) else none
    | _ =>
    let (t, T₁) := pop T
    if t = 1 then
      if T₁.isEmpty then some (.B (flipOne c [.alt false 0]))
      else
        let (u, T₂) := pop T₁
        if u = 1 then
          if T₂.isEmpty then some (.D [.one (4 * (c + 1))])
          else if solid T₂ then some (.D (grow (4 * (c + 1)) T₂)) else none
        else if u % 4 = 1 then
          if solid T₂ then (ret l f T₂ (u / 4 - 1)).map (back l c) else none
        else if u % 4 = 2 then
          let (v, T₃) := pop T₂
          if v = 1 then
            let (x, T₄) := pop T₃
            if x % 4 = 1 && solid T₄ then (ret true f T₄ (x / 4)).bind (mark (u / 4) c) else none
          else if v % 4 = 1 && solid T₃ then
            match ret true f T₃ (v / 4 - 1) with
            | some (.D Y) => if solid Y then (ret true f (pushAlt false 0 Y) 0).bind (mark (u / 4) c) else none
            | some (.B Y) =>
              if u = 2 then some (.D (push (4 * (c + 1)) Y))
              else
                -- the flipped wall is read a second time
                let (y, Y₁) := pop Y
                let (y', X) := pop Y₁
                if y = 1 && y' = 5 && solid X then
                  match ret true f X 1 with
                  | some (.B Z) => markAgain l (u / 4) c Z
                  | _ => none
                else none
            | _ => none
          else none
        else if u % 4 = 0 && u != 0 then
          if T₂.isEmpty then some (.B (flipOne c (zeros (2 * (u / 4 - 1) + 3) [])))
          else
            let (v, T₃) := pop T₂
            if v = 1 && solid T₃ then some (.B (flipOne c (zeros (2 * (u / 4 - 1) + 2) (push 2 T₃)))) else none
        else none
    else if t % 4 = 1 then
      let b := t / 4 - 1
      let (u, T₂) := pop T₁
      if u = 1 then
        if T₂.isEmpty then some (.D (push (4 * c + 1) (zeros (2 * b + 1) [.one 4])))
        else if solid T₂ then some (.D (push (4 * c + 1) (zeros (2 * b + 1) (grow 4 T₂)))) else none
      else if u % 4 = 1 && solid T₂ then
        match ret l f T₂ (u / 4 - 1) with
        | some (.D Y) => some (.D (push (4 * c + 1) (zeros (2 * b + 1) (push 5 (pushAlt false 0 Y)))))
        | _ => none
      else none
    else if t % 4 = 2 then
      if solid T₁ then some (.D (push (4 * c + 1) (zeros (2 * (t / 4)) (grow 1 T₁)))) else none
    else if t = 4 && T₁.isEmpty then some (.B (zeros (2 * c + 1) (push 6 (zeros 3 []))))
    else none

/-! ## Bounce after bounce

Right of the place where the wall is open stands the value c+1, then values v+1 with a separator before each: the list R of pairs
(v, k), k times the value v+1, and p times the value 1.  `w` is at most the number of steps the head needs to pass them all once in
each direction, 42v+46 for the value v+1.  If `far` is (q, R₂), the regular stretch q and the values R₂ stand between R and the last p. -/

structure State where
  T : Wall
  c : Nat
  R : List (Nat × Nat)
  p : Nat
  w : Nat
  far : Option (Queue × List (Nat × Nat))
  deriving Repr, Inhabited

/-- After a flip: the turn at the right end and the end step. -/
def turn (f : Nat) (Z : Wall) : Option State :=
  let (t, Z₁) := pop Z
  let (u, X) := pop Z₁
  if t = 1 && u % 4 = 1 && u != 1 && solid X then
    match ret false f X (u / 4) with
    | some (.D Y) => some ⟨push 5 (pushAlt false 0 Y), 0, [], 0, 0, none⟩
    | _ => none
  else none

/-- One run of the regular stretch, or what stands right of it, is moved to R. -/
def nearer (c : Nat) (T : Wall) (R : List (Nat × Nat)) (p w : Nat) (far : Option (Queue × List (Nat × Nat))) : State :=
  match far with
  | none => ⟨T, c, R, p, w, none⟩
  | some (q, R₂) =>
    match q.popL with
    | none => ⟨T, c, R ++ R₂, p, w, none⟩
    | some (k, q') =>
      let R' := putVal 0 k [(if q'.size % 2 = 0 then 2 else 1, 1)]
      ⟨T, c, (match R with | [(v, 1)] => pushVal v 1 R' | R => R ++ R'), p, w, some (q', R₂)⟩

/-- Runs of 40 and more at the end of R (given backwards) are put into the regular stretch. -/
def gather : List (Nat × Nat) → Queue → List (Nat × Nat) × Queue
  | (v, 1) :: (0, k) :: R, q => if 40 ≤ k ∧ v = (if q.size % 2 = 0 then 2 else 1) then gather R (q.pushL k) else ((v, 1) :: (0, k) :: R, q)
  | R, q => (R, q)

/-- The place of the last 3 in the list R (given backwards): what is right of it, and the rest. -/
def cut : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) × List (Nat × Nat)
  | R₂, [] => (R₂, [])
  | R₂, (2, 1) :: R => (R₂, (2, 1) :: R)
  | R₂, x :: R => cut (x :: R₂) R

/-- The flip of everything right of the wall Y. -/
def flipRight (R : List (Nat × Nat)) (p : Nat) (far : Option (Queue × List (Nat × Nat))) (Y : Wall) : Wall :=
  let (q, R₂, R') := match far with
    | some (q, R₂) => (q, R₂, R.reverse)
    | none => let (R₂, R') := cut [] R.reverse; (Queue.empty, R₂, R')
  let (R₁, q) := gather R' q
  let Z := flipVals R₁.reverse Y
  flipVals [(0, p)] (flipVals R₂ (if q.isEmpty then Z else .clean q :: Z))

/-- The bounces: `n` moves (a bounce or a stretch of the way to the next break), with the steps counted from `a`.  `f` is the fuel of `ret`. -/
def bounces (f : Nat) : Nat → State → Nat → State × Nat
  | 0, s, a => (s, a)
  | n + 1, ⟨T, c, R, p, w, far⟩, a =>
    match T with
    | .alt false (k + 1) :: r =>
      let j := k / 2
      let r' := if k % 2 = 0 then r else .alt false 0 :: r
      if solid r' then
        let R := pushVal c 1 R
        let R := putVal 0 j R
        bounces f n ⟨r', 0, R, p, w + (42 * c + 46) + j * 46, far⟩ a
      else (⟨T, c, R, p, w, far⟩, a)
    | .alt false 0 :: .one u :: r =>
      if u % 4 = 1 && u != 1 && solid r then bounces f n ⟨r, u / 4 - 1, pushVal c 1 R, p, w + (42 * c + 46), far⟩ a
      else turnRound f n T c R p w far a
    | _ => turnRound f n T c R p w far a
where
  /-- One bounce at the wall T. -/
  @[inline] turnRound (f n : Nat) (T : Wall) (c : Nat) (R : List (Nat × Nat)) (p w : Nat) (far : Option (Queue × List (Nat × Nat)))
      (a : Nat) : State × Nat :=
    match ret false f T c with
    | some (.D Y) =>
      match R with
      | (v, k + 2) :: R => bounces f n ⟨pushAlt false 0 Y, v, (v, k + 1) :: R, p + 1, w - 42 * v, far⟩ (a + w)
      | (v, 1) :: R => bounces f n ⟨pushAlt false 0 Y, v, R, p + 1, w - 42 * v, far⟩ (a + w)
      | (_, 0) :: _ => (⟨T, c, R, p, w, far⟩, a)
      | [] => match far with
        | none => bounces f n ⟨pushAlt false 0 Y, 0, [], p, w, none⟩ (a + w)
        | some _ => bounces f n (nearer c T R p w far) a
    | some (.M Y) =>
      -- the next value goes into the marker, and the one after it is read
      match R with
      | (v, k + 2) :: R => bounces f n ⟨pushAlt false 0 (push (4 * v + 6) Y), v, putVal v k R, p + 1, w - 84 * v - 46, far⟩ (a + w)
      | (v, 1) :: R =>
        match R with
        | (v', k + 1) :: R => bounces f n ⟨pushAlt false 0 (push (4 * v + 6) Y), v', putVal v' k R, p + 1, w - 42 * v - 42 * v' - 46, far⟩ (a + w)
        | (_, 0) :: _ => (⟨T, c, (v, 1) :: R, p, w, far⟩, a)
        | [] => match far with
          | none => bounces f n ⟨pushAlt false 0 (push (4 * v + 6) Y), 0, [], p, w - 42 * v - 46, none⟩ (a + w)
          | some _ => bounces f n (nearer c T [(v, 1)] p w far) a
      | (_, 0) :: _ => (⟨T, c, R, p, w, far⟩, a)
      | [] => match far with
        | some _ => bounces f n (nearer c T R p w far) a
        | none => match p with
          | 0 => (⟨T, c, R, p, w, far⟩, a)
          | p + 1 => bounces f n ⟨pushAlt false 0 (push 6 Y), 0, [], p, w - 46, none⟩ (a + w)
    | some (.B Y) =>
      match turn f (flipRight R p far Y) with
      | some s => bounces f n s a
      | none => (⟨T, c, R, p, w, far⟩, a)
    | _ => (⟨T, c, R, p, w, far⟩, a)

/-- Runs are taken from the left end of the regular stretch until their number is odd and all are at least 5 long. -/
def trim : Nat → Queue → Wall → Queue × Wall
  | 0, q, r => (q, r)
  | f + 1, q, r =>
    if q.size % 2 = 1 && q.atLeast 5 then (q, r)
    else match q.popL with
      | none => (q, r)
      | some (k, q') => trim f q' (flipOne (if q'.size % 2 = 0 then 2 else 1) (flipOnes k r))

/-- **A pass over the whole regular stretch** q, after the run of k at its right end has been added: every run becomes three shorter. -/
@[inline] def pass (k : Nat) (q : Queue) (r : Wall) (R : List (Nat × Nat)) (l p w a : Nat) : Option (State × Nat) :=
  let q := q.pushR k
  if h : q.atLeast 3 = true then
    let s := q.total
    some (⟨r, 0, [(0, 2)], p + 4 * q.size - 1, w + 46 * s + 155 * q.size - 46, some (q.shorten h, (0, l + 2) :: R)⟩,
      a + (4 * q.size * w + 184 * (q.weighted - s) - w))
  else none

/-- Like `bounces`, but a pass over the regular stretch is made in one move, and so is the group of eight bounces it consists of
(`group` in `TableRunProof.lean`): two long runs of the value 1 with three single 1s between them. -/
def moves (f : Nat) : Nat → State → Nat → State × Nat
  | 0, s, a => (s, a)
  | n + 1, s, a =>
    match s with
    | ⟨.alt false 0 :: .alt false 0 :: .alt false x :: .alt false 0 :: .alt false 0 :: .alt false 0 :: .alt false y :: .alt false 0 :: r,
        0, (0, k + 4) :: R, p, w, far⟩ =>
      if x % 2 = 0 && y % 2 = 0 && 12 ≤ x && 6 ≤ y then
        moves f n ⟨.alt false 0 :: .alt false 0 :: r, 0, (0, y / 2 - 2) :: (1, 1) :: (0, x / 2 - 4) :: (2, 1) :: (0, k + 2) :: R, p + 8,
          w + 23 * (x + y) + 218, far⟩ (a + (8 * w + 46 * x + 720))
      else let q := bounces f 1 s a; moves f n q.1 q.2
    | ⟨.alt true x :: .clean q :: r, 0, (0, k + 4) :: R, p, w, none⟩ =>
      if x % 2 = 0 && 10 ≤ x then
        let (q, r) := trim f q r
        let (t, r₁) := pop r
        let (u, r₂) := pop r₁
        if q.size % 2 = 1 && q.atLeast 5 && t = 1 && u = 1 && solid r₂ then
          match pass (x / 2) q r R k p w a with
          | some z => moves f n z.1 z.2
          | none => (s, a)
        else (s, a)
      else let q := bounces f 1 s a; moves f n q.1 q.2
    | s => let q := bounces f 1 s a; moves f n q.1 q.2

/-- Many moves, in portions of `m`, until `N` steps are made. -/
def check (f m N : Nat) : Nat → State → Nat → Bool
  | 0, _, _ => false
  | k + 1, s, a =>
    let q := moves f m s 0
    if N ≤ a + q.2 then true else if q.2 = 0 then false else check f m N k q.1 (a + q.2)

end H36703
