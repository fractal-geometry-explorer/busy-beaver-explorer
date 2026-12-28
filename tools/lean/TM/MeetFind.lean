import TM.Meet

/-!
# The run of `TM.Meet`: which meetings to prepare, which cycles to try

The choices are unproved code; every move goes through `move_ok`, `joinA_den`, `joinB_den` and `jump_more`.  The result is
`far_sound`: when `far` reports `N` steps, the machine makes `N` steps from blank tape without a halt.
-/

namespace TM
namespace Meet

open RS (Lin)

variable {Q : Type} [DecidableEq Q]

/-! ## Preparing a meeting (unproved) -/

/-- The pairs (state, cell) from which the head goes on to the right over alternating cells, by whether it changes them. -/
def steady (M : Q → Bool → Option (Bool × Dir × Q)) (all : List Q) (f : Bool) : List (Q × Bool) := Id.run do
  let mut S := (all.flatMap fun s => [(s, false), (s, true)]).filter fun (s, b) =>
    match M s b with
    | some (w, .R, _) => w == (b ^^ f)
    | _ => false
  for _ in [0:2 * all.length + 1] do
    S := S.filter fun (s, b) => match M s b with
      | some (_, _, s') => S.contains (s', !b)
      | none => false
  return S

structure Env (Q : Type) where
  δ : Q → Bool → Option (Bool × Dir × Q)
  ix : Q → Nat
  /-- by direction, state and cell: 0 no steady travel, 1 unchanged, 2 changed -/
  way : Array Nat

def mkEnv (δ : Q → Bool → Option (Bool × Dir × Q)) (all : List Q) (ix : Q → Nat) : Env Q :=
  let tab (d : Bool) : List Nat :=
    let A := steady (mach δ d) all false
    let B := steady (mach δ d) all true
    all.flatMap fun s => [false, true].map fun b => if A.contains (s, b) then 1 else if B.contains (s, b) then 2 else 0
  ⟨δ, ix, (tab false ++ tab true).toArray⟩

def Env.go? (E : Env Q) (d : Bool) (s : Q) (b : Bool) : Nat :=
  E.way.getD ((if d then E.way.size / 2 else 0) + 2 * E.ix s + b.toNat) 0

/-- Fewer cells than this between two irregular places make them one spot. -/
def SPLIT : Nat := 20

/-- The first gap and the spots of these cells, nearest to the head first. -/
def parse (x : Array Bool) (edge : Bool) : Nat × Items := Id.run do
  let mut x := x
  if edge then
    while x.size > 0 && !x.back! do x := x.pop
    x := (x.push false).push false
  let mut spots : Array (Nat × Nat) := #[]
  for i in [0:x.size - 1] do
    if x[i]! == x[i + 1]! then
      match spots.back? with
      | some (a, b) => if i < b + 1 + SPLIT then spots := spots.pop.push (a, i + 1) else spots := spots.push (i, i + 1)
      | none => spots := spots.push (i, i + 1)
  let mut its : Items := []
  for j in [0:spots.size] do
    let (a, b) := spots[spots.size - 1 - j]!
    let next := if j = 0 then x.size else spots[spots.size - j]!.1
    let w := (x.extract a (b + 1)).toList
    its := (w, hash (([] : List Bool), w), !x[b]!, next - b - 1) :: its
  return (match spots[0]? with | some (a, _) => a | none => x.size, its)

/-- Follow the head at the spot of `c` until it leaves in a steady rhythm. `none`: a halt, or more than `K` cells of a gap or
`2 ^ 24` steps needed. -/
def prepare (E : Env Q) (c : C Q) (bb ba eb ea : Bool) (K : Nat) : Option (Mt Q) := Id.run do
  let M := mach E.δ c.d
  let np := c.pre.length
  let nw := c.w.length
  let L := K
  let R := K + np + nw - 1
  let mut t : Array Bool := (Array.range K).map fun i => !eb && par bb (K - 1 - i)
  t := t ++ c.pre.reverse.toArray ++ c.w.toArray
  t := t ++ (Array.range K).map fun i => !ea && par ba i
  let mut p := K + np
  let mut s := c.s
  let mut lo := L
  let mut hi := R
  let mut k := 0
  for _ in [0:1 <<< 24] do
    if p < 2 || p + 80 > t.size || p < 80 then return none
    let mut out := 0
    if p < lo then
      if !eb && E.go? (!c.d) s t[p]! != 0 then out := 2 else lo := p
    if p > hi then
      if !ea && E.go? c.d s t[p]! != 0 then out := 1 else hi := p
    if out != 0 then
      -- the head travels on; one cell at least, until the states of the rhythm repeat
      let D := if out = 1 then c.d else !c.d
      let f := E.go? D s t[p]! == 2
      let M := mach E.δ D
      let from_ := p
      let mut e := 0
      let mut P := 0
      for _ in [0:40] do
        let b := t[p]!
        s := (match M s b with | some (_, _, s') => s' | none => s)
        t := t.set! p (b ^^ f)
        p := if out = 1 then p + 1 else p - 1
        e := e + 1
        P := ((List.range 30).map fun i => 2 * i + 2).find? (fun P => go M f P s t[p]! == some s) |>.getD 0
        if P != 0 then break
      if P = 0 then return none
      let (nb, na) := if out = 1 then (L - lo + 1, from_ + e - 1 - R) else (L - (from_ - e), hi - R + 1)
      let x := if out = 1 then (t.extract (L - nb) p).reverse else t.extract (p + 1) (R + na + 1)
      let (k0, its) := parse x (if out = 1 then eb else ea)
      return some ⟨c.d, c.s, c.pre, c.w, bb, ba, eb, ea, nb, na, k + e, out = 1, s, f, P, k0, its⟩
    match M s t[p]! with
    | none => return none
    | some (w, dir, s') =>
      t := t.set! p w
      p := match dir with | .R => p + 1 | .L => p - 1
      s := s'
      k := k + 1
  return none

/-! ## The run -/

variable (δ : Q → Bool → Option (Bool × Dir × Q))

abbrev Memo := Std.HashMap UInt64 {m : Mt Q // m.chk δ = true}

/-- The first cell of a side's first gap, as a number. -/
def bitOf : Side → UInt64
  | [] => 0
  | g :: _ => if g.b then 2 else 1

def keyOf (ix : Q → Nat) (c : C Q) : UInt64 :=
  let a := bitOf c.beh * 3 + bitOf c.ahead
  let d : UInt64 := if c.d then 1 else 0
  mixHash c.h ((a * 2 + d) * 64 + UInt64.ofNat (ix c.s))

/-- The cells known of a side's first gap. -/
def gapOf : Side → Nat
  | [] => 0
  | g :: _ => g.n.a

/-- The base of the rolling hash of the history. -/
def BASE : UInt64 := 0x9E3779B97F4A7C15

/-- One meeting of the finder's history: what it was, where, the lengths of the gaps left and right, the cells it needed of
them. -/
structure Ev where
  key : UInt64
  pos : Int
  gl : Nat
  gr : Nat
  nl : Nat
  nr : Nat
  deriving Inhabited

structure Find where
  memo : Memo δ
  pos : Int := 0
  hist : Array Ev := #[]
  sums : Array UInt64 := #[0]
  pow : Array UInt64 := #[1]
  occ : Std.HashMap UInt64 (List Nat) := {}
  jumps : Nat := 0
  meets : Nat := 0
  bad : Nat := 0

variable {δ} in
def Find.forget (F : Find δ) : Find δ :=
  if F.hist.isEmpty then F else { F with hist := #[], sums := #[0], occ := {} }

variable {δ} in
def Find.jumped (F : Find δ) : Find δ :=
  let { memo, pos, hist, sums, pow, occ, jumps, meets, bad } := F
  { memo, pos, hist, sums, pow, occ, jumps := jumps + 1, meets, bad }

variable {δ} in
def Find.failed (F : Find δ) : Find δ :=
  let { memo, pos, hist, sums, pow, occ, jumps, meets, bad } := F
  { memo, pos, hist, sums, pow, occ, jumps, meets, bad := bad + 1 }

variable {δ} in
def Find.moved (F : Find δ) (d : Bool) : Find δ :=
  let { memo, pos, hist, sums, pow, occ, jumps, meets, bad } := F
  { memo, pos := if d then pos + 1 else pos - 1, hist, sums, pow, occ, jumps, meets := meets + 1, bad }

variable {δ} in
def Find.record (F : Find δ) (e : Ev) (k : UInt64) : Find δ :=
  let n := F.hist.size
  let s : UInt64 := F.sums.back! * BASE + (k ^^^ (k >>> 29)) * 0xBF58476D1CE4E5B9
  let { memo, pos, hist, sums, pow, occ, jumps, meets, bad } := F
  let pow := if pow.size ≤ sums.size then pow.push (pow.back! * BASE) else pow
  let old := occ.getD k []
  { memo, pos, hist := hist.push e, sums := sums.push s, pow, occ := occ.insert k (n :: old), jumps, meets, bad }

/-- A family reached from `T`. -/
structure Sym (eL eR : Bool) (T : C Q) where
  c : C Q
  s : Lin
  ok : OK δ eL eR T c s

def symRun (memo : Memo δ) (ix : Q → Nat) {eL eR : Bool} {T : C Q} : Nat → Sym δ eL eR T → Option (Sym δ eL eR T)
  | 0, S => some S
  | k + 1, S =>
    match memo[keyOf ix S.c]? with
    | none => none
    | some m =>
      match h : move δ eL eR m.1 S.c with
      | none => none
      | some (c', s') => symRun memo ix k ⟨c', S.s.add s', S.ok.trans (move_ok m.2 h)⟩

/-- The run from blank tape so far. -/
structure Run (q0 : Q) where
  c : C Q
  n : Nat
  ok : steps δ n (blankCfg q0) = some (c.den (0, 0) blank blank)

/-- The next period, `P` meetings, `y` times; the gap with number `g` changes by `ch g` in each. -/
def jump (memo : Memo δ) (ix : Q → Nat) {q0 : Q} (r : Run δ q0) (P y kb ka : Nat) (chB chA : Nat → Int) : Option (Run δ q0) :=
  let mk (ch : Nat → Int) (i : Nat) (g : Gap) : Gap :=
    let d := ch i
    if 0 ≤ d then { g with n := ⟨g.n.a, d.toNat, 0⟩ } else { g with n := ⟨g.n.a - (-d).toNat * y, 0, (-d).toNat⟩ }
  let T : C Q := { r.c with beh := (r.c.beh.take kb).mapIdx (mk chB), ahead := (r.c.ahead.take ka).mapIdx (mk chA) }
  let B := r.c.beh.drop kb
  let A := r.c.ahead.drop ka
  let eL := (if r.c.d then B else A).isEmpty
  let eR := (if r.c.d then A else B).isEmpty
  if h1 : instS (0, y) T.beh = r.c.beh.take kb ∧ instS (0, y) T.ahead = r.c.ahead.take ka then
    match symRun δ memo ix P (⟨T, Lin.k 0, OK.of_eq fun _ _ _ => rfl⟩ : Sym δ eL eR T) with
    | none => none
    | some S =>
      if h2 : S.c = T.shift ∧ T.shiftOK = true then
        some ⟨(T.inst (y, 0)).more B A, r.n + RS.sumS0 S.s y, steps_seq δ r.ok (jump_more
          (by
            show r.c = { r.c with beh := instS (0, y) T.beh ++ B, ahead := instS (0, y) T.ahead ++ A }
            rw [h1.1, h1.2, List.take_append_drop, List.take_append_drop])
          rfl rfl (h2.1 ▸ S.ok) h2.2)⟩
      else none
  else none

/-- Look for a cycle that ends at the meeting `e` to come and take it as often as the gaps allow. -/
def tryJump (ix : Q → Nat) {q0 : Q} (r : Run δ q0) (F : Find δ) (e : Ev) (k : UInt64) : Option (Option (Run δ q0)) := Id.run do
  let n := F.hist.size
  let mut tries := 0
  for z in F.occ.getD k [] do
    tries := tries + 1
    if tries > 12 then return none
    let P := n - z
    if 2 * P > n then return none
    if F.sums[n]! - F.sums[n - P]! * F.pow[P]! != F.sums[n - P]! - F.sums[n - 2 * P]! * F.pow[P]! then continue
    let mut ch : Std.HashMap Int Int := {}
    let mut lo := e.pos
    let mut hi := e.pos + 1
    let mut times : Option Nat := none
    let mut good := true
    for j in [0:P] do
      let a := F.hist[n - 1 - j]!
      let b := F.hist[n - 1 - j - P]!
      if a.pos != b.pos || a.key != b.key then good := false; break
      lo := min lo a.pos
      hi := max hi (a.pos + 1)
      let dl : Int := (a.gl : Int) - b.gl
      let dr : Int := (a.gr : Int) - b.gr
      ch := (ch.insertIfNew a.pos dl).insertIfNew (a.pos + 1) dr
      if dl < 0 then
        let q := (a.gl - a.nl) / (-dl).toNat
        times := some (match times with | none => q | some m => min m q)
      if dr < 0 then
        let q := (a.gr - a.nr) / (-dr).toNat
        times := some (match times with | none => q | some m => min m q)
    if !good then continue
    match times with
    | none => return some none
    | some m =>
      if m < 2 then return none
      let left (i : Nat) : Int := ch.getD (e.pos - i) 0
      let right (i : Nat) : Int := ch.getD (e.pos + 1 + i) 0
      let nl := (e.pos - lo).toNat + 1
      let nr := (hi - e.pos).toNat
      if r.c.d then return some (jump δ F.memo ix r P (m - 1) nl nr left right)
      else return some (jump δ F.memo ix r P (m - 1) nr nl right left)
  return none

/-- The meeting at hand, from memory or prepared now. -/
def meeting (E : Env Q) (c : C Q) (k : UInt64) (F : Find δ) : Option {m : Mt Q // m.chk δ = true} × Find δ :=
  match F.memo[k]? with
  | some m => (some m, F)
  | none =>
    let ask := prepare E c (bitOf c.beh == 2) (bitOf c.ahead == 2) c.beh.isEmpty c.ahead.isEmpty
    match (ask 600).orElse fun _ => ask 20000 with
    | none => (none, F)
    | some m => if h : m.chk δ = true then (some ⟨m, h⟩, { F with memo := F.memo.insert k ⟨m, h⟩ }) else (none, F)

/-- One move, and whether there was one; if not, no meeting could be prepared (a halt is near, or the finder is at its
limits). -/
def next (E : Env Q) {q0 : Q} (r : Run δ q0) (F : Find δ) : Run δ q0 × Find δ × Bool :=
  let k := keyOf E.ix r.c
  match meeting δ E r.c k F with
  | (none, F) => (r, F, false)
  | (some m, F) =>
    let gb := gapOf r.c.beh
    let ga := gapOf r.c.ahead
    if !r.c.beh.isEmpty && gb < m.1.nb then
      match h : joinB r.c with
      | none => (r, F, false)
      | some c' => (⟨c', r.n, by rw [r.ok, joinB_den h]⟩, F.forget, true)
    else if !r.c.ahead.isEmpty && ga < m.1.na then
      match h : joinA r.c with
      | none => (r, F, false)
      | some c' => (⟨c', r.n, by rw [r.ok, joinA_den h]⟩, F.forget, true)
    else
      let e : Ev := if r.c.d then ⟨k, F.pos, gb, ga, m.1.nb, m.1.na⟩ else ⟨k, F.pos, ga, gb, m.1.na, m.1.nb⟩
      let kp := mixHash k (hash F.pos)
      match tryJump δ E.ix r F e kp with
      | some (some r') => (r', F.forget.jumped, true)
      | some none => (r, F.forget.failed, true)
      | none =>
        match h : move δ true true m.1 r.c with
        | none => (r, F, false)
        | some (c', s) =>
          let F := match m.1.its with
            | [_] => (if F.hist.size > 400000 then F.forget else F).record e kp
            | _ => F.forget
          (⟨c', r.n + s.ev (0, 0), steps_seq δ r.ok (move_ok m.2 h (0, 0) blank blank (fun _ => rfl) (fun _ => rfl))⟩,
            F.moved c'.d, true)

def runTo (E : Env Q) (N : Nat) {q0 : Q} : Nat → Run δ q0 → Find δ → Run δ q0 × Find δ
  | 0, r, F => (r, F)
  | f + 1, r, F =>
    if N ≤ r.n then (r, F) else
    match next δ E r F with
    | (r, F, false) => (r, F)
    | (r, F, true) => runTo E N f r F

/-- The cells `x` before blank tape, as a side. -/
def side (x : List Bool) : Side :=
  let (k, its) := parse x.toArray true
  build (x.headD false) k its []

/-- `side` is right about these cells. -/
def sideOK (x : List Bool) : Bool :=
  let (k, its) := parse x.toArray true
  let y := alts (x.headD false) k ++ icells its
  endGap its == 0 && x ++ List.replicate (y.length - x.length) false == y ++ List.replicate (x.length - y.length) false

theorem den_side {x : List Bool} (h : sideOK x = true) (v : Nat × Nat) : den v blank (side x) = app x blank := by
  unfold sideOK at h
  unfold side
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only
  rw [den_build v blank _ _ _ [] (by simpa only [fits, beq_iff_eq] using h.1), ← RS.app_append_false_blank x, h.2,
    RS.app_append_false_blank, ← app_app, app_alts]
  rfl

/-- The first `k` steps one by one, then the tape as gaps and spots. -/
def start (q0 : Q) (k : Nat) : Option (Run δ q0) :=
  match h : bsteps δ k (List.replicate k false, List.replicate (k + 1) false, q0) with
  | some (l, x :: r, s) =>
    if h2 : sideOK l = true ∧ sideOK r = true then
      some ⟨⟨true, s, [], [x], hash (([] : List Bool), [x]), side l, side r⟩, k, by
        have e := bsteps_spec δ k h blank blank
        rw [← RS.blank_eq_app_false, ← RS.blank_eq_app_false] at e
        show steps δ k ⟨blank, blank, q0⟩ = _
        rw [e]
        simp only [C.den, abs, ite_true, den_side h2.1, den_side h2.2, app]⟩
    else none
  | _ => none

/-- The machine is followed from blank tape for `N` steps, the first `k` one by one. -/
def far (all : List Q) (ix : Q → Nat) (q0 : Q) (k N fuel : Nat) : Bool :=
  match start δ q0 k with
  | none => false
  | some r => N ≤ (runTo δ (mkEnv δ all ix) N fuel r { memo := {} }).1.n

omit [DecidableEq Q] in
theorem Run.sound {q0 : Q} (r : Run δ q0) {N : Nat} (h : N ≤ r.n) : ∃ c, steps δ N (blankCfg q0) = some c := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  have := r.ok
  rw [hk] at this
  exact steps_le δ this

/-- **A long run from blank tape.** -/
theorem far_sound {all : List Q} {ix : Q → Nat} {q0 : Q} {k N fuel : Nat} (h : far δ all ix q0 k N fuel = true) :
    ∃ c, steps δ N (blankCfg q0) = some c := by
  unfold far at h
  split at h
  · cases h
  · exact Run.sound δ _ (of_decide_eq_true h)

end Meet
end TM
