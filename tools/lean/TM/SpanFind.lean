import TM.Span

/-!
# The run of `TM.Span`: which meetings to prepare, which cycles to try

The choices are unproved code; every move goes through `move_ok`, `joinA_den`, `joinB_den` and `jump_more`.  The result is
`far_sound`: when `far` reports `N` steps, the machine makes `N` steps from blank tape without a halt.
-/

namespace TM
namespace Span

open RS (Lin flat app_flat)
open Meet (mach abs)

variable {Q : Type} [DecidableEq Q]

/-! ## Preparing a meeting (unproved) -/

/-- The longest word of a stretch the finder looks for by itself. -/
def PMAX : Nat := 80

/-- A stretch has at least this many cells and copies. -/
def CELLS : Nat := 32
def COPIES : Nat := 4

/-- A meeting longer than `SHORT` steps stops on the way when new stretches have come up, one of `LONG` steps in any case. -/
def SHORT : Nat := 1 <<< 13
def LONG : Nat := 1 <<< 19

/-- Cut the cells into spots and stretches, the last stretch `kw` repeated `kl` times. -/
def cut (x : Array Bool) (kw : List Bool) (kl : Nat) : Items := Id.run do
  let n := x.size
  let mut parts : Array (Nat × Nat × Nat × Nat) := #[]  -- spot from, to, period, copies
  let mut from_ := 0
  let mut i := 0
  -- `run[q]`: how many cells from here on repeat after `q` cells, found by looking ahead only as far as needed
  for _ in [0:n] do
    if i + CELLS > n then break
    let mut bq := 0
    let mut bl := 0
    for q in [1:PMAX + 1] do
      let mut l := q
      let need := max CELLS (COPIES * q)
      if i + need ≤ n && x[i]! == x[i + q]! then
        while i + l < n && x[i + l]! == x[i + l - q]! do l := l + 1
        if l ≥ need && l ≥ bl + q then bq := q; bl := l
    if bq = 0 then i := i + 1
    else
      parts := parts.push (from_, i, bq, bl / bq)
      i := i + bl / bq * bq
      from_ := i
  let last := (x.extract from_ n).toList
  let mut its : Items := [(last, hash last, kw, hash kw, kl)]
  for j in [0:parts.size] do
    let (a, b, q, k) := parts[parts.size - 1 - j]!
    let sp := (x.extract a b).toList
    let w := (x.extract b (b + q)).toList
    its := (sp, hash sp, w, hash w, k) :: its
  return its

/-- The shortest word that `v` repeats, and how often. -/
def root (v : Array Bool) : List Bool × Nat := Id.run do
  let n := v.size
  for q in [1:n + 1] do
    if n % q = 0 && (Array.range (n - q)).all fun i => v[i]! == v[i + q]! then return ((v.extract 0 q).toList, n / q)
  return (v.toList, 1)

/-- The cells left behind after `u`: copies of `g`, spots, and copies of `kw` (or blank cells) at the far end. -/
def parse (x : Array Bool) (g : List Bool) (kw : List Bool) (edge : Bool) : Nat × Items × List Bool := Id.run do
  let ga := g.toArray
  let gl := ga.size
  let mut a := 0
  let mut k0 := 0
  while gl > 0 && a + gl ≤ x.size && (Array.range gl).all (fun i => x[a + i]! == ga[i]!) do
    a := a + gl; k0 := k0 + 1
  if edge then
    let mut b := x.size
    while b > a && !x[b - 1]! do b := b - 1
    return (k0, cut (x.extract a b) [] 0, [])
  let ka := kw.toArray
  let kl := ka.size
  let mut b := x.size
  let mut k1 := 0
  while kl > 0 && a + kl ≤ b && (Array.range kl).all (fun i => x[b - kl + i]! == ka[i]!) do
    b := b - kl; k1 := k1 + 1
  let m := (x.extract a b).toList
  if m.length < 4 * gl + 4 && m ++ kw == g ++ m then return (k0 + k1, [], m)
  return (k0, cut (x.extract a b) kw k1, [])

/-- The head after `k` steps, on an array. -/
def runTo' (M : Q → Bool → Option (Bool × Dir × Q)) (k : Nat) (t : Array Bool) (p : Nat) (s : Q) : Array Bool × Nat × Q := Id.run do
  let mut t := t
  let mut p := p
  let mut s := s
  for _ in [0:k] do
    match M s t[p]! with
    | none => return (t, p, s)
    | some (w, dir, s') =>
      t := t.set! p w
      p := match dir with | .R => p + 1 | .L => p - 1
      s := s'
  return (t, p, s)

/-- An entry of the head into a new copy of a stretch: the state, the time, and the farthest cell it goes back to before the next
entry, counted from there. -/
structure Ent (Q : Type) where
  s : Q
  t : Nat
  back : Nat
  deriving Inhabited

/-- Follow the head at the spot of `c` until it travels on over a stretch. `none`: a halt, or more than `K` cells of a stretch or
an end of the tape too far away. -/
def prepare (δ : Q → Bool → Option (Bool × Dir × Q)) [Inhabited Q] (c : C Q) (K : Nat) : Option (Rule Q) := Id.run do
  let M := mach δ c.d
  let wb := match c.beh with | [] => [] | g :: _ => g.w
  let wa := match c.ahead with | [] => [] | g :: _ => g.w
  let eb := c.beh.isEmpty
  let ea := c.ahead.isEmpty
  let ab := wb.toArray
  let aa := wa.toArray
  let pb := ab.size
  let pa := aa.size
  if (!eb && pb = 0) || (!ea && pa = 0) then return none
  let L := K                          -- the first cell of the spot
  let R := K + c.pre.length + c.sp.length  -- the first cell after it
  let mut t : Array Bool := (Array.range K).map fun i => !eb && ab[(K - 1 - i) % pb]!
  t := t ++ c.pre.reverse.toArray ++ c.sp.toArray
  t := t ++ (Array.range K).map fun i => !ea && aa[i % pa]!
  let t0 := t
  let p0 := K + c.pre.length
  let mut p := p0
  let mut s := c.s
  let mut lo := p
  let mut hi := p
  let mut entR : Array (Ent Q) := #[]
  let mut entL : Array (Ent Q) := #[]
  -- the outermost cells before each entry
  let mut los : Array Nat := #[]
  let mut his : Array Nat := #[]
  let mut k := 0
  let mut mark := SHORT
  for _ in [0:LONG + 1] do
    if p < 2 || p + 2 > t.size then return none
    for side in [true, false] do
      let edge := if side then ea else eb
      let q := if side then pa else pb
      let ent := if side then entR else entL
      let i := ent.size
      -- the first cell of the next copy
      if !edge && (if side then p = R + i * q else p + 1 + i * q = L) then
        let ent := ent.push ⟨s, k, 0⟩
        if side then
          entR := ent; los := los.push lo
        else
          entL := ent; his := his.push hi
        for P in [1:min i 24 + 1] do
          let a := i - P
          if ent[a]!.s != s then continue
          let D := (Array.range P).foldl (fun D j => D.max (ent[a + j]!.back - j * q)) 0
          let D := D
          if D > 400 then continue
          let T := ent[a]!.t
          -- the tape when the head entered copy `a`
          let (tt, pp, _) := runTo' M T t0 p0 c.s
          let (kept, touched) := if side then (pb, los[a]!) else (pa, his[a]!)
          -- cells taken on the side left behind
          let avail := if side then pp - L else R - 1 - pp
          let used := if side then L - touched else touched + 1 - R
          let need := used.max (D - avail)
          let edgeK := if side then eb else ea
          let nk := if edgeK then need else (need + kept - 1) / kept
          let cells := if edgeK then nk else nk * kept
          let x : Array Bool := if side then (tt.extract (L - cells) pp).reverse else tt.extract (pp + 1) (R + cells)
          if x.size < D then continue
          let u := (x.extract 0 D).toList
          let w := if side then wa else wb
          let d' := if side then c.d else !c.d
          let stR := ent[i]!.t - T
          match bsteps (mach δ d') stR (u, flat P w, s) with
          | some (l, [], s2) =>
            if s2 != s || l.take D != u then continue
            let (g, j) := root (l.drop D).toArray
            let (k0, its, y) := parse (x.extract D x.size) g (if side then wb else wa) edgeK
            let (nb, na) := if side then (nk, a) else (a, nk)
            return some (.meet ⟨c.d, c.s, c.pre, c.sp, wb, wa, eb, ea, nb, na, if side then T else T - 1, side, s, u, hash u, P, stR,
              g, hash g, j, k0, its, y⟩)
          | _ => continue
    if k = mark then
      mark := 2 * mark
      let (nb, l) := if eb then (L - lo, (t.extract (min lo L) p).reverse) else
        let nb := (L - lo + pb - 1) / pb
        (nb, (t.extract (L - nb * pb) p).reverse)
      let (na, r) := if ea then (hi + 1 - R, t.extract p (max (hi + 1) R)) else
        let na := (hi + 1 - R + pa - 1) / pa
        (na, t.extract p (R + na * pa))
      let (_, lI, ly) := parse l [] wb eb
      let (_, rI, ry) := parse r [] wa ea
      if 2 < lI.length + rI.length || k ≥ LONG then
        return some (.rest ⟨c.d, c.s, c.pre, c.sp, wb, wa, eb, ea, nb, na, k, s, lI, ly, rI, ry⟩)
    match M s t[p]! with
    | none => return none
    | some (w, dir, s') =>
      t := t.set! p w
      p := match dir with | .R => p + 1 | .L => p - 1
      s := s'
      k := k + 1
      lo := min lo p
      hi := max hi p
      if entR.size > 0 then
        let i := entR.size - 1
        let e := entR[i]!
        let b := R + i * pa - p
        if b > e.back then entR := entR.set! i { e with back := b }
      if entL.size > 0 then
        let i := entL.size - 1
        let e := entL[i]!
        let b := p - (L - 1 - i * pb)
        if L ≤ p + 1 + i * pb && b > e.back then entL := entL.set! i { e with back := b }
  return none

/-! ## The run -/

variable (δ : Q → Bool → Option (Bool × Dir × Q))

abbrev Memo := Std.HashMap UInt64 {m : Rule Q // m.chk δ = true}

def wordOf : Side → UInt64
  | [] => 0
  | g :: _ => g.hw + 1

def keyOf (ix : Q → Nat) (c : C Q) : UInt64 :=
  let d : UInt64 := if c.d then 1 else 0
  mixHash (mixHash c.h c.hp) (mixHash (mixHash (wordOf c.beh) (wordOf c.ahead)) (d * 64 + UInt64.ofNat (ix c.s)))

/-- The cells known of a side's first gap. -/
def gapOf : Side → Nat
  | [] => 0
  | g :: _ => g.n.a

/-- The base of the rolling hash of the history. -/
def BASE : UInt64 := 0x9E3779B97F4A7C15

/-- One meeting of the finder's history: its key, the configuration before it, the numbers of stretches left and right. -/
structure Ev (Q : Type) where
  key : UInt64
  c : C Q
  nl : Nat
  nr : Nat

structure Find where
  memo : Memo δ
  nl : Nat
  nr : Nat
  hist : Array (Ev Q) := #[]
  sums : Array UInt64 := #[0]
  pow : Array UInt64 := #[1]
  occ : Std.HashMap UInt64 (List Nat) := {}
  jumps : Nat := 0
  meets : Nat := 0
  bad : Nat := 0
  skip : Nat := 0  -- no search for a cycle before the history is this long

variable {δ} in
def Find.forget (F : Find δ) : Find δ :=
  if F.hist.isEmpty then F else { F with hist := #[], sums := #[0], occ := {}, skip := 0 }

variable {δ} in
/-- As many stretches left and right as `c` has. -/
def Find.count (F : Find δ) (c : C Q) : Find δ :=
  { F with nl := (if c.d then c.beh else c.ahead).length, nr := (if c.d then c.ahead else c.beh).length }

variable {δ} in
def Find.jumped (F : Find δ) : Find δ :=
  let { memo, nl, nr, hist, sums, pow, occ, jumps, meets, bad, skip } := F
  { memo, nl, nr, hist, sums, pow, occ, jumps := jumps + 1, meets, bad, skip }

variable {δ} in
def Find.failed (F : Find δ) (P : Nat) : Find δ :=
  let { memo, nl, nr, hist, sums, pow, occ, jumps, meets, bad, skip := _ } := F
  { memo, nl, nr, skip := hist.size + P + 1, hist, sums, pow, occ, jumps, meets, bad := bad + 1 }

variable {δ} in
/-- After the rule `m`, for a head that now goes to the right (`d`). -/
def Find.moved (F : Find δ) (d : Bool) (m : Rule Q) : Find δ :=
  let { memo, nl, nr, hist, sums, pow, occ, jumps, meets, bad, skip } := F
  let (nl, nr) := match m with
    | .meet m =>
      let n := m.its.length
      if d then (nl + n, nr - 1) else (nl - 1, nr + n)
    | .rest m =>
      let (a, b) := if d then (m.lI, m.rI) else (m.rI, m.lI)
      (nl + (a.length - 1), nr + (b.length - 1))
  { memo, nl, nr, hist, sums, pow, occ, jumps, meets := meets + 1, bad, skip }

variable {δ} in
def Find.record (F : Find δ) (e : Ev Q) (k : UInt64) : Find δ :=
  let n := F.hist.size
  let s : UInt64 := F.sums.back! * BASE + (k ^^^ (k >>> 29)) * 0xBF58476D1CE4E5B9
  let { memo, nl, nr, hist, sums, pow, occ, jumps, meets, bad, skip } := F
  let pow := if pow.size ≤ sums.size then pow.push (pow.back! * BASE) else pow
  let old := occ.getD k []
  { memo, nl, nr, hist := hist.push e, sums := sums.push s, pow, occ := occ.insert k (n :: old), jumps, meets, bad, skip }

/-- A family reached from `T`. -/
structure Sym (eL eR : Bool) (T : C Q) where
  c : C Q
  s : Lin
  ok : OK δ eL eR T c s

/-- Why the cycle could not be run for all lengths: the number of cycles to take as one, or `0` for a stretch too short. -/
def whyNot (m : Rule Q) (c : C Q) : Nat :=
  match m with
  | .rest _ => 0
  | .meet m =>
    match if m.pass then c.ahead else c.beh with
    | [] => 0
    | g :: _ => if g.n.b % m.P = 0 && g.n.c % m.P = 0 then 0 else m.P / Nat.gcd m.P (Nat.gcd g.n.b g.n.c)

/-- The next `k` rules from a family, or why this is not possible. -/
def symRun (memo : Memo δ) (ix : Q → Nat) {eL eR : Bool} {T : C Q} : Nat → Sym δ eL eR T → Except Nat (Sym δ eL eR T)
  | 0, S => .ok S
  | k + 1, S =>
    match memo[keyOf ix S.c]? with
    | none => .error 1
    | some m =>
      match h : m.1.move eL eR S.c with
      | none => .error (whyNot m.1 S.c)
      | some (c', s') => symRun memo ix k ⟨c', S.s.add s', S.ok.trans (rule_ok m.2 h)⟩

/-- The run from blank tape so far. -/
structure Run (q0 : Q) where
  c : C Q
  n : Nat
  ok : steps δ n (blankCfg q0) = some (c.den (0, 0) blank blank)

/-- The next period, `P` rules, `y` times; the stretch with number `i` changes by `chB i` (`chA i`) in each.  The error is that of
`whyNot`, `1` if there is no such cycle. -/
def jump (memo : Memo δ) (ix : Q → Nat) {q0 : Q} (r : Run δ q0) (P y kb ka : Nat) (chB chA : Nat → Int) : Except Nat (Run δ q0) :=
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
    | .error q => .error q
    | .ok S =>
      if h2 : S.c = T.shift ∧ T.shiftOK = true then
        .ok ⟨(T.inst (y, 0)).more B A, r.n + RS.sumS0 S.s y, steps_seq δ r.ok (jump_more
          (by
            show r.c = { r.c with beh := instS (0, y) T.beh ++ B, ahead := instS (0, y) T.ahead ++ A }
            rw [h1.1, h1.2, List.take_append_drop, List.take_append_drop])
          rfl rfl (h2.1 ▸ S.ok) h2.2)⟩
      else .error 1
  else .error 1

/-- The changes of the first `k` stretches from `a` to `b`, which must be the same from `z` to `a`; and how often the shrinking
ones allow another cycle. -/
def changes : Nat → Side → Side → Side → Option (Array Int × Option Nat)
  | 0, _, _, _ => some (#[], none)
  | k + 1, x :: z, y :: a, w :: b =>
    let e : Int := (w.n.a : Int) - y.n.a
    if e != (y.n.a : Int) - x.n.a || x.hw != y.hw || y.hw != w.hw || y.h != w.h then none else
    match changes k z a b with
    | none => none
    | some (r, m) =>
      let m := if e < 0 then
          let q := w.n.a / (-e).toNat
          some (match m with | none => q | some m => min m q)
        else m
      some (r.push e, m)
  | _, _, _, _ => none

/-- Look for a cycle that ends at the meeting of `r.c` to come and take it as often as the lengths allow.
The error is the length of a cycle that did not work. -/
def tryJump (ix : Q → Nat) {q0 : Q} (r : Run δ q0) (F : Find δ) (k : UInt64) : Option (Except Nat (Run δ q0)) := Id.run do
  let n := F.hist.size
  if n < F.skip then return none
  let mut tries := 0
  for z in F.occ.getD k [] do
    tries := tries + 1
    if tries > 12 then return none
    let P := n - z
    if 2 * P > n then return none
    if F.sums[n]! - F.sums[n - P]! * F.pow[P]! != F.sums[n - P]! - F.sums[n - 2 * P]! * F.pow[P]! then continue
    let some e1 := F.hist[n - P]? | return none
    let some e2 := F.hist[n - 2 * P]? | return none
    if e1.nl != F.nl || e1.nr != F.nr || e2.nl != F.nl || e2.nr != F.nr then continue
    let mut ml := F.nl
    let mut mr := F.nr
    for e in F.hist.toSubarray (n - P) n do
      ml := min ml e.nl
      mr := min mr e.nr
    let kl := F.nl + 1 - ml
    let kr := F.nr + 1 - mr
    let (kb, ka) := if r.c.d then (kl, kr) else (kr, kl)
    let kb := min kb (if r.c.d then F.nl else F.nr)
    let ka := min ka (if r.c.d then F.nr else F.nl)
    let some (cb, mb) := changes kb e2.c.beh e1.c.beh r.c.beh | continue
    let some (ca, ma) := changes ka e2.c.ahead e1.c.ahead r.c.ahead | continue
    let m := match mb, ma with
      | some a, some b => some (min a b)
      | some a, none => some a
      | none, m => m
    let some m := m | continue
    let mut back := 1  -- cycles left over
    let mut q := 1     -- cycles taken as one
    for _ in [0:40] do
      if m / q < back + 2 || P * q > 200000 then return if back * q = 1 then none else some (.error P)
      match jump δ F.memo ix r (P * q) (m / q - back) kb ka (fun i => cb.getD (cb.size - 1 - i) 0 * q)
        (fun i => ca.getD (ca.size - 1 - i) 0 * q) with
      | .ok r' => return some (.ok r')
      | .error 0 => back := 2 * back
      | .error 1 => return some (.error P)
      | .error p => q := q * p
    return some (.error P)
  return none

/-- The meeting at hand, from memory or prepared now. -/
def meeting [Inhabited Q] (c : C Q) (k : UInt64) (F : Find δ) : Option {m : Rule Q // m.chk δ = true} × Find δ :=
  match F.memo[k]? with
  | some m => (some m, F)
  | none =>
    match (prepare δ c 600).orElse fun _ => prepare δ c 20000 with
    | none => (none, F)
    | some m => if h : m.chk δ = true then (some ⟨m, h⟩, { F with memo := F.memo.insert k ⟨m, h⟩ }) else (none, F)

/-- One move, and whether there was one; if not, no meeting could be prepared (a halt is near, or the finder is at its
limits). -/
def next [Inhabited Q] (ix : Q → Nat) {q0 : Q} (r : Run δ q0) (F : Find δ) : Run δ q0 × Find δ × Bool :=
  let k := keyOf ix r.c
  match meeting δ r.c k F with
  | (none, F) => (r, F, false)
  | (some m, F) =>
    let (nb, na) := match m.1 with | .meet m => (m.nb, m.na) | .rest m => (m.nb, m.na)
    if !r.c.beh.isEmpty && gapOf r.c.beh < nb then
      match h : joinB r.c with
      | none => (r, F, false)
      | some c' => (⟨c', r.n, by rw [r.ok, joinB_den h]⟩, F.forget.count c', true)
    else if !r.c.ahead.isEmpty && gapOf r.c.ahead < na then
      match h : joinA r.c with
      | none => (r, F, false)
      | some c' => (⟨c', r.n, by rw [r.ok, joinA_den h]⟩, F.forget.count c', true)
    else
      let kp := mixHash k (UInt64.ofNat F.nl)
      match tryJump δ ix r F kp with
      | some (.ok r') => (r', F.forget.jumped, true)
      | x =>
        let F := match x with | some (.error P) => F.failed P | _ => F
        match h : m.1.move true true r.c with
        | none => (r, F, false)
        | some (c', s) =>
          let F := (if F.hist.size > 400000 then F.forget else F)
          let F := F.record ⟨k, r.c, F.nl, F.nr⟩ kp
          (⟨c', r.n + s.ev (0, 0), steps_seq δ r.ok (rule_ok m.2 h (0, 0) blank blank (fun _ => rfl) (fun _ => rfl))⟩,
            F.moved c'.d m.1, true)

def runTo [Inhabited Q] (ix : Q → Nat) (N : Nat) {q0 : Q} : Nat → Run δ q0 → Find δ → Run δ q0 × Find δ
  | 0, r, F => (r, F)
  | f + 1, r, F =>
    if N ≤ r.n then (r, F) else
    match next δ ix r F with
    | (r, F, false) => (r, F)
    | (r, F, true) => runTo ix N f r F

/-- Blank tape, one spot without cells. -/
def start (q0 : Q) : Run δ q0 := ⟨⟨true, q0, [], [], hash ([] : List Bool), hash ([] : List Bool), [], []⟩, 0, rfl⟩

/-- The machine is followed from blank tape for `N` steps. -/
def far [Inhabited Q] (ix : Q → Nat) (q0 : Q) (N fuel : Nat) : Bool :=
  N ≤ (runTo δ ix N fuel (start δ q0) { memo := {}, nl := 0, nr := 0 }).1.n

omit [DecidableEq Q] in
theorem Run.sound {q0 : Q} (r : Run δ q0) {N : Nat} (h : N ≤ r.n) : ∃ c, steps δ N (blankCfg q0) = some c := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  have := r.ok
  rw [hk] at this
  exact steps_le δ this

/-- **A long run from blank tape.** -/
theorem far_sound [Inhabited Q] {ix : Q → Nat} {q0 : Q} {N fuel : Nat} (h : far δ ix q0 N fuel = true) :
    ∃ c, steps δ N (blankCfg q0) = some c := Run.sound δ _ (of_decide_eq_true h)

end Span
end TM
