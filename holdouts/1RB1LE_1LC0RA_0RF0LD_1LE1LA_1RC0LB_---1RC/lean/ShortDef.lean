import LongRun

/-!
# A level on short numbers

At level `i` the counters have about `i` binary digits, but only a few of them matter.  Here a number `N` is kept as
`K N = y 2^E + r` with `E = i - G` and small whole numbers `K`, `y`, `r` (`K` odd; `G` is 30, or more
where that is not enough).  A state `A(a, b)` is kept by `a` and `T = a + b`:

* `n` doublings take `a + 2` to `2^n (a + 2)` and `T` to `T + n`;
* if then `2a > T`, the next step takes `a` to `2a - T + 1` and `T` to `T + 3` when `T` is odd, and to a state `B` when `T` is even.

`T` stays about the same during a round, so `a` is doubled again and again modulo `T`.  When the large part of `a` comes back, the same steps
repeat until the small part has grown to the size of `2^E`, about `E` doublings later.  `jump` does them at once by a closed form.

This file has the program, `Short.lean` the proof that whatever it answers is right.
-/

set_option autoImplicit false

namespace H113170.Short

/-- `K a = ya 2^E + ra` and `K (a + b) = yt 2^E + rt`. -/
structure Sy where
  K : Int
  ya : Int
  ra : Int
  yt : Int
  rt : Int

def big : Nat := 2 ^ 1000

/-- `y 2^E + r ≤ y' 2^E + r'`, if `2^E ≥ big`. -/
def le (y r y' r' : Int) : Bool := (decide (y < y') && decide (r - r' ≤ big)) || (decide (y = y') && decide (r ≤ r'))

def lt (y r y' r' : Int) : Bool := le y (r + 1) y' r'

def bits (y r : Int) (E : Nat) : Nat := if y = 0 then r.natAbs.log2 else E + y.natAbs.log2

/-- `(y 2^E + r) 2^n`. -/
def twice (E n : Nat) (y r : Int) : Option (Int × Int) :=
  if n ≤ 1000 then some (y * 2 ^ n, r * 2 ^ n)
  else if y = 0 ∧ E ≤ n ∧ n ≤ E + 1000 then some (r * 2 ^ (n - E), 0)
  else none

/-- `n` doublings. -/
def leapBy (E n : Nat) (s : Sy) : Option Sy :=
  match twice E n s.ya (s.ra + 2 * s.K) with
  | none => none
  | some (y, r) => if le y r s.yt (s.rt + (n + 2) * s.K) then some ⟨s.K, y, r - 2 * s.K, s.yt, s.rt + n * s.K⟩ else none

/-- All doublings, until `T ≤ 2a`; and their number. -/
def leap (E : Nat) : Nat → Nat → Sy → Option (Nat × Sy)
  | 0, _, _ => none
  | f + 1, m, s =>
    if le s.yt s.rt (2 * s.ya) (2 * s.ra) then some (m, s) else
      let n := bits s.yt s.rt E - bits s.ya (s.ra + 2 * s.K) E
      match leapBy E n s with
      | some s' => leap E f (m + n) s'
      | none => match leapBy E (n - 1) s with
        | some s' => leap E f (m + (n - 1)) s'
        | none => none

/-- The step `A → A` with `2a > T`, `T` odd. -/
def step (s : Sy) : Sy := ⟨s.K, 2 * s.ya - s.yt, 2 * s.ra - s.rt + s.K, s.yt, s.rt + 3 * s.K⟩

/-- The effect of some steps `n doublings, then step`: `a` becomes `Q a + u - w T`, `T` becomes `T + g`. -/
structure Eff where
  Q : Int
  w : Int
  u : Int
  g : Int

def Eff.next (e : Eff) (n : Nat) : Eff :=
  let P : Int := 2 ^ (n + 1)
  ⟨P * e.Q, P * e.w + 1, P * e.u + (2 * P - 3 - n) - e.g, e.g + n + 3⟩

def eff (l : List Nat) : Eff := l.foldl Eff.next ⟨1, 0, 0, 0⟩

/-- The steps `l` from large parts within `e` of `y`, at `T` within 1 of `yt`. -/
def planOk (K yt : Int) : List Nat → Int → Int → Bool
  | [], _, _ => true
  | n :: l, y, e =>
    let P : Int := 2 ^ (n + 1)
    decide (n % 2 = 1) && decide (K * (2 * P + n + 3) ≤ big) && decide (P * (y + e) + 4 ≤ 2 * yt) && decide (yt + 2 ≤ P * (y - e)) &&
      planOk K yt l (P * y - yt) (P * e + 2)

def reduce (s : Sy) : Sy :=
  let g : Int := Nat.gcd s.K.natAbs (Nat.gcd (Nat.gcd s.ya.natAbs s.yt.natAbs) (Nat.gcd s.ra.natAbs s.rt.natAbs))
  if g ≤ 1 then s else
    let t : Sy := ⟨s.K / g, s.ya / g, s.ra / g, s.yt / g, s.rt / g⟩
    if 0 < g ∧ g * t.K = s.K ∧ g * t.ya = s.ya ∧ g * t.ra = s.ra ∧ g * t.yt = s.yt ∧ g * t.rt = s.rt then t else s

/-- The steps `l`, `t` times, if they take the large part of `a` to itself. -/
def jump (E : Nat) (l : List Nat) (s : Sy) : Option Sy :=
  let e := eff l
  let m := l.foldl (fun m n => m + n + 1) 0
  if m = 0 ∨ 400 < m then none else
  let t := (E + m - 1) / m
  let q := e.Q - 1
  let H := q * (s.K * e.u - e.w * s.rt) - s.K * e.w * e.g
  let A := q * q * s.ra + H
  let C := s.K * q * e.w * e.g
  let h : Int := (A.natAbs >>> (E - m * (t - 1)) : Nat) + 1
  let d := (h + 1) / (q * q) + 1
  if 1 ≤ t ∧ m * (t - 1) ≤ E ∧ E ≤ m * t ∧ e.Q = 2 ^ m ∧ q * s.ya = e.w * s.yt ∧ s.ra % 2 = 0 ∧ s.rt % 2 = 0 ∧
      (H.natAbs : Int) + C.natAbs * t ≤ big ∧ (s.rt.natAbs : Int) + s.K * (t * e.g) ≤ big ∧ h + 1 ≤ q * q * d ∧ planOk s.K s.yt l s.ya d then
    some (reduce ⟨s.K * (q * q), q * q * s.ya + A * 2 ^ (m * t - E), C * t - H, q * q * s.yt, q * q * (s.rt + s.K * (t * e.g))⟩)
  else none

/-- What is left of the seen states up to one with the large part `y`: the steps since then. -/
def since (y : Int) : List (Int × Nat) → List Nat → Option (List Nat)
  | [], _ => none
  | (y', n) :: l, acc => if y = y' then some (n :: acc) else since y l (n :: acc)

/-- From a state to one with `T ≤ 2a` and `T` even. -/
def chain (E : Nat) : Nat → List (Int × Nat) → Sy → Option Sy
  | 0, _, _ => none
  | f + 1, seen, s =>
    match (if s.ya = 0 then none else since s.ya (seen.take 200) []).bind (fun l => jump E l s) with
    | some s' => chain E f [] s'
    | none => match leap E 8 0 s with
      | none => none
      | some (n, t) => if t.rt % 2 = 0 then some t else
          if lt t.yt t.rt (2 * t.ya) (2 * t.ra) then chain E f ((s.ya, n) :: seen) (step t) else none

/-- A round, from `A(2, b)` to `A(2, b')`; `T = b + 2`. -/
def round (E : Nat) (K yt rt : Int) : Option (Int × Int × Int) :=
  match chain E 5000 [] ⟨K, 0, 2 * K, yt, rt⟩ with
  | none => none
  | some s =>
    if lt s.yt s.rt (2 * s.ya) (2 * s.ra) then
      match leap E 8 0 ⟨s.K, 0, 2 * s.K, 2 * s.ya - s.yt, 2 * s.ra - s.rt + s.K⟩ with
      | none => none
      | some (_, u) =>
        let y := 2 * u.ya + 2 * (s.yt - s.ya)
        let r := 2 * u.ra + 2 * (s.rt - s.ra + s.K)
        if u.yt = 2 * u.ya ∧ u.rt = 2 * u.ra then some (s.K, y + 2 * u.ya, r + 2 * u.ra + 8 * s.K)
        else if lt u.yt u.rt (2 * u.ya) (2 * u.ra) then some (s.K, y, r + 4 * s.K) else none
    else none

/-- `q` with `2^(q+2) ≤ i + q + 6` and `i + q + 8 ≤ 2^(q+3)`. -/
def norm (i : Nat) : Option Nat :=
  let q := i.log2 - 2
  if 2 ^ (q + 2) ≤ i + q + 6 ∧ i + q + 8 ≤ 2 ^ (q + 3) then some q
  else if 2 ^ (q + 3) ≤ i + q + 7 ∧ i + q + 9 ≤ 2 ^ (q + 4) then some (q + 1) else none

/-- Rounds from `A(2, T - 2)`, `K T = y 2^E + r`, to the start of an odd level above `i₀`. -/
def rounds (E i₀ : Nat) : Nat → Nat → Int → Int → Int → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | f + 1, i, K, y, r =>
    let i := if le (K * 2 ^ (i + 3 - E)) 0 y (r + K * (3 + i)) then i + 1 else i
    let P : Int := 2 ^ ((2 * i + 7).log2 + 1)
    if i₀ < i ∧ i % 2 = 1 ∧ y = K * 2 ^ (i + 2 - E) then
      let v := r / K + 2 + i
      if r % K = 0 ∧ 0 ≤ v ∧ v ≤ 8 * i then some (i, v.toNat) else none
    else if i % 2 = 0 ∧ P ≤ big ∧ (K * (6 + 2 * i) + r) % P = 0 ∧ le (K * 2 ^ (i + 2 - E)) (K * P) y (r + K * (6 + 2 * i)) ∧ le y (r + K * (6 + 2 * i)) (K * 2 ^ (i + 3 - E)) 0 then
      match norm i with
      | some q => some (i + 1, 2 ^ (q + 3) - i - 3)
      | none => none
    else match round E K y r with
      | some (K, y, r) => rounds E i₀ f i K y r
      | none => none

/-- From the start `s` of the odd level `i` to the start of a later odd level; `y` has `G` digits or a few more. -/
def level (G i s : Nat) : Option (Nat × Nat) :=
  if i < 2000 ∨ 900 < G ∨ G < 20 ∨ i % 2 = 0 ∨ s % 2 = 0 then none
  else if 3 * s ≤ i then
    match norm (i + 1) with
    | some q => some (i + 2, 2 ^ (q + 3) - i - 4)
    | none => none
  else
    let E := i - G
    let W := 3 * s + 8 + i
    if i + 1 < 3 * s then
      let t := (E + 1) / 2
      if (W <<< (2 * t - E)) ≤ 2 ^ (G + 3) then rounds E i 4000 i 3 (3 * 2 ^ (G + 2) + W * 2 ^ (2 * t - E)) (-(8 + i) - 3 * (2 + i)) else none
    else rounds E i 4000 i 1 (2 ^ (G + 2)) (s - 2 - i)

/-- `level` with more and more digits. -/
def level' (i s : Nat) : Option (Nat × Nat) := (level 30 i s).or ((level 62 i s).or ((level 200 i s).or (level 800 i s)))

/-- Levels until level `J`. -/
def levels (J : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | f + 1, i, s => if J ≤ i then some (i, s) else match level' i s with
    | some (i, s) => levels J f i s
    | none => none

end H113170.Short
