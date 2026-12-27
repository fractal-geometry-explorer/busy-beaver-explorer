import Engine

/-!
# A faster macro engine for 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA

The rules are those of `Engine.lean`.  Two things there cost more the longer the tape gets, and are gone here:

* a word `D n`, `S n`, `PL n` that is taken apart is written with runs of `10` and of single ones (`Kind.T`, `Kind.U`)
  instead of its cells, so a rule costs the same for every `n`;
* the calls of a returning word go to the reservoir at the far end of the left tape, past all the blocks `D n` between.
  The left tape is kept in three pieces, `X` near the head, a list `A` of blocks `D n` only, and the rest `K`.  Calls
  pass `A` without looking at it (`calls_fen`).

`step` is one rule, or one machine step where no rule applies; `run_sound` says that every node of the run stands for
a configuration the machine reaches.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace H164391.Fast

open TM

/-! ## Reading the items -/

/-- Take the cell `b` off the front. -/
def strip1 (b : Bool) : List Item → Option (List Item)
  | .bits (a :: w) :: xs => if a = b then some (push (.bits w) xs) else none
  | .run .U n (k + 1) :: xs => if b then some (push (.run .U n k) xs) else none
  | .run .T n (k + 1) :: xs => if b then some (.bits [false] :: push (.run .T n k) xs) else none
  | _ => none

def stripN : List Bool → List Item → Option (List Item)
  | [], xs => some xs
  | b :: p, xs => match strip1 b xs with
    | some ys => stripN p ys
    | none => none

/-- The leading ones, counted, and the rest. -/
def onesI : List Item → Nat × List Item
  | .bits w :: xs =>
    let p := ones w
    if p.2 = [] then let q := onesI xs; (p.1 + q.1, q.2) else (p.1, .bits p.2 :: xs)
  | .run .U _ k :: xs => let q := onesI xs; (k + q.1, q.2)
  | xs => (0, xs)

/-- Read the front as blocks `D n` where it can be read so. -/
def tok : Nat → List Item → List Item
  | 0, xs => xs
  | f + 1, xs =>
    let p := onesI xs
    if p.1 = 0 then xs
    else if p.1 % 2 = 1 then
      match stripN [false, false] p.2 with
      | some r => push (.run .D (p.1 / 2) 1) (tok f r)
      | none => xs
    else match p.2 with
      | .run .D n (k + 1) :: r => push (.run .D (n + p.1 / 2) 1) (push (.run .D n k) r)
      | _ => xs

/-- The leading words `10`, counted, and the rest. -/
def tens : List Item → Nat × List Item
  | .bits w :: xs =>
    let p := takeW [true, false] w.length w
    if p.2 = [] then let q := tens xs; (p.1 + q.1, q.2) else (p.1, .bits p.2 :: xs)
  | .run .T _ k :: xs => let q := tens xs; (k + q.1, q.2)
  | xs => (0, xs)

/-- The front as `(10)^b 1^u`, with a word `S n` or `PL n` there taken apart. -/
def front (xs : List Item) : Nat × Nat × List Item :=
  let p := tens xs
  match p.2 with
  | .run .S n (k + 1) :: ys => (p.1 + (n + 1), 1, push (.run .S n k) ys)
  | .run .P n (k + 1) :: ys => (p.1 + (n + 4), 2 * n + 1, push (.bits [false, true, true, false, true]) (push (.run .P n k) ys))
  | ys => let q := onesI ys; (p.1, q.1, q.2)

/-- `(10)^b 1^u` in front of the items. -/
def mk (b u : Nat) (xs : List Item) : List Item := push (.run .T 0 b) (push (.run .U 0 u) xs)

/-! ## The left tape in three pieces -/

structure Node where
  X : List Item
  A : List (Nat × Nat)
  K : List Item
  R : List Item
  q : St
  deriving Repr, DecidableEq

def pushA (d k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | (d', k') :: A => if d = d' then (d, k + k') :: A else (d, k) :: (d', k') :: A
  | [] => [(d, k)]

/-- Put items that are all blocks `D n` in front of `A`. -/
def addA : List Item → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], A => some A
  | .run .D d k :: xs, A => match addA xs A with
    | some B => some (pushA d k B)
    | none => none
  | _, _ => none

def ofA (A : List (Nat × Nat)) (K : List Item) : List Item := A.foldr (fun p xs => .run .D p.1 p.2 :: xs) K

def snoc : List Item → Item → List Item
  | [], it => [it]
  | [x], it => push x [it]
  | x :: y :: xs, it => x :: snoc (y :: xs) it

/-- All blocks `D n` in front but the last. -/
def splitD : List Item → List (Nat × Nat) × List Item
  | .run .D d k :: .run .D d' k' :: xs => let p := splitD (.run .D d' k' :: xs); (pushA d k p.1, p.2)
  | xs => ([], xs)

def pull (n : Node) : Node :=
  match n.A with
  | (d, k) :: A => { n with X := snoc n.X (.run .D d k), A := A }
  | [] => match n.K with
    | it :: K => { n with X := snoc n.X it, K := K }
    | [] => n

def settle (n : Node) : Node :=
  match n.A, n.K with
  | [], .run .D d k :: .run .D d' k' :: xs =>
    let p := splitD (.run .D d k :: .run .D d' k' :: xs); { n with A := p.1, K := p.2 }
  | _, _ => n

/-- The items up to the last one that is not a block `D n`, and the blocks behind it, in front of `A`. -/
def cut (A : List (Nat × Nat)) : List Item → List Item × List (Nat × Nat)
  | [] => ([], A)
  | .run .D d k :: xs => match cut A xs with
    | ([], B) => ([], pushA d k B)
    | (Y, B) => (.run .D d k :: Y, B)
  | it :: xs => let p := cut A xs; (it :: p.1, p.2)

/-- Move the far end of `X` to `A`; if something else than blocks is in the way, all of `A` goes to `K` first. -/
def spill (n : Node) : Node :=
  let p := cut n.A (n.X.drop 5)
  if p.1.length < 20 then { n with X := n.X.take 5 ++ p.1, A := p.2 }
  else { n with X := n.X.take 5, A := [], K := p.1 ++ ofA p.2 n.K }

/-- Keep `X` between 4 and 12 items. -/
def fix (n : Node) : Node :=
  match n.X with
  | _ :: _ :: _ :: _ :: ys => match ys with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => settle (spill n)
    | _ => n
  | _ => pull (pull (pull (pull (settle n))))

/-! ## Calls -/

def coll (h j k : Nat) (xs : List Item) : Option (Nat × List Item) :=
  match stripN [true, false] xs with
  | none => none
  | some zs => match tok 8 zs with
    | .run .D 0 kd :: ys =>
      let hd := min h (kd / 2)
      if hd = 0 then none
      else some (hd, push (.run .D j k) (push (.run .D (j + 1) 1) (push (.run .D 3 (hd - 1)) (push (.run .D 2 1)
        (push (.bits [true, false]) (push (.run .D 0 (kd - 2 * hd)) ys))))))
    | _ => none

/-- Calls that stay in the items given. -/
def callsX (h : Nat) : List Item → Option (Nat × List Item)
  | .run .D j (k + 1) :: xs => match coll h j k xs with
    | some x => some x
    | none => match callsX h xs with
      | some x => some (x.1, push (.run .D j (k + 1)) x.2)
      | none => none
  | _ => none

/-- Up to `h` calls into the left tape `r`, `A`, `K`: the number served, and what they leave. -/
def callL (h : Nat) (r : List Item) (A : List (Nat × Nat)) (K : List Item) :
    Option (Nat × List Item × List Item) :=
  match callsX h r with
  | some x => some (x.1, x.2, K)
  | none => match A, K with
    | [], [] => match callsF h r with
      | some x => some (x.1, x.2, [])
      | none => none
    | _, _ => match addA r [] with
      | none => none
      | some _ => match callsF h K with
        | some x => some (x.1, r, x.2)
        | none => none

/-! ## The rules -/

abbrev Out := List Item × List Item × St

/-- State E: `r` is the left tape behind `0100`, `l` the right tape behind a `1`. -/
def ruleE (r l : List Item) : Option Out :=
  match r with
  | .run .D d (k + 1) :: r => some (push (.bits [false, true, false, false]) r, push (.bits [true]) (push (.run .S d (k + 1)) l), .E)
  | _ => match strip1 true r with
    | none => none
    | some r1 => match popD r1 with
      | some (d, r2) => some (push (.bits [true, true]) (push (.run .D (d + 1) 1) (push (.bits [true, false]) r2)), l, .B)
      | none => match strip1 false r1 with
        | none => none
        | some r2 => match tok 8 r2 with
          | .run .D a (ka + 1) :: r3 =>
            if 2 ≤ a ∧ 1 ≤ ka then
              some (push (.bits [false, true, false, false, true, false]) (push (.run .D a ((ka + 1) % 2)) r3),
                push (.bits [true]) (push (.run .P (a - 2) ((ka + 1) / 2)) l), .E)
            else match popD (push (.run .D a ka) r3) with
              | none => none
              | some (m, r4) => match a with
                | 0 => some (push (.bits [true, true, false, false]) (push (.run .D (m + 2) 1) (push (.bits [true, false]) r4)), l, .C)
                | 1 => some (push (.bits [true, true]) (push (.run .D 0 2) (push (.run .D (m + 1) 1) (push (.bits [true, false]) r4))), l, .B)
                | a + 2 => some (push (.bits [false, true, false, false, true, false]) r4,
                    push (.bits [true]) (mk (m + 2) (2 * a + 1) (push (.bits [false, true, true, false, true]) l)), .E)
          | r3 => match stripN [true, false] r3 with
            | none => none
            | some r4 => match popD (tok 8 r4) with
              | none => none
              | some (d, r5) => some (push (.bits [false, true, false, false]) r5,
                  push (.bits [true]) (mk d 2 (push (.bits [false, true, true, false, true]) l)), .E)

/-- State B: `r` is the left tape behind `11`, the right tape is `(10)^b 1^u l`. -/
def ruleB (r : List Item) (b u : Nat) (l : List Item) : Option Out :=
  match b, u with
  | b + 1, u + 1 => some (push (.bits [true, true]) (push (.run .D b 1) r), push (.run .U 0 u) l, .B)
  | b + 1, 0 => match stripN [false, true, true, false, true] l with
    | some l' => some (push (.bits [true, true, false, false]) (push (.run .D (b + 1) 1) r), l', .C)
    | none => none
  | 0, u + 2 => match popD r with
    | some (d, r') => some (push (.bits [false, true, false, false]) r', push (.bits [true]) (mk (d + 1) u l), .E)
    | none => match strip1 true r with
      | none => none
      | some r1 => match popD r1 with
        | some (d, r') => some (push (.bits [true, true, true, false]) r', mk (d + 2) u l, .B)
        | none => none
  | 0, 0 => match stripN [false, false, true, true, false, true] l with
    | some l' => some (push (.bits [true, true, false, false]) (tok 8 (push (.run .U 0 4) r)), l', .C)
    | none => match l with
      | .bits w :: xs => match takeW [false, true] w.length w with
        | (a + 1, v) => some (push (.run .U 0 (2 * (a + 1) + 2)) r, push (.bits v) xs, .B)
        | _ => none
      | _ => none
  | _, _ => none

/-- State C: `r` is the left tape behind `1100`, the right tape is `(10)^b 1^u l`. -/
def ruleC (r : List Item) (b u : Nat) (l : List Item) : Option Out :=
  match b, u with
  | b + 1, u + 1 => some (push (.bits [true, true]) (push (.run .D (b + 1) 1) r), push (.run .U 0 u) l, .B)
  | _, _ => none

/-- `k` words `PL pn` in front, as many as can be paid for. -/
def retPL (pn k : Nat) (r : List Item) (A : List (Nat × Nat)) (K : List Item) : Option (Nat × List Item × List Item) :=
  if pn % 3 = 1 then
    let m := 2 * (pn / 3) + 1
    match callL (k * m) r A K with
    | none => none
    | some x =>
      if x.1 = k * m then some (k, x.2)
      else
        let k2 := x.1 / m
        if k2 = 0 then none
        else match callL (k2 * m) r A K with
          | none => none
          | some y => if y.1 = k2 * m then some (k2, y.2) else none
  else none

def put (n : Node) : Option Out → Option Node
  | some o => some { n with X := o.1, R := o.2.1, q := o.2.2 }
  | none => none

/-- E walks left over ones. -/
def walkE (n : Node) : Option Node :=
  let p := onesI n.X
  let q := onesI n.R
  if p.1 = 0 ∨ q.1 = 0 then none else some { n with X := p.2, R := push (.run .U 0 (p.1 + q.1)) q.2 }

def stepE (n : Node) : Option Node :=
  match strip1 true n.R, stripN [false, true, false, false] n.X with
  | some l, some r0 =>
    let r := tok 8 r0
    match callL 1 r n.A n.K with
    | some (1, r', K') => some { n with X := push (.bits [true, true]) r', K := K', R := l, q := .B }
    | _ => put n (ruleE r l)
  | some _, none => walkE n
  | _, _ => match strip1 false n.R, n.X with
    | some l, .run .D 0 k :: r => some { n with X := r, R := push (.bits [false]) (push (.run .Z 0 k) l) }
    | _, _ => none

def loopB (n : Node) (r : List Item) (b u : Nat) (l : List Item) : Option Node :=
  if b ≠ 0 ∧ 3 ≤ u then
    match callL (u / 3) r n.A n.K with
    | some (hd, r', K') =>
      if hd ≤ u / 3 then some { n with X := push (.bits [true, true]) r', K := K', R := mk b (u - 3 * hd) l } else none
    | none => none
  else none

def stepB (n : Node) : Option Node :=
  match stripN [true, true] n.X with
  | none => none
  | some r0 =>
    let r := tok 8 r0
    match n.R with
    | .run .S d (k + 1) :: l => some { n with X := push (.bits [true, true]) (push (.run .D d (k + 1)) r), R := l }
    | R =>
      let p := match R with
        | .run .P pn (k + 1) :: l => (match retPL pn (k + 1) r n.A n.K with
          | some y => some (pn, k + 1, l, y)
          | none => none)
        | _ => none
      match p with
      | some (pn, k, l, k2, r', K') =>
        some { X := push (.bits [true, true, false, false]) (push (.run .D (pn + 5) (k2 - 1)) (push (.run .D (pn + 4) 1) r')),
               A := n.A, K := K', R := push (.run .P pn (k - k2)) l, q := .C }
      | none =>
        let f := front R
        match loopB n r f.1 f.2.1 f.2.2 with
        | some m => some m
        | none => put n (ruleB r f.1 f.2.1 f.2.2)

def loopC (n : Node) (r : List Item) (b u : Nat) (l : List Item) : Option Node :=
  if 3 ≤ u then
    match callL (u / 3) r n.A n.K with
    | some (hd, r', K') =>
      if 0 < hd ∧ hd ≤ u / 3 then
        some { n with X := push (.bits [true, true]) r', K := K', R := mk (b + 1) (u - 3 * hd) l, q := .B } else none
    | none => none
  else none

/-- C and B walk right over `(10)^b`. -/
def walkC (n : Node) : Option Node :=
  let p := tens n.R
  if p.1 = 0 then none else some { n with X := push (.run .U 0 (2 * p.1)) n.X, R := p.2 }

def stepC (n : Node) : Option Node :=
  match stripN [true, true, false, false] n.X with
  | none => walkC n
  | some r0 =>
    let r := tok 8 r0
    match n.R with
    | .run .Z _ k :: l => some { n with X := push (.bits [true, true, false, false]) (push (.run .D 0 k) r), R := l }
    | R =>
      let p := match R with
        | .run .P pn (k + 1) :: l => (match retPL pn (k + 1) r n.A n.K with
          | some y => some (pn, k + 1, l, y)
          | none => none)
        | _ => none
      match p with
      | some (pn, k, l, k2, r', K') =>
        some { X := push (.bits [true, true, false, false]) (push (.run .D (pn + 5) k2) r'),
               A := n.A, K := K', R := push (.run .P pn (k - k2)) l, q := .C }
      | none =>
        let f := front R
        match loopC n r f.1 f.2.1 f.2.2 with
        | some m => some m
        | none => put n (ruleC r f.1 f.2.1 f.2.2)

/-- Write the first item so that its first cell can be taken off. -/
def open1 : List Item → List Item
  | .run .D n (k + 1) :: xs => .run .U 0 (2 * n + 1) :: push (.bits [false, false]) (push (.run .D n k) xs)
  | .run .S n (k + 1) :: xs => .run .T 0 (n + 1) :: push (.bits [true]) (push (.run .S n k) xs)
  | .run .P n (k + 1) :: xs => .run .T 0 (n + 4) :: .run .U 0 (2 * n + 1) :: push (.bits [false, true, true, false, true]) (push (.run .P n k) xs)
  | .run .Z n (k + 1) :: xs => .bits [true, true, false] :: push (.run .Z n k) xs
  | xs => xs

/-- The first cell of the left tape, and what is left of `X`. -/
def popX (n : Node) : Option (Bool × List Item) :=
  match strip1 true (open1 n.X), strip1 false n.X with
  | some ys, _ => some (true, ys)
  | none, some ys => some (false, ys)
  | none, none => match n.X, n.A, n.K with
    | [], [], [] => some (false, [])
    | _, _, _ => none

/-- One machine step. -/
def raw (n : Node) : Option Node :=
  let R := open1 n.R
  let p := match strip1 true R, strip1 false R with
    | some ys, _ => some (true, ys)
    | none, some ys => some (false, ys)
    | none, none => match R with
      | [] => some (false, [])
      | _ => none
  match p with
  | none => none
  | some (b, R') => match trans n.q b with
    | none => none
    | some (w, .R, s) => some { n with X := push (.bits [w]) n.X, R := R', q := s }
    | some (w, .L, s) => match popX n with
      | none => none
      | some (a, X') => some { n with X := X', R := push (.bits [a, w]) R', q := s }

def rules (n : Node) : Option Node :=
  match n.q with
  | .E => stepE n
  | .B => stepB n
  | .C => stepC n
  | _ => none

def step (n : Node) : Option Node :=
  let m := fix n
  match rules m with
  | some m' => some m'
  | none => raw m

/-- `k` rules or steps. -/
def run : Nat → Node → Option Node
  | 0, n => some n
  | k + 1, n => match step n with
    | none => none
    | some n' => run k n'


/-! ## What the items stand for -/

theorem pw_app (w : List Bool) (k : Nat) (T : Tape) : pw (app w) k T = rep k w T := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pw, ih, rep_succ]

theorem den_T (n k : Nat) (xs : List Item) (T : Tape) : den (.run .T n k :: xs) T = rep k [true, false] (den xs T) :=
  pw_app _ k _

theorem den_U (n k : Nat) (xs : List Item) (T : Tape) : den (.run .U n k :: xs) T = rep k [true] (den xs T) :=
  pw_app [true] k _

theorem pw_U (n k : Nat) (T : Tape) : pw (wt .U n) k T = rep k [true] T := pw_app [true] k T

theorem den_mk (b u : Nat) (xs : List Item) (T : Tape) :
    den (mk b u xs) T = rep b [true, false] (rep u [true] (den xs T)) := by
  simp only [mk, den_push, den_T, den_U]

theorem strip1_spec {b : Bool} {xs ys : List Item} (h : strip1 b xs = some ys) (T : Tape) :
    den xs T = cons b (den ys T) := by
  unfold strip1 at h
  split at h
  · next a w xs =>
    split at h
    · next e => cases h; subst e; simp only [den_push, den, app_cons]
    · cases h
  · next n k xs =>
    split at h
    · next e => cases h; subst e; simp only [den_push, den]; rfl
    · cases h
  · next n k xs =>
    split at h
    · next e =>
      cases h; subst e
      show _ = cons true (cons false (den (push (.run .T n k) xs) T))
      simp only [den_push, den]; rfl
    · cases h
  · cases h

theorem stripN_spec : ∀ {p : List Bool} {xs ys : List Item}, stripN p xs = some ys → ∀ T : Tape,
    den xs T = app p (den ys T)
  | [], xs, ys, h, T => by cases h; rfl
  | b :: p, xs, ys, h, T => by
    unfold stripN at h
    split at h
    · next zs e => rw [strip1_spec e, stripN_spec h]; rfl
    · cases h

theorem app_nil_eq {w : List Bool} (h : w = []) (T : Tape) : app w T = T := by subst h; rfl

theorem onesI_spec (xs : List Item) (T : Tape) : den xs T = rep (onesI xs).1 [true] (den (onesI xs).2 T) := by
  induction xs with
  | nil => rfl
  | cons it xs ih =>
    cases it with
    | bits w =>
      simp only [onesI]
      split
      · next e =>
        simp only [rep_add]
        rw [← ih]
        show app w (den xs T) = _
        rw [ones_spec w, app_nil_eq e]
      · exact ones_spec w _
    | run kd n k =>
      cases kd <;> first | rfl | skip
      simp only [onesI, rep_add]
      rw [← ih]
      exact den_U n k xs T

theorem tens_spec (xs : List Item) (T : Tape) : den xs T = rep (tens xs).1 [true, false] (den (tens xs).2 T) := by
  induction xs with
  | nil => rfl
  | cons it xs ih =>
    cases it with
    | bits w =>
      simp only [tens]
      split
      · next e =>
        simp only [rep_add]
        rw [← ih]
        show app w (den xs T) = _
        rw [takeW_spec [true, false] w.length w, app_nil_eq e]
      · exact takeW_spec [true, false] w.length w _
    | run kd n k =>
      cases kd <;> first | rfl | skip
      simp only [tens, rep_add]
      rw [← ih]
      exact den_T n k xs T

theorem two_ones (n : Nat) (T : Tape) : rep (2 * n) [true] T = rep n [true, true] T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, rep_add 2 (2 * n), ih]; rfl

theorem three_ones (n : Nat) (T : Tape) : rep (3 * n) [true] T = rep n [true, true, true] T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 + 3 * n by omega, rep_add 3 (3 * n), ih]; rfl

theorem den_tok (f : Nat) : ∀ (xs : List Item) (T : Tape), den (tok f xs) T = den xs T := by
  induction f with
  | zero => intro xs T; rfl
  | succ f ih =>
    intro xs T
    simp only [tok]
    split
    · rfl
    · split
      · next hodd =>
        split
        · next r e =>
          simp only [den_push, den, ih]
          rw [onesI_spec xs, stripN_spec e]
          have h1 : (onesI xs).1 = 2 * ((onesI xs).1 / 2) + 1 := by omega
          generalize (onesI xs).1 / 2 = m at h1 ⊢
          rw [h1, rep_ones]; rfl
        · rfl
      · next hev =>
        split
        · next n k r e =>
          simp only [den_push, den]
          rw [onesI_spec xs, e]
          have h1 : (onesI xs).1 = 2 * ((onesI xs).1 / 2) := by omega
          generalize (onesI xs).1 / 2 = m at h1 ⊢
          rw [h1, two_ones]
          show Dt (n + m) (pw (Dt n) k (den r T)) = rep m [true, true] (Dt n (pw (Dt n) k (den r T)))
          unfold Dt
          rw [Nat.add_comm n m, rep_add]
        · rfl

theorem rep_one (T : Tape) : cons true T = rep 1 [true] T := rfl

theorem S_front (n : Nat) (T : Tape) : Swt n T = rep (n + 1) [true, false] (rep 1 [true] T) := rfl

theorem P_front (n : Nat) (T : Tape) : PLt n T =
    rep (n + 4) [true, false] (rep (2 * n + 1) [true] (app [false, true, true, false, true] T)) := by
  rw [rep_ones]; rfl

theorem front_spec (xs : List Item) (T : Tape) :
    den xs T = rep (front xs).1 [true, false] (rep (front xs).2.1 [true] (den (front xs).2.2 T)) := by
  rw [tens_spec xs]
  unfold front
  dsimp only
  split
  · next n k ys e =>
    simp only [e, den_push, den]
    show rep _ _ (Swt n (pw (Swt n) k (den ys T))) = _
    rw [S_front, rep_add (tens xs).1 (n + 1)]
    rfl
  · next n k ys e =>
    simp only [e, den_push, den]
    show rep _ _ (PLt n (pw (PLt n) k (den ys T))) = _
    rw [P_front, rep_add (tens xs).1 (n + 4)]
    rfl
  · show rep _ _ (den (tens xs).2 T) = _
    rw [onesI_spec (tens xs).2]

/-! ## The three pieces -/

/-- The tape of a list of blocks `D n`. -/
def fen : List (Nat × Nat) → Tape → Tape
  | [], T => T
  | (d, k) :: A, T => pw (Dt d) k (fen A T)

def Node.tl (n : Node) : Tape := fen n.A (den n.K blank)
def Node.cfg (n : Node) : Config := ⟨den n.X n.tl, den n.R blank, n.q⟩

theorem fen_pushA (d k : Nat) (A : List (Nat × Nat)) (T : Tape) : fen (pushA d k A) T = pw (Dt d) k (fen A T) := by
  unfold pushA
  split
  · split
    · next h => subst h; simp only [fen, pw_add]
    · rfl
  · rfl

theorem fen_addA : ∀ {xs : List Item} {A B : List (Nat × Nat)}, addA xs A = some B → ∀ T : Tape,
    fen B T = den xs (fen A T)
  | [], A, B, h, T => by cases h; rfl
  | .bits w :: xs, A, B, h, T => by simp [addA] at h
  | .run kd d k :: xs, A, B, h, T => by
    cases kd <;> simp only [addA, reduceCtorEq] at h
    split at h
    · next C e =>
      cases h
      rw [fen_pushA, fen_addA e]; rfl
    · cases h

theorem den_ofA (A : List (Nat × Nat)) (K : List Item) (T : Tape) : den (ofA A K) T = fen A (den K T) := by
  induction A with
  | nil => rfl
  | cons p A ih => show pw (Dt p.1) p.2 (den (ofA A K) T) = _; rw [ih]; rfl

theorem den_append (xs ys : List Item) (T : Tape) : den (xs ++ ys) T = den xs (den ys T) := by
  induction xs with
  | nil => rfl
  | cons it xs ih => cases it <;> simp only [List.cons_append, den, ih]

theorem den_snoc : ∀ (xs : List Item) (it : Item) (T : Tape), den (snoc xs it) T = den xs (den [it] T)
  | [], it, T => rfl
  | [x], it, T => by simp only [snoc, den_push]; cases x <;> rfl
  | x :: y :: xs, it, T => by
    have := den_snoc (y :: xs) it T
    cases x <;> simp only [snoc, den, this]

theorem splitD_spec : ∀ (xs : List Item) (T : Tape), fen (splitD xs).1 (den (splitD xs).2 T) = den xs T := by
  intro xs
  fun_induction splitD xs with
  | case1 d k d' k' xs p ih => intro T; rw [fen_pushA]; simp only [p, ih]; rfl
  | case2 xs h => intro T; rfl

theorem pull_cfg (n : Node) : (pull n).cfg = n.cfg := by
  obtain ⟨X, A, K, R, q⟩ := n
  unfold pull
  cases A with
  | cons p A => simp only [Node.cfg, Node.tl, den_snoc]; rfl
  | nil =>
    cases K with
    | nil => rfl
    | cons it K =>
      simp only [Node.cfg, Node.tl, den_snoc]
      cases it <;> rfl

theorem settle_cfg (n : Node) : (settle n).cfg = n.cfg := by
  obtain ⟨X, A, K, R, q⟩ := n
  unfold settle
  split
  · next d k d' k' xs hA hK =>
    simp only at hA hK
    subst hA hK
    simp only [Node.cfg, Node.tl, splitD_spec]; rfl
  · rfl

theorem cut_spec (A : List (Nat × Nat)) (xs : List Item) (T : Tape) :
    den (cut A xs).1 (fen (cut A xs).2 T) = den xs (fen A T) := by
  fun_induction cut A xs with
  | case1 => rfl
  | case2 d k xs B e ih => rw [e] at ih; rw [fen_pushA]; show pw _ _ _ = pw _ _ _; rw [← ih]; rfl
  | case3 d k xs Y B _ e ih => rw [e] at ih; show pw _ _ _ = pw _ _ _; rw [← ih]
  | case4 it xs _ p ih => cases it <;> simp only [den, p, ih]

theorem spill_cfg (n : Node) : (spill n).cfg = n.cfg := by
  obtain ⟨X, A, K, R, q⟩ := n
  have e : ∀ T, den X T = den (X.take 5) (den (X.drop 5) T) := by
    intro T; rw [← den_append, List.take_append_drop]
  unfold spill
  dsimp only
  split
  · simp only [Node.cfg, Node.tl, den_append, cut_spec, e]
  · simp only [Node.cfg, Node.tl, fen, den_append, den_ofA, cut_spec, e]

theorem fix_cfg (n : Node) : (fix n).cfg = n.cfg := by
  unfold fix
  split
  · split
    · rw [settle_cfg, spill_cfg]
    · rfl
  · simp only [pull_cfg, settle_cfg]

/-! ## Calls -/

theorem coll_spec {h j k : Nat} {xs : List Item} {hd : Nat} {s : List Item} (H : coll h j k xs = some (hd, s))
    (T : Tape) : calls hd (den (.run .D j (k + 1) :: xs) T) (den s T) := by
  unfold coll at H
  split at H
  · cases H
  · next zs hz =>
    split at H
    · next kd ys ht =>
      simp only at H
      split at H
      · cases H
      · next hne =>
        simp only [Option.some.injEq, Prod.mk.injEq] at H
        obtain ⟨h1, h2⟩ := H
        subst h2
        have hle : 2 * hd ≤ kd := by rw [← h1]; have := Nat.min_le_right h (kd / 2); omega
        have hpos : hd = (hd - 1) + 1 := by rw [h1] at hne; omega
        have ekd : kd = 2 * ((hd - 1) + 1) + (kd - 2 * hd) := by omega
        have e0 : den zs T = pw (Dt 0) kd (den ys T) := by rw [← den_tok 8 zs, ht]; rfl
        have e1 : den (.run .D j (k + 1) :: xs) T
            = pw (Dt j) k (Dt j (cons true (cons false (pw (Dt 0) (2 * ((hd - 1) + 1)) (pw (Dt 0) (kd - 2 * hd) (den ys T)))))) := by
          show pw (Dt j) (k + 1) (den xs T) = _
          rw [stripN_spec hz T, e0, pw_comm (Dt j) k, ← pw_add, ← ekd]
          rfl
        rw [e1, h1]
        simp only [den_push, den, wt, pw, app_cons, app_nil]
        rw [hpos]
        exact calls_D_pow j k (calls_collision (hd - 1) j _)
    · cases H

theorem callsX_spec (h : Nat) : ∀ (r : List Item) (hd : Nat) (s : List Item), callsX h r = some (hd, s) → ∀ T : Tape,
    calls hd (den r T) (den s T) := by
  intro r
  fun_induction callsX h r with
  | case1 j k xs x e =>
    intro hd s H T
    cases H; exact coll_spec e T
  | case2 j k xs e x e2 ih =>
    intro hd s H T
    cases H
    rw [den_push]
    exact calls_D_pow j (k + 1) (ih _ _ e2 T)
  | case3 => intro hd s H; cases H
  | case4 => intro hd s H; cases H

/-- **Calls pass a list of blocks `D n` without changing it.** -/
theorem calls_fen (A : List (Nat × Nat)) {c : Nat} {r s : Tape} (h : calls c r s) : calls c (fen A r) (fen A s) := by
  induction A with
  | nil => exact h
  | cons p A ih => exact calls_D_pow p.1 p.2 ih

theorem callL_spec {h : Nat} {r : List Item} {A : List (Nat × Nat)} {K : List Item} {hd : Nat} {r' K' : List Item}
    (H : callL h r A K = some (hd, r', K')) :
    calls hd (den r (fen A (den K blank))) (den r' (fen A (den K' blank))) := by
  unfold callL at H
  split at H
  · next x e => cases H; exact callsX_spec h r _ _ e _
  · split at H
    · split at H
      · next x e => cases H; exact callsF_spec h r _ _ e
      · cases H
    · split at H
      · cases H
      · next B e =>
        split at H
        · next x e2 =>
          cases H
          have h1 := calls_fen B (calls_fen A (callsF_spec h K _ _ e2))
          rw [fen_addA e, fen_addA e] at h1
          exact h1
        · cases H

theorem coll_le {h j k : Nat} {xs : List Item} {x : Nat × List Item} (H : coll h j k xs = some x) : x.1 ≤ h := by
  unfold coll at H
  split at H
  · cases H
  · split at H
    · simp only at H
      split at H
      · cases H
      · cases H; exact Nat.min_le_left _ _
    · cases H

theorem callsX_le (h : Nat) : ∀ (r : List Item) (x : Nat × List Item), callsX h r = some x → x.1 ≤ h := by
  intro r
  fun_induction callsX h r with
  | case1 j k xs x e => intro y H; cases H; exact coll_le e
  | case2 j k xs e x e2 ih => intro y H; cases H; exact ih x e2
  | case3 => intro y H; cases H
  | case4 => intro y H; cases H

theorem callsF_le (h : Nat) : ∀ (r : List Item) (x : Nat × List Item), callsF h r = some x → x.1 ≤ h := by
  intro r
  induction r with
  | nil => intro x H; cases H
  | cons it xs ih =>
    intro x H
    cases it with
    | bits w =>
      simp only [callsF] at H
      split at H
      · cases H; exact Nat.le_refl _
      · cases H
    | run kd j k =>
      simp only [callsF] at H
      split at H
      · cases k with
        | zero => cases H
        | succ k =>
          simp only at H
          split at H
          · next y e =>
            cases H
            unfold H164391.coll at e
            split at e
            · simp only at e
              split at e
              · cases e
              · cases e; exact Nat.min_le_left _ _
            · cases e
          · cases e2 : callsF h xs with
            | none => rw [e2] at H; cases H
            | some y => rw [e2] at H; cases H; exact ih y e2
      · cases H

theorem callL_le {h : Nat} {r : List Item} {A : List (Nat × Nat)} {K : List Item} {x : Nat × List Item × List Item}
    (H : callL h r A K = some x) : x.1 ≤ h := by
  unfold callL at H
  split at H
  · next y e => cases H; exact callsX_le h r y e
  · split at H
    · split at H
      · next y e => cases H; exact callsF_le h r y e
      · cases H
    · split at H
      · cases H
      · split at H
        · next y e => cases H; exact callsF_le h K y e
        · cases H

theorem Reach.of' {c c' d d' : Config} (h : Reach c c') (hc : d = c) (hd : c' = d') : Reach d d' := by
  subst hc hd; exact h

/-! ## The rules -/

def Out.cfg (o : Out) (T : Tape) : Config := ⟨den o.1 T, den o.2.1 blank, o.2.2⟩

theorem ruleE_sound {r l : List Item} {o : Out} (h : ruleE r l = some o) (T : Tape) :
    Reach (cfgR (den l blank) (den r T)) (o.cfg T) := by
  unfold ruleE at h
  split at h
  · next d k r =>
    cases h
    refine Reach.of' (right_pow d (k + 1) (den l blank) (den r T)) rfl ?_
    simp only [Out.cfg, den_push, den]; rfl
  · split at h
    · cases h
    · next r1 e1 =>
      rw [strip1_spec e1]
      split at h
      · next d r2 e2 =>
        cases h
        rw [popD_spec e2]
        refine Reach.of' (even1 d _ _) rfl ?_
        simp only [Out.cfg, den_push, den]; rfl
      · split at h
        · cases h
        · next r2 e2 =>
          rw [strip1_spec e2, ← den_tok 8 r2]
          split at h
          · next a ka r3 e3 =>
            rw [e3]
            split at h
            · next hc =>
              cases h
              obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
              have ek : ka + 1 = 2 * ((ka + 1) / 2) + (ka + 1) % 2 := by omega
              have e4 : den (.run .D (a' + 2) (ka + 1) :: r3) T
                  = pw (Dt (a' + 2)) (2 * ((ka + 1) / 2)) (pw (Dt (a' + 2)) ((ka + 1) % 2) (den r3 T)) := by
                rw [← pw_add, ← ek]; rfl
              rw [e4]
              refine Reach.of' (pairs a' ((ka + 1) / 2) _ _) rfl ?_
              simp only [Out.cfg, den_push, den, Nat.add_sub_cancel]; rfl
            · split at h
              · cases h
              · next m r4 e4 =>
                have e5 : den (.run .D a (ka + 1) :: r3) T = Dt a (Dt m (den r4 T)) := by
                  rw [← popD_spec e4, den_push]; rfl
                rw [e5]
                split at h
                · cases h
                  refine Reach.of' (defect0 m _ _) rfl ?_
                  simp only [Out.cfg, den_push, den]; rfl
                · cases h
                  refine Reach.of' (defect1 m _ _) rfl ?_
                  simp only [Out.cfg, den_push, den]; rfl
                · next a' _ =>
                  cases h
                  refine Reach.of' (defect2 a' m _ _) rfl ?_
                  simp only [Out.cfg, den_push, den, den_mk, rep_ones]; rfl
          · split at h
            · cases h
            · next r4 e4 =>
              rw [stripN_spec e4, ← den_tok 8 r4]
              split at h
              · cases h
              · next d r5 e5 =>
                cases h
                rw [popD_spec e5]
                refine Reach.of' (paired d _ _) rfl ?_
                simp only [Out.cfg, den_push, den, den_mk]; rfl

theorem two_front (u : Nat) (T : Tape) : rep (u + 2) [true] T = cons true (cons true (rep u [true] T)) := rfl

theorem ruleB_sound {r l : List Item} {b u : Nat} {o : Out} (h : ruleB r b u l = some o) (T : Tape) :
    Reach (cfgL (rep b [true, false] (rep u [true] (den l blank))) (den r T)) (o.cfg T) := by
  unfold ruleB at h
  split at h
  · next b u =>
    cases h
    refine Reach.of' (left1 b _ _) rfl ?_
    simp only [Out.cfg, den_push, den, pw_U]; rfl
  · next b =>
    split at h
    · next l' e =>
      cases h
      rw [stripN_spec e]
      refine Reach.of' (finishP b _ _) rfl ?_
      simp only [Out.cfg, den_push, den]; rfl
    · cases h
  · next u =>
    split at h
    · next d r' e =>
      cases h
      rw [popD_spec e]
      refine Reach.of' (turnB d _ _) rfl ?_
      simp only [Out.cfg, den_push, den, den_mk]; rfl
    · split at h
      · cases h
      · next r1 e1 =>
        split at h
        · next d r' e =>
          cases h
          rw [strip1_spec e1, popD_spec e]
          refine Reach.of' (evenB d _ _) rfl ?_
          simp only [Out.cfg, den_push, den, den_mk]; rfl
        · cases h
  · split at h
    · next l' e =>
      cases h
      rw [stripN_spec e]
      refine Reach.of' (collB _ _) rfl ?_
      simp only [Out.cfg, den_push, den, den_tok, pw_U]; rfl
    · split at h
      · next w xs _ =>
        split at h
        · next a v e =>
          cases h
          have ew : app w (den xs blank) = rep (a + 1) [false, true] (app v (den xs blank)) := by
            have := takeW_spec [false, true] w.length w (den xs blank)
            rw [e] at this
            exact this
          refine Reach.of' (scanB (a + 1) (cons true (cons true (den r T))) (app v (den xs blank))) ?_ ?_
          · rw [← ew]; rfl
          · simp only [Out.cfg, den_push, den, pw_U]
            rw [rep_add (2 * (a + 1)) 2, two_ones]; rfl
        · cases h
      · cases h
  · cases h

theorem ruleC_sound {r l : List Item} {b u : Nat} {o : Out} (h : ruleC r b u l = some o) (T : Tape) :
    Reach (cfgJ (rep b [true, false] (rep u [true] (den l blank))) (den r T)) (o.cfg T) := by
  unfold ruleC at h
  split at h
  · next b u =>
    cases h
    refine Reach.of' (leftJ b _ _) rfl ?_
    simp only [Out.cfg, den_push, den, pw_U]; rfl
  · cases h

theorem retPL_spec {pn k : Nat} {r : List Item} {A : List (Nat × Nat)} {K : List Item} {k2 : Nat} {r' K' : List Item}
    (h : retPL pn k r A K = some (k2, r', K')) : k2 ≤ k ∧ pn = 3 * (pn / 3) + 1 ∧ (k2 = 0 → k = 0) ∧
      calls (k2 * (2 * (pn / 3) + 1)) (den r (fen A (den K blank))) (den r' (fen A (den K' blank))) := by
  unfold retPL at h
  split at h
  · next hp =>
    refine (fun x => ⟨x.1, by omega, x.2⟩) (?_ : _ ∧ _)
    dsimp only at h
    split at h
    · cases h
    · next x hx =>
      obtain ⟨hd, r1, K1⟩ := x
      split at h
      · next he =>
        cases h
        have h1 := callL_spec hx
        rw [show hd = k * (2 * (pn / 3) + 1) from he] at h1
        exact ⟨Nat.le_refl _, id, h1⟩
      · split at h
        · cases h
        · next hne =>
          split at h
          · cases h
          · next y hy =>
            obtain ⟨hd2, r2, K2⟩ := y
            split at h
            · next he =>
              cases h
              have h1 := callL_spec hy
              rw [show hd2 = _ from he] at h1
              have hle : hd ≤ k * (2 * (pn / 3) + 1) := callL_le hx
              exact ⟨Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hle), fun h0 => absurd h0 hne, h1⟩
            · cases h
  · cases h

theorem put_sound {n m : Node} {o : Option Out} (h : put n o = some m) {c : Config}
    (H : ∀ x, o = some x → Reach c (x.cfg n.tl)) : Reach c m.cfg := by
  cases o with
  | none => cases h
  | some x => cases h; exact H x rfl

theorem E_ones (k : Nat) : ∀ L R : Tape, Reach ⟨rep k [true] L, cons true R, .E⟩ ⟨L, rep k [true] (cons true R), .E⟩ := by
  induction k with
  | zero => intro L R; exact Reach.refl _
  | succ k ih =>
    intro L R
    have h1 : Reach ⟨rep (k + 1) [true] L, cons true R, .E⟩ ⟨rep k [true] L, cons true (cons true R), .E⟩ := ⟨1, rfl⟩
    refine h1.trans' (Reach.of' (ih L (cons true R)) rfl ?_)
    show _ = (⟨L, cons true (rep k [true] (cons true R)), .E⟩ : Config)
    rw [show cons true (rep k [true] (cons true R)) = rep k [true] (cons true (cons true R)) from
      rep_rotate k [true] [true] [true] rfl _]

theorem walkE_sound {n m : Node} (hq : n.q = .E) (h : walkE n = some m) : Reach n.cfg m.cfg := by
  unfold walkE at h
  simp only at h
  split at h
  · cases h
  · next hc =>
    cases h
    obtain ⟨u, hu⟩ : ∃ u, (onesI n.R).1 = u + 1 := ⟨(onesI n.R).1 - 1, by omega⟩
    refine Reach.of' (E_ones (onesI n.X).1 (den (onesI n.X).2 n.tl) (rep u [true] (den (onesI n.R).2 blank))) ?_ ?_
    · unfold Node.cfg
      rw [onesI_spec n.X, onesI_spec n.R, hu, hq]; rfl
    · simp only [Node.cfg, den_push, den, pw_U, hu, hq]
      rw [rep_add]; rfl

theorem cfg_E {n : Node} {l r : List Item} (hq : n.q = .E) (h1 : strip1 true n.R = some l)
    (h2 : stripN [false, true, false, false] n.X = some r) : n.cfg = cfgR (den l blank) (den (tok 8 r) n.tl) := by
  unfold Node.cfg
  rw [hq, strip1_spec h1, stripN_spec h2, den_tok]; rfl

theorem stepE_sound {n m : Node} (hq : n.q = .E) (h : stepE n = some m) : Reach n.cfg m.cfg := by
  unfold stepE at h
  split at h
  · next l r0 h1 h2 =>
    rw [cfg_E hq h1 h2]
    simp only at h
    split at h
    · next r' K' hc =>
      cases h
      have h3 := callL_spec hc
      cases h3 with
      | succ h4 h5 =>
        cases h5
        refine Reach.of' (h4 (den l blank)) rfl ?_
        simp only [Node.cfg, den_push, den]; rfl
    · exact put_sound h fun x hx => ruleE_sound hx _
  · exact walkE_sound hq h
  · split at h
    · next l k r h1 h2 =>
      cases h
      refine Reach.of' (z_pow k (den l blank) (den r n.tl)) ?_ ?_
      · unfold Node.cfg
        rw [hq, strip1_spec h1, h2]; rfl
      · simp only [Node.cfg, den_push, den, hq]; rfl
    · cases h

theorem u_split {hd u : Nat} (h : hd ≤ u / 3) (T : Tape) :
    rep u [true] T = rep hd [true, true, true] (rep (u - 3 * hd) [true] T) := by
  rw [← three_ones, ← rep_add]
  congr 1
  omega

theorem loopB_sound {n m : Node} {r l : List Item} {b u : Nat} (hq : n.q = .B) (h : loopB n r b u l = some m) :
    Reach (cfgL (rep b [true, false] (rep u [true] (den l blank))) (den r n.tl)) m.cfg := by
  unfold loopB at h
  split at h
  · next hb =>
    split at h
    · next hd r' K' hc =>
      split at h
      · next hle =>
        cases h
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rw [u_split hle]
        refine Reach.of' (loopL (callL_spec hc) _ b) rfl ?_
        simp only [Node.cfg, den_push, den, den_mk, hq]; rfl
      · cases h
    · cases h
  · cases h

theorem loopC_sound {n m : Node} {r l : List Item} {b u : Nat} (h : loopC n r b u l = some m) :
    Reach (cfgJ (rep b [true, false] (rep u [true] (den l blank))) (den r n.tl)) m.cfg := by
  unfold loopC at h
  split at h
  · split at h
    · next hd r' K' hc =>
      split at h
      · next hle =>
        cases h
        obtain ⟨hd, rfl⟩ : ∃ b', hd = b' + 1 := ⟨hd - 1, by omega⟩
        rw [u_split hle.2]
        refine Reach.of' (loopJ (callL_spec hc) _ b) rfl ?_
        simp only [Node.cfg, den_push, den, den_mk]; rfl
      · cases h
    · cases h
  · cases h

theorem stepB_sound {n m : Node} (hq : n.q = .B) (h : stepB n = some m) : Reach n.cfg m.cfg := by
  unfold stepB at h
  split at h
  · cases h
  · next r0 h0 =>
    have e0 : n.cfg = cfgL (den n.R blank) (den (tok 8 r0) n.tl) := by
      unfold Node.cfg
      rw [hq, stripN_spec h0, den_tok]; rfl
    rw [e0]
    simp only at h
    split at h
    · next d k l hR =>
      cases h
      rw [hR]
      refine Reach.of' (left_pow d (k + 1) (den l blank) _) rfl ?_
      simp only [Node.cfg, den_push, den, hq]; rfl
    · split at h
      · next pn k l k2 r' K' hp =>
        cases h
        split at hp
        · next pn k l hR =>
          split at hp
          · next y hy =>
            cases hp
            obtain ⟨h1, h2, h3, h4⟩ := retPL_spec hy
            rw [hR]
            obtain ⟨j, rfl⟩ : ∃ j, k2 = j + 1 := ⟨k2 - 1, by omega⟩
            have ek : k + 1 = (j + 1) + (k + 1 - (j + 1)) := by omega
            have e1 : den (.run .P pn (k + 1) :: l) blank
                = pw (PLt (3 * (pn / 3) + 1)) (j + 1) (pw (PLt pn) (k + 1 - (j + 1)) (den l blank)) := by
              rw [← h2, ← pw_add, ← ek]; rfl
            rw [e1]
            refine Reach.of' (returnsP_L j (pn / 3) h4 _) rfl ?_
            have e5 : pn + 5 = 3 * (pn / 3) + 6 := by omega
            have e4 : pn + 4 = 3 * (pn / 3) + 5 := by omega
            simp only [Node.cfg, den_push, den, e5, e4, Nat.add_sub_cancel]; rfl
          · cases hp
        · cases hp
      · split at h
        · next m' hl =>
          cases h
          rw [front_spec n.R]
          exact loopB_sound hq hl
        · rw [front_spec n.R]
          exact put_sound h fun x hx => ruleB_sound hx _

theorem C_tens (k : Nat) : ∀ L R : Tape, Reach ⟨L, rep k [true, false] R, .C⟩ ⟨rep k [true, true] L, R, .C⟩ := by
  induction k with
  | zero => intro L R; exact Reach.refl _
  | succ k ih =>
    intro L R
    have h1 : Reach ⟨L, rep (k + 1) [true, false] R, .C⟩ ⟨cons true (cons true L), rep k [true, false] R, .C⟩ := ⟨2, rfl⟩
    refine h1.trans' (Reach.of' (ih _ R) rfl ?_)
    rw [show cons true (cons true L) = app [true, true] L from rfl, rep_app_comm]

theorem walkC_sound {n m : Node} (hq : n.q = .C) (h : walkC n = some m) : Reach n.cfg m.cfg := by
  unfold walkC at h
  simp only at h
  split at h
  · cases h
  · cases h
    refine Reach.of' (C_tens (tens n.R).1 (den n.X n.tl) (den (tens n.R).2 blank)) ?_ ?_
    · unfold Node.cfg
      rw [tens_spec n.R, hq]
    · simp only [Node.cfg, den_push, den, pw_U, two_ones, hq]; rfl

theorem stepC_sound {n m : Node} (hq : n.q = .C) (h : stepC n = some m) : Reach n.cfg m.cfg := by
  unfold stepC at h
  split at h
  · exact walkC_sound hq h
  · next r0 h0 =>
    have e0 : n.cfg = cfgJ (den n.R blank) (den (tok 8 r0) n.tl) := by
      unfold Node.cfg
      rw [hq, stripN_spec h0, den_tok]; rfl
    rw [e0]
    simp only at h
    split at h
    · next d k l hR =>
      cases h
      rw [hR]
      refine Reach.of' (zj_pow k (den l blank) _) rfl ?_
      simp only [Node.cfg, den_push, den, hq]; rfl
    · split at h
      · next pn k l k2 r' K' hp =>
        cases h
        split at hp
        · next pn k l hR =>
          split at hp
          · next y hy =>
            cases hp
            obtain ⟨h1, h2, h3, h4⟩ := retPL_spec hy
            rw [hR]
            have ek : k + 1 = k2 + (k + 1 - k2) := by omega
            have e1 : den (.run .P pn (k + 1) :: l) blank
                = pw (PLt (3 * (pn / 3) + 1)) k2 (pw (PLt pn) (k + 1 - k2) (den l blank)) := by
              rw [← h2, ← pw_add, ← ek]; rfl
            rw [e1]
            refine Reach.of' (returnsP_J k2 (pn / 3) h4 _) rfl ?_
            have e5 : pn + 5 = 3 * (pn / 3) + 6 := by omega
            simp only [Node.cfg, den_push, den, e5]; rfl
          · cases hp
        · cases hp
      · split at h
        · next m' hl =>
          cases h
          rw [front_spec n.R]
          exact loopC_sound hl
        · rw [front_spec n.R]
          exact put_sound h fun x hx => ruleC_sound hx _

theorem den_open1 (xs : List Item) (T : Tape) : den (open1 xs) T = den xs T := by
  unfold open1
  split
  · next n k xs =>
    simp only [den_push, den, pw_U]
    rw [rep_ones]; rfl
  · next n k xs =>
    rw [den_T]
    simp only [den_push, den]; rfl
  · next n k xs =>
    rw [den_T, den_U]
    simp only [den_push, den]
    exact (P_front n _).symm
  · simp only [den_push, den]; rfl
  · rfl

theorem popX_spec {n : Node} {a : Bool} {X : List Item} (h : popX n = some (a, X)) :
    den n.X n.tl = cons a (den X n.tl) := by
  unfold popX at h
  split at h
  · next ys h1 =>
    cases h
    rw [← den_open1, strip1_spec h1]
  · next ys h1 =>
    cases h
    rw [strip1_spec h1]
  · split at h
    · next hX hA hK =>
      cases h
      simp only [Node.tl, hX, hA, hK, den, fen]
      exact cons_false_blank.symm
    · cases h

theorem raw_sound {n m : Node} (h : raw n = some m) : Reach n.cfg m.cfg := by
  unfold raw at h
  simp only at h
  split at h
  · cases h
  · next b R' hp =>
    have hR : den n.R blank = cons b (den R' blank) := by
      rw [← den_open1]
      split at hp
      · next ys h1 => cases hp; exact strip1_spec h1 _
      · next ys h1 => cases hp; exact strip1_spec h1 _
      · split at hp
        · next h1 => cases hp; rw [h1]; exact cons_false_blank.symm
        · cases hp
    split at h
    · cases h
    · next w s ht =>
      cases h
      refine ⟨1, ?_⟩
      simp only [TM.steps, TM.step, Node.cfg, hR, cons_zero, ht, den_push, den, tail_cons]; rfl
    · next w s ht =>
      split at h
      · cases h
      · next a X' hX =>
        cases h
        refine ⟨1, ?_⟩
        have hX' := popX_spec hX
        simp only [TM.steps, TM.step, Node.cfg, hR, cons_zero, ht, den_push, den, tail_cons, hX']; rfl

theorem step_sound {n m : Node} (h : step n = some m) : Reach n.cfg m.cfg := by
  rw [← fix_cfg n]
  unfold step at h
  simp only at h
  split at h
  · next m' hm =>
    cases h
    unfold rules at hm
    split at hm
    · next hq => exact stepE_sound hq hm
    · next hq => exact stepB_sound hq hm
    · next hq => exact stepC_sound hq hm
    · cases hm
  · exact raw_sound h

/-- **Every node of a run stands for a configuration the machine reaches.** -/
theorem run_sound : ∀ (k : Nat) {n m : Node}, run k n = some m → Reach n.cfg m.cfg
  | 0, n, m, h => by cases h; exact Reach.refl _
  | k + 1, n, m, h => by
    unfold run at h
    split at h
    · cases h
    · next n' e => exact (step_sound e).trans' (run_sound k h)

end H164391.Fast
