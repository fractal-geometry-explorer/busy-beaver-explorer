import TM.Dialogue
import Std.Data.HashMap

/-!
# Finding the dialogues of a half tape

An unproved program that proposes the steps which `chain` (`TM.Dialogue`) then checks, so a mistake here can only make a
check fail.  It works through the blocks from the border on.  What a block enters behind itself is known, but the answers
are not, so they are guessed from what happened before in the same place of a block with the same last six visits
(`S.pred`).  The next block finds out whether a guess was right.  If not, the answer is put right in the list of the block
before (`mend`), and that block is run again from its known answers.  Copies of a word that bring the block back to the same
cells are taken all at once.  `half` proposes and checks; `half_sound` is the only theorem about it.
-/

namespace TM.Dlg

variable {Q : Type} [DecidableEq Q] [Inhabited Q]

/-- What happens to a block of `M` cells (a number, cell 0 the lowest bit) until the head leaves it. -/
inductive Ev (Q : Type) where
  | left (b : Nat) (q : Q)
  | right (b : Nat) (q : Q)
  | halt
  deriving Inhabited, DecidableEq

structure Env (Q : Type) where
  δ : Q → Bool → Option (Bool × Dir × Q)
  all : Array Q
  ix : Q → Nat
  M : Nat
  ent : Array (Ev Q)
  bck : Array (Ev Q)
  cho : Array (Option Q)

partial def inside (δ : Q → Bool → Option (Bool × Dir × Q)) (M : Nat) (b x : Nat) (q : Q) (f : Nat) : Ev Q :=
  if f = 0 then .halt else
  match δ q (b.testBit x) with
  | none => .halt
  | some (w, d, q') =>
    let b' := if w == b.testBit x then b else b ^^^ (1 <<< x)
    match d with
    | .R => if x + 1 = M then .right b' q' else inside δ M b' (x + 1) q' (f - 1)
    | .L => if x = 0 then .left b' q' else inside δ M b' (x - 1) q' (f - 1)

def mkEnv (δ : Q → Bool → Option (Bool × Dir × Q)) (all : Array Q) (ix : Q → Nat) (M : Nat) : Env Q := Id.run do
  let mut e := #[]
  let mut b := #[]
  let mut c := #[]
  for i in [0:1 <<< M] do
    for q in all do
      e := e.push (inside δ M i 0 q 2000)
      b := b.push (inside δ M i (M - 1) q 2000)
    for q in all do
      let mut r := none
      for a in all do
        if r.isNone && b[i * all.size + ix a]! = .right i q then r := some a
      c := c.push r
  return ⟨δ, all, ix, M, e, b, c⟩

structure Rd (Q : Type) where
  cur : List (Letter Q)
  runs : Runs Q

partial def Rd.next? (r : Rd Q) : Option (Letter Q × Rd Q) :=
  match r.cur with
  | x :: c => some (x, ⟨c, r.runs⟩)
  | [] => match r.runs with
    | [] => none
    | (w, n) :: s => if n = 0 then Rd.next? ⟨[], s⟩ else Rd.next? ⟨w, (w, n - 1) :: s⟩

partial def Rd.tidy (r : Rd Q) : Rd Q :=
  match r.cur, r.runs with
  | [], (_, 0) :: s => Rd.tidy ⟨[], s⟩
  | _, _ => r

/-- `g` copies of the front word of the input give `v`, `m` times; the block becomes `b`. -/
structure Piece (Q : Type) where
  g : Nat
  v : List (Letter Q)
  m : Nat
  b : Nat
  deriving Inhabited

structure Lev (Q : Type) where
  out : Runs Q := []
  ps : List (Piece Q) := []
  b : Nat := 0
  halt : Bool := false
  stop : Option Nat := none
  deriving Inhabited

structure S (Q : Type) where
  pred : Std.HashMap UInt64 Q
  dflt : Array Q
  lev : Array (Lev Q)
  runs : Nat := 0
  cap : Nat := 1000000000

inductive Out (Q : Type) where
  | ok (l : Lev Q)
  | stop (q : Nat) (r : Q) (out : Runs Q)
  deriving Inhabited

structure Seen (Q : Type) where
  b : Nat
  h : UInt64
  sr : Nat
  sc : Nat
  n : Nat
  src : Nat
  len : Nat

abbrev FM (Q : Type) (α : Type) := StateM (S Q) α

@[inline] def key (e : Env Q) (b : Nat) (q : Q) (h : UInt64) : UInt64 :=
  (h * 0x9E3779B97F4A7C15) ^^^ (((b * 8 + e.ix q).toUInt64 + 1) * 0xC2B2AE3D27D4EB4F)

def histMask : UInt64 := ((1 : UInt64) <<< (36 : UInt64)) - 1

/-- One letter: from an event on, until the head is out on the left for good. -/
partial def visitEv (e : Env Q) (x : Letter Q) (ev : Ev Q) (rd : Rd Q) (h : UInt64) (seg : List (Letter Q)) (len f : Nat) :
    FM Q (Option (Nat × Q) × Rd Q × UInt64 × List (Letter Q) × Nat) := do
  if f = 0 then return (none, rd, h, seg, len)
  match ev with
  | .halt => return (none, rd, h, seg, len)
  | .left b r =>
    if x.a = some r then visitEv e x e.ent[b * e.all.size + e.ix x.q]! rd h seg len (f - 1)
    else return (some (b, r), rd, h, seg, len)
  | .right b q =>
    let k := key e b q h
    let a := e.cho[b * e.all.size + e.ix q]!
    let mut rd := rd
    let mut r := default
    match rd.next? with
    | some (y, rd') =>
      r := y.r
      rd := rd'.tidy
      if rd.cur.isEmpty && rd.runs.isEmpty then
        modify fun s => { s with pred := s.pred.insert k r, dflt := s.dflt.set! (e.ix q + if a.isSome then 6 else 0) r }
    | none =>
      let s ← get
      r := match s.pred[k]? with
        | some r => r
        | none =>
          let r := s.dflt[e.ix q + if a.isSome then 6 else 0]!
          if a = some r then (e.all.find? (fun p => some p ≠ a)).get! else r
    if a = some r then return (none, rd, h, seg, len)
    let h' := ((h <<< 6) ||| (e.ix q * 8 + e.ix r).toUInt64) &&& histMask
    visitEv e x e.bck[b * e.all.size + e.ix r]! rd h' (⟨q, a, r⟩ :: seg) (len + 1) (f - 1)

def srcRem (r : Rd Q) : Nat := match r.runs with | [] => 0 | (_, n) :: _ => n

def total (I : Runs Q) : Nat := I.foldl (fun s p => s + p.1.length * p.2) 0

/-- One copy of the word `w`. -/
partial def copy (e : Env Q) (w : List (Letter Q)) (i : Nat) (b : Nat) (rd : Rd Q) (h : UInt64) (seg : List (Letter Q))
    (len : Nat) : FM Q (Option (Nat × Q) × Option Nat × Rd Q × UInt64 × List (Letter Q) × Nat) := do
  match w with
  | [] => return (none, some b, rd, h, seg, len)
  | x :: w' =>
    let (r, rd, h, seg, len) ← visitEv e x e.ent[b * e.all.size + e.ix x.q]! rd h seg len 400
    match r with
    | none => return (none, none, rd, h, seg, len)
    | some (b', r) =>
      if r = x.r then copy e w' (i + 1) b' rd h seg len
      else return (some (i, r), none, rd, h, seg, len)

/-- The block `b` with the input runs `I`; the answers from behind come from `rd`, then from the predictions. -/
partial def gen (e : Env Q) (b : Nat) (I : Runs Q) (rd : Rd Q) (h : UInt64) (seen : List (Seen Q)) (seg : List (Letter Q))
    (len ops : Nat) (out : Runs Q) (ps : List (Piece Q)) : FM Q (Out Q) := do
  match I with
  | [] => return .ok ⟨out.reverse, ps.reverse, b, false, none⟩
  | (w, n) :: I' =>
    if n = 0 then gen e b I' rd h [] [] 0 ops out ps else
    let on := !(rd.cur.isEmpty && rd.runs.isEmpty)
    let sr := if on then rd.runs.length + 1 else 0
    let sc := rd.cur.length
    let rem := srcRem rd
    match seen.find? (fun s => s.b = b && s.h = h && s.sr = sr && s.sc = sc) with
    | some s =>
      let g := s.n - n
      let used := s.src - rem
      let m := if on && used > 0 then min (n / g) (rem / used) else n / g
      if m > 0 then
        let v := (seg.take (len - s.len)).reverse
        let rd := if on && used > 0 then
          match rd.runs with
          | [] => rd
          | (sw, sn) :: t => Rd.tidy ⟨rd.cur, (sw, sn - m * used) :: t⟩ else rd
        return ← gen e b ((w, n - g * m) :: I') rd h [] [] 0 (ops + g * m * w.length) (push 1000 out v m) (⟨g, v, m, b⟩ :: ps)
    | none => pure ()
    let (st, b', rd, h', seg', len') ← copy e w 0 b rd h seg len
    let v := (seg'.take (len' - len)).reverse
    match st with
    | some (i, r) => return .stop (ops + i) r (push 1000 out v 1).reverse
    | none =>
      match b' with
      | none => return .ok ⟨(push 1000 out v 1).reverse, ps.reverse, b, true, none⟩
      | some b' =>
        gen e b' ((w, n - 1) :: I') rd h' (⟨b, h, sr, sc, n, rem, len⟩ :: seen) seg' len' (ops + w.length) (push 1000 out v 1)
          (⟨1, v, 1, b'⟩ :: ps)

/-- The first `q` letters, and the next one. -/
partial def cutRuns (I : Runs Q) (q : Nat) (acc : Runs Q) : Runs Q × Option (Letter Q) :=
  match I with
  | [] => (acc.reverse, none)
  | (w, n) :: I' =>
    let L := w.length
    if q ≥ L * n then cutRuns I' (q - L * n) ((w, n) :: acc)
    else
      let k := q / L
      let r := q % L
      let acc := if k > 0 then (w, k) :: acc else acc
      let acc := if r > 0 then (w.take r, 1) :: acc else acc
      (acc.reverse, w[r]?)

mutual
partial def adv (e : Env Q) (T : Array Nat) (I0 : Runs Q) (i : Nat) (src : Runs Q) : FM Q Bool := do
  let s0 ← get
  if s0.runs > s0.cap then return false
  let I := if i = 0 then I0 else s0.lev[i - 1]!.out
  modify fun s => { s with runs := s.runs + 1 }
  match ← gen e (T.getD i 0) I (Rd.tidy ⟨[], src⟩) 0 [] [] 0 0 [] [] with
  | .ok l => modify fun s => { s with lev := s.lev.set! i l }; return true
  | .stop q r out =>
    if i = 0 then
      modify fun s => { s with lev := s.lev.set! i ⟨out, [], 0, false, some q⟩ }
      return true
    if !(← mend e T I0 (i - 1) q r) then return false
    adv e T I0 i out
partial def mend (e : Env Q) (T : Array Nat) (I0 : Runs Q) (i q : Nat) (r : Q) : FM Q Bool := do
  match cutRuns (← get).lev[i]!.out q [] with
  | (p, some y) => adv e T I0 i (p ++ [([⟨y.q, y.a, r⟩], 1)])
  | _ => return false
end

partial def findFrom (e : Env Q) (T : Array Nat) (I0 : Runs Q) (i : Nat) : FM Q Bool := do
  modify fun s => { s with lev := s.lev.push {} }
  if !(← adv e T I0 i []) then return false
  if (← get).lev[i]!.out.isEmpty then
    return !(← get).lev.any (·.halt)
  findFrom e T I0 (i + 1)

/-- The steps for each block of a dialogue through a tape, as a proposal, and what was learnt. -/
def propose (e : Env Q) (T : Array Nat) (I0 : Runs Q) (s : S Q) : List (List (Step Q)) × S Q :=
  let (_, s) := (findFrom e T I0 0).run { s with lev := #[], runs := 0 }
  (s.lev.toList.map fun l => l.ps.map fun p => ⟨p.g, p.v, p.m⟩, { s with lev := #[] })

/-- The first letter of the dialogue that the tape answers differently, if any; `0` after a halt. -/
def misses (e : Env Q) (I : Runs Q) (w : List Bool) (s : S Q) (cap : Nat) : Option (Option Nat) × S Q :=
  let w := w ++ List.replicate (e.M - w.length % e.M) false
  let T := (cut e.M w.length w).map (fun b => b.foldr (fun c n => 2 * n + c.toNat) 0)
  let (_, s) := (findFrom e T.toArray I 0).run { s with lev := #[], runs := 0, cap }
  let r := if s.runs > cap then none else some (if s.lev.any (·.halt) then some 0 else s.lev[0]!.stop)
  (r, { s with lev := #[], cap := 1000000000 })

/-- The cells of a block as a number, the first one lowest. -/
def num (b : List Bool) : Nat := b.foldr (fun c n => 2 * n + c.toNat) 0

/-- The half tape `w` after the dialogue `I`, last cell first, and the size of the largest number of repetitions. -/
def half (e : Env Q) (I : Runs Q) (w : List Bool) (s : S Q) : Option (List Bool × Nat) × S Q :=
  let w := w ++ List.replicate (e.M - w.length % e.M) false
  let T := cut e.M w.length w
  let (P, s) := propose e (T.map num).toArray I s
  (chain e.δ (List.replicate e.M false) P T I [] 0, s)


theorem half_sound (e : Env Q) (I : Runs Q) (w : List Bool) (s : S Q) (r : List Bool) (M : Nat)
    (h : (half e I w s).1 = some (r, M)) :
    ∃ c, 2 ^ M ≤ c + 1 ∧ Side e.δ (den I) c (app w blank) (app r.reverse blank) := by
  obtain ⟨c, w', h1, h2, _, h4⟩ := chain_sound e.δ _ _ _ _ _ _ _ _ h
  rw [flat_cut, ← app_app, app_blank] at h1
  rw [List.append_nil] at h2
  exact ⟨c, h4 c (Nat.le_refl _) (by simp), by rw [h2, List.reverse_reverse]; exact h1⟩

end TM.Dlg
