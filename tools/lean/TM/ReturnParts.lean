import TM.ReturnStart
import Lean.Elab.Command

/-!
# A long run in parts

The word after a given number of returns can be several hundred megabytes long.  `state S "file"` reads such a word
from a file and adds it to the environment as two number literals (`S.head`, `S.data`) and `S : Word`, their decoding.
Nothing is claimed about it: a part of the run is the theorem `part f m S S' = true` (by `native_decide`), that `m`
returns turn the word `S` into the word `S'`.  The files are written by a program that uses `writeState`.
-/

namespace TM.ReturnWalk

open TM St

/-! ## Decoding -/

/-- The digits `lo .. hi-1` of `h` in base `2^20`, in front of `acc`, by halves. -/
def digits : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | f + 1, n, h, acc =>
    if n ≤ 1 then (if n == 0 then acc else h :: acc) else
    let m := n / 2
    let hi := h >>> (20 * m)
    digits f m (h - hi <<< (20 * m)) (digits f (n - m) hi acc)

/-- Token kind `0,1,2,3` (`w0`, `w1`, `x`, `d`) with its number. -/
def token (k n : Nat) (t : Word) : Word :=
  if k == 0 then .w0 t else if k == 1 then .w1 t else if k == 2 then .x n t else .d n t

/-- Tokens `lo .. hi-1`; `pos i` is the first bit of token `i`, `ks` the kinds. -/
def tokens (ks pos : Array Nat) : Nat → Nat → Nat → Nat → Word → Word
  | 0, _, _, _, acc => acc
  | f + 1, lo, hi, data, acc =>
    if hi ≤ lo + 1 then (if hi ≤ lo then acc else token (ks.getD lo 0) data acc) else
    let mid := (lo + hi) / 2
    let s := pos.getD mid 0 - pos.getD lo 0
    let up := data >>> s
    tokens ks pos f lo mid (data - up <<< s) (tokens ks pos f mid hi up acc)

/-- `n` tokens; `head`: 20 bits for each, 4 times the bit length of its number plus its kind; `data`: the numbers. -/
def decode (n head data : Nat) : Word :=
  let hs := digits 64 n head []
  let ks := (hs.map (· % 4)).toArray
  let pos := hs.foldl (fun (a : Array Nat × Nat) h => let p := a.2 + h / 4; (a.1.push p, p)) (#[0], 0)
  tokens ks pos.1 64 0 n data .nil

/-! ## Parts -/

/-- Equality test in constant stack space. -/
def same : Word → Word → Bool
  | .nil, .nil => true
  | .w0 s, .w0 t => same s t
  | .w1 s, .w1 t => same s t
  | .x m s, .x n t => if Nat.beq m n then same s t else false
  | .d m s, .d n t => if Nat.beq m n then same s t else false
  | _, _ => false
theorem same_ok : ∀ {s t : Word}, same s t = true → s = t
  | .nil, t, h => by cases t <;> simp_all [same]
  | .w0 s, t, h => by cases t <;> simp_all [same]; exact same_ok h
  | .w1 s, t, h => by cases t <;> simp_all [same]; exact same_ok h
  | .x m s, t, h => by cases t <;> simp_all [same]; exact same_ok h.2
  | .d m s, t, h => by cases t <;> simp_all [same]; exact same_ok h.2

/-- `m` returns turn `a` into `b`. -/
def part (f m : Nat) (a b : Word) : Bool := match run f m a with
  | some t => same t b
  | none => false

theorem After.part {s n a m b f} (h : After s n a) (k : part f m a b = true) : After s (n + m) b := by
  unfold ReturnWalk.part at k
  split at k
  · rename_i t ht; rw [← same_ok k]; exact h.step ht
  · cases k

/-- From `10^a` to `10^b` returns. -/
theorem After.upto {s a b A B f} (hab : a ≤ b) (h : After s (10 ^ a) A) (k : ReturnWalk.part f (10 ^ b - 10 ^ a) A B = true) :
    After s (10 ^ b) B := by
  have := h.part k
  rwa [Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) hab)] at this

/-- The last part: `m` returns, then the halt. -/
theorem halts_of_parts {s n a m f} (h : After s n a) (k : check f m a = true) :
    Halts tm (RH A (xs 2 (cons false blank)) (s.den blank)) := by
  unfold check at k
  split at k
  · rename_i t ht; exact halts_of_after (h.step ht) (by simpa using k)
  · cases k

/-! ## Files

A sequence of tokens `0`, `1`, `X n`, `D n` and a dot; a number is its length in bytes (4 bytes) and its bytes, the
highest first (GMP's `mpz_out_raw`).  Before the tokens there are two numbers: the count of returns, and an unused one. -/

def natOfBytes (b : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, lo, hi =>
    if hi ≤ lo + 6 then (List.range (hi - lo)).foldl (fun a i => a * 256 + (b.get! (lo + i)).toNat) 0 else
    let mid := (lo + hi) / 2
    (natOfBytes b f lo mid) <<< (8 * (hi - mid)) + natOfBytes b f mid hi

def readNat (b : ByteArray) (p : Nat) : Nat × Nat :=
  let len := natOfBytes b 64 p (p + 4)
  (natOfBytes b 64 (p + 4) (p + 4 + len), p + 4 + len)

/-- The tokens of a file, the last one first. -/
partial def readTokens (b : ByteArray) (p : Nat) (acc : Array (Nat × Nat)) : Except String (Array (Nat × Nat)) :=
  if p ≥ b.size then .error "no end mark" else
  let c := (b.get! p).toNat
  if c == '.'.toNat then .ok acc
  else if c == '0'.toNat then readTokens b (p + 1) (acc.push (0, 0))
  else if c == '1'.toNat then readTokens b (p + 1) (acc.push (1, 0))
  else if c == 'X'.toNat || c == 'D'.toNat then
    let (n, q) := readNat b (p + 1)
    readTokens b q (acc.push (if c == 'X'.toNat then 2 else 3, n))
  else .error s!"unknown token at {p}"

/-- Count of returns and tokens. -/
def readState (file : System.FilePath) : IO (Nat × Array (Nat × Nat)) := do
  let b ← IO.FS.readBinFile file
  let (n, p) := readNat b 0
  let (_, p) := readNat b p
  let ts ← IO.ofExcept (readTokens b p #[])
  return (n, ts)

def wordOf (ts : Array (Nat × Nat)) : Word := ts.foldr (fun (k, n) t => token k n t) .nil

def pushNat (b : ByteArray) (n : Nat) : ByteArray :=
  let len := if n == 0 then 0 else n.log2 / 8 + 1
  let rec go : Nat → Nat → Nat → ByteArray → ByteArray
    | 0, _, _, b => b
    | f + 1, len, n, b =>
      if len ≤ 6 then (List.range len).foldl (fun b i => b.push (n >>> (8 * (len - 1 - i))).toUInt8) b else
      let lo := len / 2
      let up := n >>> (8 * lo)
      go f lo (n - up <<< (8 * lo)) (go f (len - lo) up b)
  go 64 len n (go 1 4 len b)

partial def pushWord (b : ByteArray) : Word → ByteArray
  | .nil => b.push '.'.toNat.toUInt8
  | .w0 t => pushWord (b.push '0'.toNat.toUInt8) t
  | .w1 t => pushWord (b.push '1'.toNat.toUInt8) t
  | .x n t => pushWord (pushNat (b.push 'X'.toNat.toUInt8) n) t
  | .d n t => pushWord (pushNat (b.push 'D'.toNat.toUInt8) n) t

def writeState (file : System.FilePath) (n : Nat) (w : Word) : IO Unit := do
  let tmp := file.addExtension "tmp"
  IO.FS.writeBinFile tmp (pushWord (pushNat (pushNat .empty n) 0) w)
  IO.FS.rename tmp file

/-- Concatenates numbers of given bit lengths, the first one lowest, by halves. -/
def join (a : Array (Nat × Nat)) : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0, 0)
  | f + 1, lo, hi =>
    if hi ≤ lo then (0, 0) else if hi == lo + 1 then a[lo]! else
    let mid := (lo + hi) / 2
    let (l, n) := join a f lo mid
    let (r, m) := join a f mid hi
    (l + r, n + m <<< l)

def bits (n : Nat) : Nat := if n == 0 then 0 else n.log2 + 1

/-- `n`, `head`, `data` for `decode`. -/
def encode (ts : Array (Nat × Nat)) : Nat × Nat × Nat :=
  let head := join (ts.map fun (k, n) => (20, 4 * bits n + k)) 64 0 ts.size
  let data := join (ts.map fun (_, n) => (bits n, n)) 64 0 ts.size
  (ts.size, head.2, data.2)

open Lean Elab Command in
/-- `state S "file"`: the word in the file as `S : Word`; nothing is claimed about it. -/
elab "state " id:ident file:str : command => do
  let (_, ts) ← readState file.getString
  let (n, head, data) := encode ts
  let ns ← getCurrNamespace
  let add (nm : Name) (v : Nat) : CommandElabM Unit := liftCoreM do
    addAndCompile (.defnDecl (mkDefinitionValEx nm [] (mkConst ``Nat) (mkRawNatLit v) .opaque .safe [nm]))
  let h := id.getId ++ `head
  let d := id.getId ++ `data
  add (ns ++ h) head
  add (ns ++ d) data
  elabCommand (← `(def $id : Word := decode $(Syntax.mkNatLit n) $(mkIdent h) $(mkIdent d)))

end TM.ReturnWalk
