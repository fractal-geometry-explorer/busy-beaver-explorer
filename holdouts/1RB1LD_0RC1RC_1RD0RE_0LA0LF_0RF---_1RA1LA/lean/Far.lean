import RealRun
import TM.MixedWalk

/-!
# The real run of 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA, many rounds at once

A round (`Round.lean`) reads the length `n` modulo 8 and the last blocks of the zone, and `n mod 4` is known from the round before.  So with
`n = 4 m + c` a round reads one binary digit of `m`:  `2 q + b ↦ 3 q + a`.  That is a walk of `TM/MixedWalk.lean` with the zone, `c` and a table
of the rounds met so far (`Tab`) as its state.  Each entry of the table is a round with its proof (`Rule`); how it is found needs no proof.
-/

set_option autoImplicit false

namespace H179721
namespace Rd

open TM TM.MixedWalk

/-- A proved round on the top blocks `pre` with `n = r mod 8`, computed with `8 j` more units. -/
structure Entry where
  pre : List Nat
  bot : Bool
  r : Nat
  j : Nat
  u : List Nat
  a : Nat
  ok : (round bot pre (r + 8 * j)).val = .inr (u, a)

/-- An array in pieces of `256`, so that a change copies little when the old one is still in use. -/
abbrev Pieces (α : Type) := Array (Array α)

def Pieces.get? {α : Type} (K : Pieces α) (i : Nat) : Option α := match K[i / 256]? with
  | some B => B[i % 256]?
  | none => none

def Pieces.set {α : Type} (K : Pieces α) (i : Nat) (a : α) : Pieces α := K.modify (i / 256) fun B => B.setIfInBounds (i % 256) a

def Pieces.push {α : Type} (K : Pieces α) (i : Nat) (a : α) : Pieces α :=
  if i % 256 = 0 then Array.push K ((Array.emptyWithCapacity 256).push a) else K.modify (i / 256) fun B => B.push a

/-- The rounds met so far, and a tree to find them: `kid[16 v + x]` is `0`, `2 w` for the node `w`, or `2 i + 1` for the entry `i`. -/
structure Tab where
  kid : Pieces Nat
  nodes : Nat
  ent : Pieces Entry
  size : Nat

def Tab.empty : Tab := ⟨#[Array.replicate 256 0], 8, #[], 0⟩

def Tab.at (T : Tab) (i : Nat) : Nat := (Pieces.get? T.kid i).getD 0

/-- The digits of a block below 14; 14 stands for "14 more", 15 for the end of the zone. -/
def digits : Nat → Nat → List Nat → List Nat
  | 0, x, t => x :: t
  | f + 1, x, t => if x < 14 then x :: t else 14 :: digits f (x - 14) t

def digitsAll (bot : Bool) (ws : List Nat) : List Nat := ws.foldr (fun x t => digits x x t) (if bot then [15] else [])

/-- One block on the way down the tree: `0`, `2 w` or `2 i + 1`. -/
def Tab.block (T : Tab) : Nat → Nat → Nat → Nat
  | 0, v, x => T.at (16 * v + x)
  | f + 1, v, x => if x < 14 then T.at (16 * v + x) else
    let e := T.at (16 * v + 14)
    if e % 2 = 1 ∨ e = 0 then e else T.block f (e / 2) (x - 14)

def Tab.find (T : Tab) : Nat → List Nat → Nat
  | v, [] => T.at (16 * v + 15)
  | v, x :: t =>
    let e := T.block x v x
    if e % 2 = 1 ∨ e = 0 then e else T.find (e / 2) t

def Tab.insert (T : Tab) (E : Entry) : Tab :=
  let e := 2 * T.size + 1
  let rec go : List Nat → Nat → Pieces Nat → Nat → Pieces Nat × Nat
    | [], _, K, n => (K, n)
    | [x], v, K, n => (Pieces.set K (16 * v + x) e, n)
    | x :: t, v, K, n =>
      let w := (Pieces.get? K (16 * v + x)).getD 0
      if w = 0 then
        go t n (Pieces.set (if n % 16 = 0 then Array.push K (Array.replicate 256 0) else K) (16 * v + x) (2 * n)) (n + 1)
      else go t (w / 2) K n
  let (K, n) := go (digitsAll E.bot E.pre) E.r T.kid T.nodes
  ⟨K, n, Pieces.push T.ent T.size E, T.size + 1⟩

def tryRound (z : List Nat) (r : Nat) (bot : Bool) (k d : Nat) : Option Entry :=
  let pre := z.take k
  let j := (cells pre).length / d
  match h : (round bot pre (r + 8 * j)).val with
  | .inr (u, a) => some ⟨pre, bot, r, j, u, a, h⟩
  | .inl _ => none

/-! How many blocks a round reads is found by running it cell by cell on a short body.  Nothing about this is proved: `tryRound` proves the round. -/

/-- The cells of the blocks `z` (the nearest first) from left to right after `lo` blanks, `n` units, and `01`. -/
def tape (lo : Nat) (z : List Nat) (n : Nat) : ByteArray := Id.run do
  let mut T := ByteArray.emptyWithCapacity (2 * lo + 4 * n + 1000)
  for _ in [0:lo] do T := T.push 0
  for x in z.reverse do
    for _ in [0:x] do T := T.push 1
    T := T.push 0
  for _ in [0:n] do T := T.push 1 |>.push 1 |>.push 0
  return T.push 0 |>.push 1 |>.push 0

/-- Units `110` left of the position `e`. -/
def unitsAt (T : ByteArray) (lo : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, e => if lo + 3 ≤ e ∧ T.get! (e - 1) = 0 ∧ T.get! (e - 2) = 1 ∧ T.get! (e - 3) = 1 then unitsAt T lo f (e - 3) + 1 else 0

/-- The table: at `2 q + b` the number `w + 2 (1 if to the right) + 4 q'`, and 99 for the halt. -/
def table : ByteArray := ⟨#[.A, .B, .C, .D, .E, .F].flatMap fun q => #[false, true].map fun b => match trans q b with
  | none => 99
  | some (w, d, q') => UInt8.ofNat ((if w then 1 else 0) + (if d = .R then 2 else 0) + 4 * (#[.A, .B, .C, .D, .E, .F].findIdx (· == q')))⟩

/-- The leftmost cell visited before the round ends (0 if it runs too long). -/
def leftmost (M : ByteArray) : Nat → ByteArray → Nat → Nat → UInt8 → Nat
  | 0, _, _, _, _ => 0
  | f + 1, T, lo, p, q =>
    let lo := if p < lo then p else lo
    if p = 0 then 0 else
    if p = T.size then
      if q = 0 ∧ T.get! (p - 1) = 1 ∧ T.get! (p - 2) = 0 ∧ 8 ≤ unitsAt T lo 8 (p - 2) then lo
      else leftmost M f (T.push 0) lo p q
    else
    let c := M.get! (2 * q + T.get! p).toNat
    if c = 99 then lo else
    leftmost M f (T.set! p (c &&& 1)) lo (if c &&& 2 = 0 then p - 1 else p + 1) (c >>> 2)

/-- Blocks of `z` that cover `k` cells. -/
def cover : Nat → List Nat → Nat
  | _, [] => 0
  | k, x :: t => if k ≤ x + 1 then 1 else cover (k - (x + 1)) t + 1

/-- The number of blocks read: `z.length + 1` if also the blank cells beyond. -/
def depth (z : List Nat) (r : Nat) : Nat → Nat → Nat
  | 0, _ => z.length + 1
  | f + 1, cap =>
    let k := cover cap z
    let y := z.take k
    let len := (cells y).length
    let n := 16 + r + 8 * (len / 64)
    let T := tape 200 y n
    let lo := leftmost table 1000000000 T T.size (T.size - 1) 0
    if lo < 200 then (if k = z.length then k + 1 else depth z r f (2 * cap)) else cover (200 + len - lo) y

/-- `f` tries, with the body four times longer each time. -/
def longer (z : List Nat) (r k : Nat) : Nat → Nat → Option Entry
  | 0, _ => none
  | f + 1, d =>
    let bot := tryRound z r true z.length d
    if z.length < k then bot <|> longer z r k f (d / 4) else
    tryRound z r false k d <|> tryRound z r false (k + 1) d <|> bot <|> longer z r k f (d / 4)

def newEntry (z : List Nat) (r : Nat) : Option Entry := longer z r (depth z r 20 64) 4 64

/-- The zone, `n mod 4`, and the table. -/
structure S where
  z : List Nat
  c : Nat
  T : Tab

def dropPre : List Nat → List Nat → Option (List Nat)
  | [], z => some z
  | x :: p, y :: z => if x = y then dropPre p z else none
  | _ :: _, [] => none

/-- `m = 2 q + b` becomes `3 q + a`. -/
def Entry.apply (E : Entry) (b : Nat) (z : List Nat) (c : Nat) : Option (List Nat × Nat × Int) :=
  if E.r = 4 * b + c ∧ E.j ≤ 2 ^ 30 then
    match dropPre E.pre z with
    | none => none
    | some rest => if E.bot && !rest.isEmpty then none else
      some (E.u ++ rest, E.a % 4, (E.a / 4 : Nat) - ((3 * (21 + E.j) : Nat) : Int))
  else none

def nxt (s : S) (b : Nat) : Option (S × Int) :=
  let ⟨z, c, T⟩ := s
  let i := T.find (4 * b + c) z
  if i % 2 = 1 then
    match Pieces.get? T.ent (i / 2) with
    | none => none
    | some E => match E.apply b z c with
      | none => none
      | some (z', c', a) => some (⟨z', c', T⟩, a)
  else
    match newEntry z (4 * b + c) with
    | none => none
    | some E => match E.apply b z c with
      | none => none
      | some (z', c', a) => some (⟨z', c', T.insert E⟩, a)

def W : Walk S where
  bits _ := 1
  mul _ := 3
  nxt := nxt
  need _ := 2 ^ 40

/-- The machine comes from blank tape to the start of a round with the zone of `s` and `4 m + c` units. -/
def P (s : S) (m : Nat) : Prop := ∃ t, steps t init = some (start (4 * m + s.c) (app (cells s.z) blank))

theorem dropPre_eq : ∀ (p z rest : List Nat), dropPre p z = some rest → z = p ++ rest
  | [], _, _, h => by cases h; rfl
  | x :: p, y :: z, rest, h => by
    simp only [dropPre] at h
    split at h
    · next e => rw [e, dropPre_eq p z rest h]; rfl
    · cases h

theorem apply_ok {E : Entry} {b c q : Nat} {z z' : List Nat} {c' : Nat} {a : Int} (h : E.apply b z c = some (z', c', a)) (hq : 2 ^ 38 ≤ q)
    {t : Nat} (hs : steps t init = some (start (4 * (2 * q + b) + c) (app (cells z) blank))) (hb : b < 2) :
    ∃ m' t' : Nat, steps t' init = some (start (4 * m' + c') (app (cells z') blank)) ∧ (m' : Int) = 3 * q + a ∧ 2 * q + b ≤ m' := by
  unfold Entry.apply at h
  split at h
  · next hr =>
    split at h
    · cases h
    · next rest hd =>
      split at h
      · cases h
      · next hbot =>
        cases h
        have hz := dropPre_eq _ _ _ hd
        obtain ⟨x, hx⟩ : ∃ x, q = 21 + E.j + x := ⟨q - (21 + E.j), by omega⟩
        obtain ⟨t₁, _, h₁⟩ := round_ok E.ok x (app (cells rest) blank) (by
          intro hb'
          simp only [hb', Bool.true_and, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, Decidable.not_not] at hbot
          rw [hbot]; rfl)
        rw [app_app, app_app, ← cells_append, ← cells_append, ← hz,
          show N + (E.r + 8 * E.j) + 8 * x = 4 * (2 * q + b) + c by simp only [N]; omega] at h₁
        refine ⟨E.a / 4 + 3 * x, t + t₁, ?_, by omega, by omega⟩
        rw [show 4 * (E.a / 4 + 3 * x) + E.a % 4 = E.a + 12 * x by omega]
        exact steps_seq trans hs h₁
  · cases h

theorem rule : TM.MixedWalk.Rule W P := by
  intro s b0 b s' a hb hn hx hP
  obtain ⟨z, c, T⟩ := s
  obtain ⟨t, ht⟩ := hP
  simp only [W, Nat.pow_one] at hb hn hx ht ⊢
  have key : ∀ (E : Entry) (T' : Tab), (match E.apply b z c with
      | none => none
      | some (z', c', a) => some ((⟨z', c', T'⟩ : S), a)) = some (s', a) →
      ∃ n' : Nat, P s' n' ∧ (n' : Int) = ((3 : Nat) : Int) * b0 + a ∧ 2 * b0 + b ≤ n' := by
    intro E T' h
    split at h
    · cases h
    · next z' c' a' h' =>
      cases h
      obtain ⟨m', t', h1, h2, h3⟩ := apply_ok h' (by omega) ht hb
      exact ⟨m', ⟨t', h1⟩, by push_cast; exact h2, h3⟩
  unfold nxt at hx
  simp only at hx
  split at hx
  · split at hx
    · cases hx
    · exact key _ _ hx
  · split at hx
    · cases hx
    · exact key _ _ hx

/-- The growth phase that starts a round takes at least `6 (n - 4)²` steps. -/
theorem growth_time (i n j : Nat) (L : Tape) : ∃ t, 96 * (i * i) ≤ t ∧ steps t (gcfg (n + 4 * i) j L) = some (gcfg n (j + 6 * i) L) := by
  suffices h : ∀ (i j : Nat), ∃ t, 96 * (i * i) + 32 * (i * j) ≤ t ∧ steps t (gcfg (n + 4 * i) j L) = some (gcfg n (j + 6 * i) L) by
    obtain ⟨t, h1, h2⟩ := h i j; exact ⟨t, by omega, h2⟩
  intro i
  induction i with
  | zero => intro j; exact ⟨0, by simp, rfl⟩
  | succ i ih =>
    intro j
    obtain ⟨t, h0, ht⟩ := ih (j + 6)
    refine ⟨32 * j + 186 + t, by grind, ?_⟩
    have h1 := growth_step (n + 4 * i) j L
    rw [show n + 4 * (i + 1) = n + 4 * i + 4 by omega, show j + 6 * (i + 1) = j + 6 + 6 * i by omega]
    exact steps_seq trans h1 ht

/-- From the start of a round with `n > 4 i` units the machine runs for `96 i²` steps or more. -/
theorem long_from {t n i : Nat} {Z : Tape} (h : steps t init = some (start n Z)) (hi : 4 * i < n) : ∃ c, steps (96 * (i * i)) init = some c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 * i + 1 := ⟨n - 4 * i - 1, by omega⟩
  obtain ⟨T, hT, h2⟩ := growth_time i k 0 Z
  rw [start_gcfg] at h
  have h3 := steps_seq trans h h2
  obtain ⟨d, hd⟩ : ∃ d, t + T = 96 * (i * i) + d := ⟨t + T - 96 * (i * i), by omega⟩
  rw [hd] at h3
  exact steps_le trans h3

/-- `k` rounds one by one, then the jumps `ts`, end with at least `10^e` units. -/
def farRun (e k : Nat) (ts : List Nat) : Bool :=
  firstOk 375088 && match rounds k 178 ws₀ with
    | none => false
    | some (n, ws) => match MixedWalk.run W ts ⟨ws, n % 4, .empty⟩ (n / 4) with
      | none => false
      | some (_, m) => decide (10 ^ e ≤ m)

theorem no_halt_of_far {e E k : Nat} (hE : E = e + e) (he : 0 < e) {ts : List Nat} (h : farRun e k ts = true) : ∃ c, steps (10 ^ E) init = some c := by
  subst hE
  unfold farRun at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · cases h2
  next n ws e0 =>
  split at h2
  · cases h2
  next s m hr =>
  obtain ⟨t, ht⟩ := rounds_ok _ _ _ _ _ e0
  have h0 := steps_seq trans (first h1) ht
  have hp : P ⟨ws, n % 4, .empty⟩ (n / 4) := ⟨_, by
    rw [show 4 * (n / 4) + n % 4 = n by omega]; exact h0⟩
  obtain ⟨⟨T, hT⟩, _⟩ := run_sound rule _ _ _ _ _ hr hp
  have hm := of_decide_eq_true h2
  have h10 : 10 ^ 1 ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) he
  rw [Nat.pow_add]
  generalize 10 ^ e = X at *
  obtain ⟨c, hc⟩ := long_from (i := X / 2) hT (by omega)
  have hx : X * X ≤ 96 * (X / 2 * (X / 2)) := by
    have := Nat.mul_le_mul (show X ≤ 3 * (X / 2) by omega) (show X ≤ 3 * (X / 2) by omega)
    generalize X / 2 = y at *
    grind
  obtain ⟨d, hd⟩ : ∃ d, 96 * (X / 2 * (X / 2)) = X * X + d := ⟨_, (Nat.add_sub_cancel' hx).symm⟩
  rw [hd] at hc
  exact steps_le trans hc

end Rd
end H179721

#print axioms H179721.Rd.no_halt_of_far
