import TM

/-!
# Words of digits: one counter model for two tables

Two tables of open machines, 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA and (mirrored)
1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF, move in the same way over a tape that is read as two lists of numbers: gaps on
the left of the head, blocks of ones on its right.  They differ only near the ends of the lists.  This file has what both
share, for any machine whose frames obey the rules of `Rules`.

* `.a L p R`: a frame that is about to go right; the gaps `L`, `p` ones, the blocks `R`;
* `.e L k R`: a frame that goes left; the gaps `L`, `k` ones, the blocks `R`.

A block of `4 d + 1` ones is a digit `d`.  One trip of the head over a word of digits and back applies a fixed map to it
(`Trip`): `d 0 e r` becomes `0^(2 d) (e + 1) r`, and `d (c + 1) s` becomes `0^(2 d + 1) (c + 1) s'`, where `s'` is `s`
after `2^c` trips.  So `2^d` trips over `d (c + 1) s` are `2^c` trips over `s` (`trips_pass`).  On the left, the digit
next to the head counts up over a gap, 4 cells for each step (`climbE`; `climb0` with a gap 0 in front; `climb_inf` beyond the
last gap), and every step from `a` to `a + 1` asks for `2^a` trips of the word behind it.  If the word makes only `T` of the
trips a digit asks for, then every 1 in the binary digits of `T` leaves a gap (`desc_sound`).

`ask` answers how many trips a word makes, up to a given number: all of them, with the word after them, or `v`, with
the frame in which the next trip leaves the word for good.  When a trip fails inside a digit, the rest of it is run on the
spot (`run1`), so the program never comes back to a word it has seen, and never counts trips one by one.  `ask_ok` is the
proof.  `runs_of_reaches` turns `k` laps of the program into a run of the machine.

Lists are kept as runs of equal numbers.  Hand-written.
-/

namespace TM.DW

inductive Fr where
  | a (L : List Nat) (p : Nat) (R : List Nat)
  | e (L : List Nat) (k : Nat) (R : List Nat)

/-- The first number, 0 beyond the last one. -/
def hd : List Nat → Nat
  | [] => 0
  | b :: _ => b

/-! ## Lists as runs -/

/-- Runs of equal numbers, value and count, nearest to the head first. -/
abbrev Runs := List (Nat × Nat)

def ex : Runs → List Nat
  | [] => []
  | (v, c) :: r => List.replicate c v ++ ex r

/-- `c` copies of `v` in front. -/
def push (v c : Nat) (r : Runs) : Runs :=
  if c = 0 then r else
    match r with
    | [] => [(v, c)]
    | (w, k) :: s => if w = v then (v, k + c) :: s else (v, c) :: (w, k) :: s

theorem ex_push (v c : Nat) (r : Runs) : ex (push v c r) = List.replicate c v ++ ex r := by
  unfold push
  split
  · next h => subst h; rfl
  · split
    · rfl
    · next w k s =>
      split
      · next h => subst h; simp only [ex, ← List.append_assoc, List.replicate_append_replicate, Nat.add_comm]
      · rfl

theorem ex_push1 (v : Nat) (r : Runs) : ex (push v 1 r) = v :: ex r := ex_push v 1 r

def pop : Runs → Option (Nat × Runs)
  | [] => none
  | (_, 0) :: r => pop r
  | (v, 1) :: r => some (v, r)
  | (v, c + 2) :: r => some (v, (v, c + 1) :: r)

theorem pop_some : ∀ {r s : Runs} {v : Nat}, pop r = some (v, s) → ex r = v :: ex s
  | [], _, _, h => by cases h
  | (_, 0) :: r, _, _, h => by simpa [ex] using pop_some (r := r) h
  | (v, 1) :: r, _, _, h => by cases h; rfl
  | (v, c + 2) :: r, _, _, h => by cases h; rfl

theorem pop_none : ∀ {r : Runs}, pop r = none → ex r = []
  | [], _ => rfl
  | (_, 0) :: r, h => by simpa [ex] using pop_none (r := r) h
  | (v, 1) :: r, h => by cases h
  | (v, c + 2) :: r, h => by cases h

/-- The first block and the others, 0 beyond the last one. -/
def pop0 (r : Runs) : Nat × Runs := (pop r).getD (0, [])

theorem pop0_spec (r : Runs) : hd (ex r) = (pop0 r).1 ∧ (ex r).tail = ex (pop0 r).2 := by
  unfold pop0
  cases h : pop r with
  | none => rw [pop_none h]; exact ⟨rfl, rfl⟩
  | some p => obtain ⟨v, s⟩ := p; rw [pop_some h]; exact ⟨rfl, rfl⟩

/-- A run of at least two digits 0 at the front, and the rest. -/
def zeroRun : Runs → Nat × Runs
  | (1, c + 2) :: r => (c + 2, r)
  | r => (0, r)

theorem zeroRun_spec (r : Runs) : ex r = List.replicate (zeroRun r).1 1 ++ ex (zeroRun r).2 := by
  unfold zeroRun
  split <;> rfl

/-- One list behind the other. -/
def app : Runs → Runs → Runs
  | [], s => s
  | (v, c) :: r, s => push v c (app r s)

theorem ex_app : ∀ (r s : Runs), ex (app r s) = ex r ++ ex s
  | [], _ => rfl
  | (v, c) :: r, s => by rw [app, ex_push, ex_app r s, ex, List.append_assoc]

/-- A frame with its lists as runs. -/
inductive RFr where
  | a (L : Runs) (p : Nat) (R : Runs)
  | e (L : Runs) (k : Nat) (R : Runs)

/-- The frame with the gaps `X` behind its own. -/
def RFr.on : RFr → List Nat → Fr
  | .a L p R, X => .a (ex L ++ X) p (ex R)
  | .e L k R, X => .e (ex L ++ X) k (ex R)

/-- The frame with the gaps `M` behind its own. -/
def RFr.under : RFr → Runs → RFr
  | .a L p R, M => .a (app L M) p R
  | .e L k R, M => .e (app L M) k R

theorem RFr.on_under (z : RFr) (M : Runs) (X : List Nat) : (z.under M).on X = z.on (ex M ++ X) := by
  cases z <;> simp only [under, on, ex_app, List.append_assoc]

/-! ## The rules that both tables have -/

/-- `Reach n f g` says that the machine goes from `f` to `g` in at least `n` steps.  `loc` has the rules of one table that
do not look behind the gaps of the frame, `fin` those beyond the last gap. -/
class Rules where
  Rch : Nat → Fr → Fr → Prop
  refl : ∀ f, Rch 0 f f
  trans : ∀ {a b f g h}, Rch a f g → Rch b g h → Rch (a + b) f h
  mono : ∀ {a b f g}, Rch a f g → b ≤ a → Rch b f g
  fill1 : ∀ L p R, Rch 1 (.a L (p + 1) R) (.a (0 :: L) p R)
  a1 : ∀ L R, Rch 1 (.a L 0 (1 :: R)) (.e L (4 + hd R) R.tail)
  a2 : ∀ L b R, Rch 1 (.a L 0 ((b + 2) :: R)) (.a (b :: L) (3 + hd R) R.tail)
  e00 : ∀ L k R, Rch 1 (.e (0 :: 0 :: L) k R) (.e L 1 (k :: R))
  e0 : ∀ g L k R, Rch 1 (.e (0 :: (g + 1) :: L) k R) (.a (g :: L) 0 (k :: R))
  e3 : ∀ g L k R, Rch 1 (.e ((g + 3) :: L) k R) (.a (g :: L) 1 (k :: R))
  e_nil : ∀ k R, Rch 1 (.e [] k R) (.a [] 1 (k :: R))
  e0_nil : ∀ k R, Rch 1 (.e [0] k R) (.a [] 0 (k :: R))
  loc : RFr → Option RFr
  loc_ok : ∀ {f g}, loc f = some g → ∀ X, Rch 0 (f.on X) (g.on X)
  fin : RFr → Option RFr
  fin_ok : ∀ {f g}, fin f = some g → Rch 0 (f.on []) (g.on [])

def Reach [S : Rules] (n : Nat) (f g : Fr) : Prop := S.Rch n f g

variable [S : Rules]

theorem Reach.refl (f : Fr) : Reach 0 f f := S.refl f

theorem Reach.trans {a b : Nat} {f g h : Fr} (h₁ : Reach a f g) (h₂ : Reach b g h) : Reach (a + b) f h := S.trans h₁ h₂

theorem Reach.mono {a b : Nat} {f g : Fr} (h : Reach a f g) (hb : b ≤ a) : Reach b f g := S.mono h hb

/-- One rule in front of a run. -/
theorem Reach.head {f g h : Fr} {a : Nat} (h₁ : Reach 1 f g) (h₂ : Reach a g h) : Reach a f h :=
  (h₁.trans h₂).mono (Nat.le_add_left _ _)

/-! ## Trips over a word -/

/-- One trip over the word `U` and back, above any left tape, turns it into `V`. -/
def Trip (U V : List Nat) : Prop := ∀ L, Reach 1 (.a L (3 + hd U) U.tail) (.e L 1 (1 :: V))

/-- `n` trips. -/
inductive Trips : Nat → List Nat → List Nat → Prop
  | zero (U : List Nat) : Trips 0 U U
  | succ {n : Nat} {U V W : List Nat} : Trip U V → Trips n V W → Trips (n + 1) U W

theorem Trips.add {m n : Nat} {U V W : List Nat} (h₁ : Trips m U V) (h₂ : Trips n V W) : Trips (m + n) U W := by
  induction h₁ with
  | zero U => rwa [Nat.zero_add]
  | succ h _ ih => rw [Nat.add_right_comm]; exact .succ h (ih h₂)

theorem Trips.split : ∀ (m : Nat) {n : Nat} {U W : List Nat}, Trips (m + n) U W → ∃ V, Trips m U V ∧ Trips n V W
  | 0, n, U, W, h => ⟨U, .zero U, by rwa [Nat.zero_add] at h⟩
  | m + 1, n, U, W, h => by
    rw [Nat.add_right_comm] at h
    cases h with
    | succ h₁ h₂ =>
      obtain ⟨V, h3, h4⟩ := Trips.split m h₂
      exact ⟨V, .succ h₁ h3, h4⟩

theorem Trips.cast {m n : Nat} {U V : List Nat} (h : Trips m U V) (e : m = n) : Trips n U V := e ▸ h

theorem Trips.one {U V : List Nat} (h : Trip U V) : Trips 1 U V := .succ h (.zero V)

/-- `n` copies of the block of one 1 (the digit 0). -/
abbrev ones (n : Nat) (R : List Nat) : List Nat := List.replicate n 1 ++ R

abbrev zeros (n : Nat) (L : List Nat) : List Nat := List.replicate n 0 ++ L

/-- A reads ones as gaps 0. -/
theorem fill : ∀ (p : Nat) (L R : List Nat), Reach 0 (.a L p R) (.a (zeros p L) 0 R)
  | 0, L, R => .refl _
  | p + 1, L, R => by
    refine Reach.head (g := .a (0 :: L) p R) (S.fill1 _ _ _) ?_
    have h := fill p (0 :: L) R
    have e : zeros p (0 :: L) = zeros (p + 1) L := by
      show List.replicate p 0 ++ ([0] ++ L) = _
      rw [← List.append_assoc, ← List.replicate_succ']
    rwa [e] at h

/-- E moves left over pairs of gaps 0 and leaves digits 0. -/
theorem unfill : ∀ (j : Nat) (L R : List Nat),
    Reach 0 (.e (zeros (2 * j) L) 1 R) (.e L 1 (ones j R))
  | 0, L, R => .refl _
  | j + 1, L, R => by
    refine Reach.head (g := .e (zeros (2 * j) L) 1 (1 :: R)) (S.e00 _ _ _) ?_
    have h := unfill j L (1 :: R)
    have e : ones j (1 :: R) = ones (j + 1) R := by
      show List.replicate j 1 ++ ([1] ++ R) = _
      rw [← List.append_assoc, ← List.replicate_succ']
    rwa [e] at h

theorem unfill' (j k : Nat) (L R : List Nat) :
    Reach 0 (.e (zeros (2 * j + 2) L) k R) (.e L 1 (ones j (k :: R))) :=
  Reach.head (g := .e (zeros (2 * j) L) 1 (k :: R)) (S.e00 _ _ _) (unfill j L (k :: R))

/-- The digit 0 in second place; the block `z` behind it need not be a digit. -/
theorem trip_zero (d z : Nat) (r : List Nat) :
    Trip ((4 * d + 1) :: 1 :: z :: r) (ones (2 * d) ((z + 4) :: r)) := by
  intro L
  have h1 := fill (3 + (4 * d + 1)) L (1 :: z :: r)
  have e1 : 3 + (4 * d + 1) = 2 * (2 * d + 1) + 2 := by omega
  have h2 : Reach 1 (.a (zeros (3 + (4 * d + 1)) L) 0 (1 :: z :: r))
      (.e (zeros (3 + (4 * d + 1)) L) (4 + z) r) := S.a1 _ _
  have h3 := unfill' (2 * d + 1) (4 + z) L r
  rw [← e1, Nat.add_comm 4 z] at h3
  rw [Nat.add_comm 4 z] at h2
  exact ((h1.trans h2).trans h3).mono (by omega)

/-- E on a gap of at least 4 below the word: the first digit goes up by one. -/
theorem hop (g b : Nat) (M U : List Nat) :
    Reach 0 (.e ((g + 4) :: M) 1 ((4 * b + 1) :: U)) (.a (g :: M) 0 ((4 * b + 5) :: U)) := by
  refine Reach.head (g := .a ((g + 1) :: M) 1 (1 :: (4 * b + 1) :: U)) (S.e3 _ _ _ _) ?_
  refine Reach.head (g := .a (0 :: (g + 1) :: M) 0 (1 :: (4 * b + 1) :: U)) (S.fill1 _ _ _) ?_
  refine Reach.head (g := .e (0 :: (g + 1) :: M) (4 + (4 * b + 1)) U) (S.a1 _ _) ?_
  rw [show 4 + (4 * b + 1) = 4 * b + 5 by omega]
  exact Reach.head (S.e0 _ _ _ _) (.refl _)

/-- E on a gap 3: the gap is used up and the first block grows by 4. -/
theorem hop3_any (x : Nat) (M U : List Nat) : Reach 0 (.e (3 :: M) 1 (x :: U)) (.e M 1 ((4 + x) :: U)) := by
  refine Reach.head (g := .a (0 :: M) 1 (1 :: x :: U)) (S.e3 _ _ _ _) ?_
  refine Reach.head (g := .a (0 :: 0 :: M) 0 (1 :: x :: U)) (S.fill1 _ _ _) ?_
  refine Reach.head (g := .e (0 :: 0 :: M) (4 + x) U) (S.a1 _ _) ?_
  exact Reach.head (S.e00 _ _ _) (.refl _)

theorem hop3 (b : Nat) (M U : List Nat) : Reach 0 (.e (3 :: M) 1 ((4 * b + 1) :: U)) (.e M 1 ((4 * b + 5) :: U)) := by
  have h := hop3_any (4 * b + 1) M U
  rwa [show 4 + (4 * b + 1) = 4 * b + 5 by omega] at h

omit S in
theorem pow_pos2 (a : Nat) : 1 ≤ 2 ^ a := Nat.two_pow_pos a

/-- A digit `a + 1` counts down to the gap below it: `2^a` trips of the word behind. -/
def Exit (a : Nat) : Prop := ∀ (M U V : List Nat), Trips (2 ^ a) U V →
  Reach (2 ^ a) (.a M 0 ((4 * a + 5) :: U)) (.e M 1 ((4 * a + 5) :: V))

/-- Count up `m` times, while the first gap stays at least 3. -/
theorem climb : ∀ (m b g : Nat) (M U V : List Nat), (∀ j, j < b + m → Exit j) →
    Trips (2 ^ (b + m) - 2 ^ b) U V →
    Reach (2 ^ (b + m) - 2 ^ b) (.a ((g + 4 * m) :: M) 0 ((4 * b + 5) :: U)) (.a (g :: M) 0 ((4 * (b + m) + 5) :: V))
  | 0, b, g, M, U, V, _, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, b, g, M, U, V, hE, h => by
    have hp : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (b + 1) ≤ 2 ^ (b + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 b
    have e : b + (m + 1) = b + 1 + m := by omega
    rw [e] at h ⊢
    obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ b) (n := 2 ^ (b + 1 + m) - 2 ^ (b + 1)) (h.cast (by omega))
    have h3 := hE b (by omega) ((g + 4 * m + 4) :: M) U W h1
    have h4 := hop (g + 4 * m) (b + 1) M W
    have h5 := climb m (b + 1) g M W V (fun j hj => hE j (by omega)) h2
    exact ((h3.trans h4).trans h5).mono (by omega)

/-- One digit down: a gap 3 is pushed. -/
theorem down_of (a : Nat) (hE : ∀ j, j < a → Exit j) (M U V : List Nat) (h : Trips (2 ^ a) U V) :
    Reach (2 ^ a) (.a M 0 ((4 * a + 9) :: U)) (.a (3 :: M) 0 ((4 * a + 5) :: V)) := by
  have hp := pow_pos2 a
  obtain ⟨W, h1, h2⟩ := Trips.split 1 (n := 2 ^ (0 + a) - 2 ^ 0) (h.cast (by simp; omega))
  cases h1 with
  | succ t z =>
    cases z
    have h3 := t ((4 * a + 7) :: M)
    have h4 := hop (3 + 4 * a) 0 M W
    rw [show 3 + 4 * a + 4 = 4 * a + 7 by omega] at h4
    have h5 := climb a 0 3 M W V (fun j hj => hE j (by omega)) h2
    rw [Nat.zero_add] at h5
    exact Reach.head (g := .a ((4 * a + 7) :: M) (3 + hd U) U.tail) (S.a2 _ _ _)
      (((h3.trans h4).trans h5).mono (by simp; omega))

theorem exit (a : Nat) : Exit a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro M U V h
    cases a with
    | zero =>
      have h : Trips 1 U V := h
      cases h with
      | succ t z =>
        cases z
        exact Reach.head (g := .a (3 :: M) (3 + hd U) U.tail) (S.a2 _ _ _) (((t (3 :: M)).trans (hop3 0 M V)).mono (by simp))
    | succ a =>
      have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
      obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ a) (h.cast hp)
      have h3 := down_of a (fun j hj => ih j (by omega)) M U W h1
      have h4 := ih a (by omega) (3 :: M) W V h2
      exact ((h3.trans h4).trans (hop3 (a + 1) M V)).mono (by omega)

/-- `count_down`: from the digit `a + 2` to `a + 1`, with a new gap 3. -/
theorem count_down (a : Nat) (M U V : List Nat) (h : Trips (2 ^ a) U V) :
    Reach (2 ^ a) (.a M 0 ((4 * a + 9) :: U)) (.a (3 :: M) 0 ((4 * a + 5) :: V)) :=
  down_of a (fun j _ => exit j) M U V h

/-- `count_up`, `m` times. -/
theorem count_up (m b g : Nat) (M U V : List Nat) (h : Trips (2 ^ (b + m) - 2 ^ b) U V) :
    Reach (2 ^ (b + m) - 2 ^ b) (.a ((g + 4 * m) :: M) 0 ((4 * b + 5) :: U)) (.a (g :: M) 0 ((4 * (b + m) + 5) :: V)) :=
  climb m b g M U V (fun j _ => exit j) h

/-- A digit `c + 1` in second place. -/
theorem trip_succ (d c : Nat) (s s' : List Nat) (h : Trips (2 ^ c) s s') :
    Trip ((4 * d + 1) :: (4 * c + 5) :: s) (ones (2 * d + 1) ((4 * c + 5) :: s')) := by
  intro L
  have h1 := fill (3 + (4 * d + 1)) L ((4 * c + 5) :: s)
  have h2 := exit c (zeros (3 + (4 * d + 1)) L) s s' h
  have h3 := unfill (2 * d + 2) L ((4 * c + 5) :: s')
  rw [show 2 * (2 * d + 2) = 3 + (4 * d + 1) by omega] at h3
  exact ((h1.trans h2).trans h3).mono (by have := pow_pos2 c; omega)

/-- Pairs of digits 0 merge into the digit before them, given the merging law for small digits. -/
theorem trips_pairs : ∀ (j i : Nat) (R : List Nat),
    (∀ i' z r, i' < i + j → Trips (2 ^ i') ((4 * i' + 1) :: 1 :: z :: r) ((4 * i' + 4 + z) :: r)) →
    Trips (2 ^ (i + j) - 2 ^ i) ((4 * i + 1) :: ones (2 * j) R) ((4 * (i + j) + 1) :: R)
  | 0, i, R, _ => (Trips.zero _).cast (by simp)
  | j + 1, i, R, h => by
    have h1 := h i 1 (ones (2 * j) R) (by omega)
    have h2 := trips_pairs j (i + 1) R (fun i' z r hi => h i' z r (by omega))
    have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (i + 1) ≤ 2 ^ (i + 1 + j) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 i
    rw [show i + (j + 1) = i + 1 + j by omega]
    exact (h1.add h2).cast (by omega)

/-- `2^d` trips merge `d 0` into the block behind them, whatever it is. -/
theorem trips_merge (d z : Nat) (r : List Nat) :
    Trips (2 ^ d) ((4 * d + 1) :: 1 :: z :: r) ((4 * d + 4 + z) :: r) := by
  induction d using Nat.strongRecOn generalizing z r with
  | ind d ih =>
    cases d with
    | zero =>
      have h := trip_zero 0 z r
      have e1 : ones (2 * 0) ((z + 4) :: r) = (4 * 0 + 4 + z) :: r := by
        rw [Nat.mul_zero, Nat.zero_add, Nat.add_comm z 4]; rfl
      rw [e1] at h
      exact Trips.one h
    | succ d =>
      have h1 := trip_zero (d + 1) z r
      have h2 := trips_pairs d 0 (1 :: (z + 4) :: r) (fun i z r hi => ih i (by omega) z r)
      have h3 := ih d (by omega) (z + 4) r
      rw [Nat.zero_add] at h2
      have e1 : ones (2 * (d + 1)) ((z + 4) :: r) = (4 * 0 + 1) :: ones (2 * d) (1 :: (z + 4) :: r) := by
        show List.replicate (2 * d + 1 + 1) 1 ++ _ = [1] ++ (List.replicate (2 * d) 1 ++ ([1] ++ _))
        rw [← List.append_assoc, ← List.append_assoc, List.replicate_succ, List.replicate_succ']
        rfl
      rw [e1] at h1
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have := pow_pos2 d
      rw [show 4 * (d + 1) + 4 + z = 4 * d + 4 + (z + 4) by omega]
      exact (Trips.succ h1 (h2.add h3)).cast (by simp; omega)

/-- `2^d` trips over `d (c + 1) s` are `2^c` trips over `s`. -/
theorem trips_pass (d c : Nat) (s s' : List Nat) (h : Trips (2 ^ c) s s') :
    Trips (2 ^ d) ((4 * d + 1) :: (4 * c + 5) :: s) ((4 * d + 1) :: (4 * c + 5) :: s') := by
  have h1 := trip_succ d c s s' h
  have h2 := trips_pairs d 0 ((4 * c + 5) :: s') (fun i z r _ => trips_merge i z r)
  rw [Nat.zero_add] at h2
  exact (Trips.succ h1 h2).cast (by have := pow_pos2 d; simp; omega)

theorem trips_pass_many (d c : Nat) : ∀ (k : Nat) (s s' : List Nat), Trips (k * 2 ^ c) s s' →
    Trips (k * 2 ^ d) ((4 * d + 1) :: (4 * c + 5) :: s) ((4 * d + 1) :: (4 * c + 5) :: s')
  | 0, s, s', h => by
    have h : Trips 0 s s' := h.cast (by simp)
    cases h
    exact (Trips.zero _).cast (by simp)
  | k + 1, s, s', h => by
    obtain ⟨w, h1, h2⟩ := Trips.split (2 ^ c) (n := k * 2 ^ c) (h.cast (by rw [Nat.succ_mul, Nat.add_comm]))
    exact ((trips_pass d c s w h1).add (trips_pass_many d c k w s' h2)).cast (by rw [Nat.succ_mul, Nat.add_comm])

/-! ## Long jumps -/

/-- A run of gaps 3 behind E: each one adds 4 to the first block. -/
theorem hop3s : ∀ (c x : Nat) (M U : List Nat),
    Reach 0 (.e (List.replicate c 3 ++ M) 1 (x :: U)) (.e M 1 ((x + 4 * c) :: U))
  | 0, _, _, _ => .refl _
  | c + 1, x, M, U => by
    have h1 := hop3_any x (List.replicate c 3 ++ M) U
    have h2 := hop3s c (4 + x) M U
    rw [show 4 + x + 4 * c = x + 4 * (c + 1) by omega] at h2
    exact (h1.trans h2).mono (by omega)

/-- E goes `m` times over a gap: the digit goes up by `m`. -/
theorem climbE : ∀ (m a g : Nat) (M U V : List Nat), Trips (2 ^ (a + m) - 2 ^ a) U V →
    Reach (2 ^ (a + m) - 2 ^ a) (.e ((g + 4 * m) :: M) 1 ((4 * a + 1) :: U)) (.e (g :: M) 1 ((4 * (a + m) + 1) :: V))
  | 0, a, g, M, U, V, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, a, g, M, U, V, h => by
    have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (a + 1) ≤ 2 ^ (a + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 a
    rw [show a + (m + 1) = a + 1 + m by omega] at h ⊢
    obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ a) (n := 2 ^ (a + 1 + m) - 2 ^ (a + 1)) (h.cast (by omega))
    have h3 := hop (g + 4 * m) a M U
    have h4 := exit a ((g + 4 * m) :: M) U W h1
    have h5 := climbE m (a + 1) g M W V h2
    exact ((h3.trans h4).trans h5).mono (by omega)

/-- E on a gap 0 and a gap of at least 4. -/
theorem hop0 (g x : Nat) (M U : List Nat) :
    Reach 0 (.e (0 :: (g + 4) :: M) 1 (x :: U)) (.a (0 :: g :: M) 0 ((4 + x) :: U)) := by
  refine Reach.head (g := .a ((g + 3) :: M) 0 (1 :: x :: U)) (S.e0 _ _ _ _) ?_
  refine Reach.head (g := .e ((g + 3) :: M) (4 + x) U) (S.a1 _ _) ?_
  refine Reach.head (g := .a (g :: M) 1 ((4 + x) :: U)) (S.e3 _ _ _ _) ?_
  exact Reach.head (S.fill1 _ _ _) (.refl _)

/-- E goes `m` times over the gap behind a gap 0. -/
theorem climb0 : ∀ (m a g : Nat) (M U V : List Nat), Trips (2 ^ (a + m) - 2 ^ a) U V →
    Reach (2 ^ (a + m) - 2 ^ a) (.e (0 :: (g + 4 * m) :: M) 1 ((4 * a + 1) :: U)) (.e (0 :: g :: M) 1 ((4 * (a + m) + 1) :: V))
  | 0, a, g, M, U, V, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, a, g, M, U, V, h => by
    have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (a + 1) ≤ 2 ^ (a + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 a
    rw [show a + (m + 1) = a + 1 + m by omega] at h ⊢
    obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ a) (n := 2 ^ (a + 1 + m) - 2 ^ (a + 1)) (h.cast (by omega))
    have h3 := hop0 (g + 4 * m) (4 * a + 1) M U
    rw [show 4 + (4 * a + 1) = 4 * a + 5 by omega] at h3
    have h4 := exit a (0 :: (g + 4 * m) :: M) U W h1
    have h5 := climb0 m (a + 1) g M W V h2
    exact ((h3.trans h4).trans h5).mono (by omega)

/-- E beyond the last gap, or at a last gap 0. -/
theorem hop_inf {M : List Nat} (hM : M = [] ∨ M = [0]) (a : Nat) (U : List Nat) :
    Reach 0 (.e M 1 ((4 * a + 1) :: U)) (.a M 0 ((4 * a + 5) :: U)) := by
  rw [show 4 * a + 5 = 4 + (4 * a + 1) by omega]
  rcases hM with rfl | rfl
  · refine Reach.head (g := .a [] 1 (1 :: (4 * a + 1) :: U)) (S.e_nil _ _) ?_
    refine Reach.head (g := .a [0] 0 (1 :: (4 * a + 1) :: U)) (S.fill1 _ _ _) ?_
    refine Reach.head (g := .e [0] (4 + (4 * a + 1)) U) (S.a1 _ _) ?_
    exact Reach.head (S.e0_nil _ _) (.refl _)
  · refine Reach.head (g := .a [] 0 (1 :: (4 * a + 1) :: U)) (S.e0_nil _ _) ?_
    refine Reach.head (g := .e [] (4 + (4 * a + 1)) U) (S.a1 _ _) ?_
    refine Reach.head (g := .a [] 1 ((4 + (4 * a + 1)) :: U)) (S.e_nil _ _) ?_
    exact Reach.head (S.fill1 _ _ _) (.refl _)

/-- E climbs there as long as the word behind the digit allows. -/
theorem climb_inf {M : List Nat} (hM : M = [] ∨ M = [0]) : ∀ (m a : Nat) (U V : List Nat), Trips (2 ^ (a + m) - 2 ^ a) U V →
    Reach (2 ^ (a + m) - 2 ^ a) (.e M 1 ((4 * a + 1) :: U)) (.e M 1 ((4 * (a + m) + 1) :: V))
  | 0, a, U, V, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, a, U, V, h => by
    have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (a + 1) ≤ 2 ^ (a + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 a
    rw [show a + (m + 1) = a + 1 + m by omega] at h ⊢
    obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ a) (n := 2 ^ (a + 1 + m) - 2 ^ (a + 1)) (h.cast (by omega))
    have h3 := hop_inf hM a U
    have h4 := exit a M U W h1
    have h5 := climb_inf hM m (a + 1) W V h2
    exact ((h3.trans h4).trans h5).mono (by omega)

/-- E goes through the gaps `L` in front of the digit `a` with at most `h` trips of the word behind it.  The answer is the
rest of the gaps, the digit and the trips made. -/
def eat : Nat → Nat → Runs → Nat → Nat → Runs × Nat × Nat
  | 0, _, L, a, t => (L, a, t)
  | _ + 1, _, [], a, t => ([], a, t)
  | fuel + 1, h, (g, c) :: M, a, t =>
    if g = 3 then eat fuel h M (a + c) t
    else if g < 4 ∨ c = 0 then ((g, c) :: M, a, t)
    else
      let m := min (g / 4) ((h - t) >>> a + 1).log2
      let L := push (g - 4 * m) 1 (push g (c - 1) M)
      let t := t + (1 <<< (a + m) - 1 <<< a)
      if m = g / 4 ∧ g % 4 = 3 then eat fuel h L (a + m) t else (L, a + m, t)

theorem eat_sound (X : List Nat) : ∀ (fuel h : Nat) (L : Runs) (a t : Nat), ∃ n, (eat fuel h L a t).2.2 = t + n ∧
    ∀ U V, Trips n U V → Reach n (.e (ex L ++ X) 1 ((4 * a + 1) :: U))
      (.e (ex (eat fuel h L a t).1 ++ X) 1 ((4 * (eat fuel h L a t).2.1 + 1) :: V)) := by
  have triv : ∀ (L : Runs) (a t : Nat), ∃ n, t = t + n ∧ ∀ U V, Trips n U V →
      Reach n (.e (ex L ++ X) 1 ((4 * a + 1) :: U)) (.e (ex L ++ X) 1 ((4 * a + 1) :: V)) := by
    intro L a t
    refine ⟨0, rfl, fun U V h => ?_⟩
    cases h
    exact .refl _
  intro fuel h
  induction fuel with
  | zero => intro L a t; exact triv L a t
  | succ fuel ih =>
    intro L a t
    cases L with
    | nil => exact triv [] a t
    | cons gc M =>
      obtain ⟨g, c⟩ := gc
      rw [eat]
      split
      · next hg =>
        subst hg
        obtain ⟨n, h1, h2⟩ := ih M (a + c) t
        refine ⟨n, h1, fun U V hU => ?_⟩
        have h3 := hop3s c (4 * a + 1) (ex M ++ X) U
        rw [← List.append_assoc] at h3
        rw [show 4 * a + 1 + 4 * c = 4 * (a + c) + 1 by omega] at h3
        exact (h3.trans (h2 U V hU)).mono (by omega)
      · split
        · exact triv ((g, c) :: M) a t
        · next hg =>
          simp only [Nat.shiftLeft_eq, Nat.one_mul]
          generalize hm : min (g / 4) ((h - t) >>> a + 1).log2 = m
          have hmg : 4 * m ≤ g := by omega
          have e : ex ((g, c) :: M) = g :: ex (push g (c - 1) M) := by
            rw [ex_push, ← List.cons_append, ← List.replicate_succ, show c - 1 + 1 = c by omega]; rfl
          have step : ∀ U V, Trips (2 ^ (a + m) - 2 ^ a) U V → Reach (2 ^ (a + m) - 2 ^ a)
              (.e (ex ((g, c) :: M) ++ X) 1 ((4 * a + 1) :: U))
              (.e (ex (push (g - 4 * m) 1 (push g (c - 1) M)) ++ X) 1 ((4 * (a + m) + 1) :: V)) := by
            intro U V hU
            have h1 := climbE m a (g - 4 * m) (ex (push g (c - 1) M) ++ X) U V hU
            rw [Nat.sub_add_cancel hmg] at h1
            rw [e, ex_push1]
            exact h1
          split
          · obtain ⟨n, h1, h2⟩ := ih (push (g - 4 * m) 1 (push g (c - 1) M)) (a + m) (t + (2 ^ (a + m) - 2 ^ a))
            refine ⟨2 ^ (a + m) - 2 ^ a + n, by omega, fun U V hU => ?_⟩
            obtain ⟨W, h3, h4⟩ := Trips.split _ hU
            exact (step U W h3).trans (h2 W V h4)
          · exact ⟨_, rfl, step⟩

/-- The digit `a + 1` asks for `2^a` trips of the word behind it.  After the first `2^m`, `m < a`, there is a new gap and the
digit is `m + 1`. -/
theorem desc_one {m a : Nat} (h : m < a) (M U V : List Nat) (hU : Trips (2 ^ m) U V) :
    Reach (2 ^ m) (.a M 0 ((4 * a + 5) :: U)) (.a ((4 * (a - m) - 1) :: M) 0 ((4 * m + 5) :: V)) := by
  have hp := pow_pos2 m
  obtain ⟨W, h1, h2⟩ := Trips.split 1 (n := 2 ^ (0 + m) - 2 ^ 0) (hU.cast (by simp; omega))
  cases h1 with
  | succ t z =>
    cases z
    have h3 := t ((4 * a + 3) :: M)
    have h4 := hop (4 * a - 1) 0 M W
    rw [show 4 * a - 1 + 4 = 4 * a + 3 by omega] at h4
    have h5 := count_up m 0 (4 * (a - m) - 1) M W V h2
    rw [Nat.zero_add, show 4 * (a - m) - 1 + 4 * m = 4 * a - 1 by omega] at h5
    exact Reach.head (g := .a ((4 * a + 3) :: M) (3 + hd U) U.tail) (S.a2 _ _ _)
      (((h3.trans h4).trans h5).mono (by simp; omega))

/-- The gaps and the digit after `T` trips: one new gap for every 1 in the binary digits of `T`. -/
def desc : Nat → Nat → Runs → Nat → Option (Runs × Nat)
  | 0, _, _, _ => none
  | fuel + 1, T, L, a =>
    if T = 0 then some (L, a) else
      let m := T.log2
      if m < a then desc fuel (T - 1 <<< m) (push (4 * (a - m) - 1) 1 L) m else none

theorem desc_sound (X : List Nat) : ∀ (fuel T : Nat) (L : Runs) (a : Nat) (L' : Runs) (a' : Nat),
    desc fuel T L a = some (L', a') →
    ∀ U V, Trips T U V → Reach T (.a (ex L ++ X) 0 ((4 * a + 5) :: U)) (.a (ex L' ++ X) 0 ((4 * a' + 5) :: V))
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, T, L, a, L', a', h => by
    intro U V hU
    rw [desc] at h
    split at h
    · next h0 => cases h; subst h0; cases hU; exact .refl _
    · next h0 =>
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at h
      split at h
      · next hm =>
        have hle := Nat.log2_self_le h0
        obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ T.log2) (n := T - 2 ^ T.log2) (hU.cast (by omega))
        have h3 := desc_one hm (ex L ++ X) U W h1
        have h4 := desc_sound X fuel _ _ _ _ _ h W V h2
        rw [ex_push1] at h4
        exact (h3.trans h4).mono (by omega)
      · cases h

/-! ## The program -/

/-- The answer of a word: it is `s` after all the trips; or `v` trips came back, and the next one leaves the word in the
frame `z`; or the program gave up. -/
inductive Ans where
  | done (s : Runs)
  | fail (v : Nat) (z : RFr)
  | stop

/-- The next trip over the word `w` ends in the frame `z`, above any gaps. -/
def Exits (w : List Nat) (z : RFr) : Prop := ∀ X, Reach 1 (.a X (3 + hd w) w.tail) (z.on X)

/-- The answer is right for `n` trips over `s`, when `j` trips were counted before. -/
def AnsOk (j n : Nat) (s : Runs) : Ans → Prop
  | .done s' => Trips n (ex s) (ex s')
  | .fail v z => ∃ i w, v = j + i ∧ i < n ∧ Trips i (ex s) w ∧ Exits w z
  | .stop => True

/-- Fuel that does not run out. -/
abbrev lots : Nat := 10 ^ 15

/-- The trips that E in front of the digit `a` and the gaps `L` asks for. -/
def wants : Nat → Runs → Nat → Nat → Nat
  | 0, _, _, t => t
  | _ + 1, [], _, t => t
  | fuel + 1, (g, c) :: M, a, t =>
    if g = 3 then wants fuel M (a + c) t
    else if g < 4 ∨ c = 0 then t
    else
      let m := g / 4
      let t := t + (1 <<< (a + m) - 1 <<< a)
      if g % 4 = 3 then wants fuel (if c = 1 then M else (g, c - 1) :: M) (a + m + 1) t else t

/-- The digit `a + 1` behind the gaps `L` has made `v` of its `2^a` trips, and the next one ends in `z`. -/
def fall (v : Nat) (z : RFr) (L : Runs) (a : Nat) : Option RFr :=
  match desc lots v L a with
  | some (L', a') => some (z.under (push (4 * a' + 3) 1 L'))
  | none => none

section
variable (ask : Nat → Runs → Ans)

/-- A in front of the digit `a + 1`. -/
def needA (L : Runs) (a : Nat) (U : Runs) : Option RFr :=
  match ask (1 <<< a) U with
  | .done V => some (.e L 1 (push (4 * a + 5) 1 V))
  | .fail v z => fall v z L a
  | .stop => none

/-- E in front of the digit `a` and the gaps `L`, the first of them at least 3. -/
def needE (L : Runs) (a : Nat) (U : Runs) : Option RFr :=
  let T := wants lots L a 0
  match ask T U with
  | .done V =>
    let r := eat lots T L a 0
    if r.2.2 = T then some (.e r.1 1 (push (4 * r.2.1 + 1) 1 V)) else none
  | .fail v z =>
    let r := eat lots v L a 0
    if r.2.2 ≤ v then
      match r.1 with
      | (g + 4, c + 1) :: M => fall (v - r.2.2) z (push g 1 (push (g + 4) c M)) r.2.1
      | _ => none
    else none
  | .stop => none

/-- E in front of the digit `a`, a gap 0, a gap `g` and the gaps `M`. -/
def need0 (g : Nat) (M : Runs) (a : Nat) (U : Runs) : Option RFr :=
  let m := g / 4
  match ask (1 <<< (a + m) - 1 <<< a) U with
  | .done V => some (.e (push 0 1 (push (g - 4 * m) 1 M)) 1 (push (4 * (a + m) + 1) 1 V))
  | .fail v z =>
    let m := (v >>> a + 1).log2
    let t := 1 <<< (a + m) - 1 <<< a
    if t ≤ v ∧ 4 * m + 4 ≤ g then fall (v - t) z (push 0 1 (push (g - 4 * m - 4) 1 M)) (a + m) else none
  | .stop => none

/-- A move that does not look behind the gaps of the frame. -/
def move (f : RFr) : Option RFr :=
  match f with
  | .a L (p + 1) R => some (.a (push 0 (p + 1) L) 0 R)
  | .a L 0 R =>
    match pop R with
    | some (b, U) =>
      if b % 4 = 1 ∧ 5 ≤ b then
        match needA ask L (b / 4 - 1) U with
        | some h => some h
        | none => S.loc f
      else S.loc f
    | none => S.loc f
  | .e ((0, c + 2) :: M) k R => some (.e (push 0 (c % 2) M) 1 (push 1 (c / 2) (push k 1 R)))
  | .e ((g, c) :: M) 1 R =>
    match pop R with
    | some (x, U) =>
      if g = 3 ∧ x % 4 ≠ 1 then some (.e M 1 (push (x + 4 * c) 1 U))
      else if 3 ≤ g ∧ x % 4 = 1 then
        match needE ask ((g, c) :: M) (x / 4) U with
        | some h => some h
        | none => S.loc f
      else if g = 0 ∧ c = 1 ∧ x % 4 = 1 then
        match pop M with
        | some (h, N) =>
          if 4 ≤ h then
            match need0 ask h N (x / 4) U with
            | some h => some h
            | none => S.loc f
          else S.loc f
        | none => S.loc f
      else S.loc f
    | none => S.loc f
  | _ => S.loc f

/-- Moves as long as the gaps of the frame are enough to know them. -/
def run1 : Nat → RFr → RFr
  | 0, f => f
  | n + 1, f =>
    match move ask f with
    | some g => run1 n g
    | none => f

end

/-- The trip after `i` of `n` ended in `z`: back at the word, or outside. -/
def goOn (ask : Nat → Nat → Runs → Ans) (j n i : Nat) : RFr → Ans
  | .e [] 1 R =>
    match pop R with
    | some (1, V) => ask (j + i + 1) (n - (i + 1)) V
    | _ => .fail (j + i) (.e [] 1 R)
  | z => .fail (j + i) z

/-- `n` trips over a word, when `j` were counted before; the first argument is fuel. -/
def ask : Nat → Nat → Nat → Runs → Ans
  | 0, _, _, _ => .stop
  | fuel + 1, j, n, U =>
    if n = 0 then .done U else
      let one := fun x s => goOn (ask fuel) j n 0 (run1 (ask fuel 0) lots (.a (push 0 (3 + x) []) 0 s))
      match pop U with
      | none => one 0 []
      | some (x, s) =>
        if x % 4 = 1 then
          let d := x / 4
          let q := n >>> d
          let z := zeroRun s
          if q ≠ 0 ∧ 2 ≤ z.1 then
            let i := min (z.1 / 2) (q + 1).log2
            let c := 1 <<< (d + i) - 1 <<< d
            if c ≤ n then ask fuel (j + c) (n - c) (push (4 * (d + i) + 1) 1 (push 1 (z.1 - 2 * i) z.2)) else .stop
          else
            match pop s with
            | none => one x s
            | some (y, s₁) =>
              if y = 1 then
                match pop s₁ with
                | none => one x s
                | some (w, r) =>
                  if q ≠ 0 then ask fuel (j + 1 <<< d) (n - 1 <<< d) (push (x + w + 3) 1 r)
                  else ask fuel (j + 1) (n - 1) (push 1 (2 * d) (push (w + 4) 1 r))
              else if y % 4 = 1 then
                let c := y / 4 - 1
                let m := n - q <<< d
                match ask fuel 0 ((if m = 0 then q else q + 1) <<< c) s₁ with
                | .done s' =>
                  if m = 0 then .done (push x 1 (push y 1 s'))
                  else ask fuel (j + (q <<< d + 1)) (m - 1) (push 1 (2 * d + 1) (push y 1 s'))
                | .fail v z =>
                  let i := v >>> c
                  if i <<< d < n ∧ i <<< c ≤ v then
                    match fall (v - i <<< c) z (push 0 (3 + x) []) c with
                    | some f => goOn (ask fuel) j n (i <<< d) (run1 (ask fuel 0) lots f)
                    | none => .stop
                  else .stop
                | .stop => .stop
              else one x s
        else one x s

theorem fall_sound {v a : Nat} {z g : RFr} {L : Runs} (h : fall v z L a = some g) {U w : List Nat} (hU : Trips v U w)
    (hz : Exits w z) (X : List Nat) : Reach (v + 1) (.a (ex L ++ X) 0 ((4 * a + 5) :: U)) (g.on X) := by
  unfold fall at h
  split at h
  · next L' a' hd' =>
    cases h
    have h1 := desc_sound X _ _ _ _ _ _ hd' U w hU
    have h2 : Reach 1 (.a (ex L' ++ X) 0 ((4 * a' + 5) :: w)) (.a ((4 * a' + 3) :: (ex L' ++ X)) (3 + hd w) w.tail) :=
      S.a2 _ _ _
    have h3 := hz ((4 * a' + 3) :: (ex L' ++ X))
    rw [RFr.on_under, ex_push1]
    exact ((h1.trans h2).trans h3).mono (by omega)
  · cases h

section
variable {ask : Nat → Runs → Ans} (hask : ∀ n s, AnsOk 0 n s (ask n s))
include hask

theorem needA_sound {L U : Runs} {a : Nat} {g : RFr} (h : needA ask L a U = some g) (X : List Nat) :
    Reach 0 (.a (ex L ++ X) 0 ((4 * a + 5) :: ex U)) (g.on X) := by
  unfold needA at h
  have ha := hask (1 <<< a) U
  split at h
  · next V hV =>
    cases h
    rw [hV] at ha
    simp only [AnsOk, Nat.shiftLeft_eq, Nat.one_mul] at ha
    simp only [RFr.on, ex_push1]
    exact (exit a _ _ _ ha).mono (Nat.zero_le _)
  · next v z hV =>
    rw [hV] at ha
    obtain ⟨i, w, rfl, _, h1, h2⟩ := ha
    rw [Nat.zero_add] at h
    exact (fall_sound h h1 h2 X).mono (Nat.zero_le _)
  · cases h

theorem needE_sound {L U : Runs} {a : Nat} {g : RFr} (h : needE ask L a U = some g) (X : List Nat) :
    Reach 0 (.e (ex L ++ X) 1 ((4 * a + 1) :: ex U)) (g.on X) := by
  unfold needE at h
  dsimp only at h
  have ha := hask (wants lots L a 0) U
  split at h
  · next V hV =>
    rw [hV] at ha
    obtain ⟨n, h1, h2⟩ := eat_sound X lots (wants lots L a 0) L a 0
    rw [Nat.zero_add] at h1
    split at h
    · next ht =>
      cases h
      simp only [RFr.on, ex_push1]
      exact (h2 _ _ (Trips.cast ha (by omega))).mono (Nat.zero_le _)
    · cases h
  · next v z hV =>
    rw [hV] at ha
    obtain ⟨i, w, rfl, _, h3, h4⟩ := ha
    rw [Nat.zero_add] at h
    obtain ⟨n, h1, h2⟩ := eat_sound X lots i L a 0
    rw [Nat.zero_add] at h1
    generalize eat lots i L a 0 = r at h h1 h2
    obtain ⟨L1, a1, t1⟩ := r
    dsimp only at h h1 h2
    subst h1
    split at h
    · next hv =>
      split at h
      · next g' c M =>
        obtain ⟨W, h5, h6⟩ := Trips.split t1 (h3.cast (Nat.add_sub_cancel' hv).symm)
        have h7 := h2 _ _ h5
        have e : ex ((g' + 4, c + 1) :: M) ++ X = (g' + 4) :: (ex (push (g' + 4) c M) ++ X) := by rw [ex_push]; rfl
        rw [e] at h7
        have h8 := hop g' a1 (ex (push (g' + 4) c M) ++ X) W
        have h9 := fall_sound h h6 h4 X
        rw [ex_push1] at h9
        exact ((h7.trans h8).trans h9).mono (Nat.zero_le _)
      · cases h
    · cases h
  · cases h

theorem need0_sound {g a : Nat} {M U : Runs} {f : RFr} (h : need0 ask g M a U = some f) (X : List Nat) :
    Reach 0 (.e (0 :: g :: (ex M ++ X)) 1 ((4 * a + 1) :: ex U)) (f.on X) := by
  unfold need0 at h
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at h
  have ha := hask (2 ^ (a + g / 4) - 2 ^ a) U
  split at h
  · next V hV =>
    cases h
    rw [hV] at ha
    have h1 := climb0 (g / 4) a (g - 4 * (g / 4)) (ex M ++ X) _ _ ha
    rw [Nat.sub_add_cancel (by omega)] at h1
    simp only [RFr.on, ex_push1, List.cons_append]
    exact h1.mono (Nat.zero_le _)
  · next v z hV =>
    rw [hV] at ha
    obtain ⟨i, w, rfl, _, h3, h4⟩ := ha
    rw [Nat.zero_add] at h
    generalize (i >>> a + 1).log2 = m at h
    split at h
    · next hv =>
      obtain ⟨W, h5, h6⟩ := Trips.split _ (h3.cast (Nat.add_sub_cancel' hv.1).symm)
      have h7 := climb0 m a (g - 4 * m) (ex M ++ X) _ _ h5
      rw [Nat.sub_add_cancel (by omega)] at h7
      have h8 := hop0 (g - 4 * m - 4) (4 * (a + m) + 1) (ex M ++ X) W
      rw [show g - 4 * m - 4 + 4 = g - 4 * m by omega, show 4 + (4 * (a + m) + 1) = 4 * (a + m) + 5 by omega] at h8
      have h9 := fall_sound h h6 h4 X
      simp only [ex_push1, List.cons_append] at h9
      exact ((h7.trans h8).trans h9).mono (Nat.zero_le _)
    · cases h
  · cases h

theorem move_sound {f g : RFr} (h : move ask f = some g) (X : List Nat) : Reach 0 (f.on X) (g.on X) := by
  unfold move at h
  split at h
  · next L p R =>
    cases h
    simp only [RFr.on, ex_push, List.append_assoc]
    exact fill _ _ _
  · next L R =>
    split at h
    · next b U hR =>
      split at h
      · next hb =>
        split at h
        · next hj =>
          cases h
          have := needA_sound hask hj X
          rw [show 4 * (b / 4 - 1) + 5 = b by omega] at this
          simpa only [RFr.on, pop_some hR] using this
        · exact S.loc_ok h X
      · exact S.loc_ok h X
    · exact S.loc_ok h X
  · next c M k R =>
    cases h
    simp only [RFr.on, ex_push, ex, List.append_assoc]
    have h1 := unfill' (c / 2) k (List.replicate (c % 2) 0 ++ (ex M ++ X)) (ex R)
    rw [zeros, ← List.append_assoc, List.replicate_append_replicate, show 2 * (c / 2) + 2 + c % 2 = c + 2 by omega] at h1
    exact h1
  · next g' c M R _ =>
    split at h
    · next x U hR =>
      have jx : ∀ {g : RFr}, x % 4 = 1 → Reach 0 (.e (ex ((g', c) :: M) ++ X) 1 ((4 * (x / 4) + 1) :: ex U)) (g.on X) →
          Reach 0 ((RFr.e ((g', c) :: M) 1 R).on X) (g.on X) := by
        intro g hx h
        rw [show 4 * (x / 4) + 1 = x by omega] at h
        rwa [RFr.on, pop_some hR]
      split at h
      · next hg =>
        obtain ⟨rfl, _⟩ := hg
        cases h
        simp only [RFr.on, ex_push, pop_some hR, ex, List.append_assoc]
        exact hop3s c x (ex M ++ X) (ex U)
      · split at h
        · next hx =>
          split at h
          · next hj => cases h; exact jx hx.2 (needE_sound hask hj X)
          · exact S.loc_ok h X
        · split at h
          · next hx =>
            obtain ⟨rfl, rfl, hx⟩ := hx
            split at h
            · next p N hM =>
              split at h
              · split at h
                · next hj =>
                  cases h
                  refine jx hx ?_
                  have h1 := need0_sound hask hj X
                  rwa [ex, pop_some hM]
                · exact S.loc_ok h X
              · exact S.loc_ok h X
            · exact S.loc_ok h X
          · exact S.loc_ok h X
    · exact S.loc_ok h X
  · exact S.loc_ok h X

theorem run1_sound : ∀ (n : Nat) (f : RFr) (X : List Nat), Reach 0 (f.on X) ((run1 ask n f).on X)
  | 0, _, _ => .refl _
  | n + 1, f, X => by
    unfold run1
    split
    · next hm => exact (move_sound hask hm X).trans (run1_sound n _ X)
    · exact .refl _

end

theorem goOn_ok {ask : Nat → Nat → Runs → Ans} (hask : ∀ j n s, AnsOk j n s (ask j n s)) {j n i : Nat} {s : Runs}
    {w : List Nat} (hi : i < n) (h : Trips i (ex s) w) {z : RFr} (hz : Exits w z) : AnsOk j n s (goOn ask j n i z) := by
  have out : AnsOk j n s (.fail (j + i) z) := ⟨i, w, rfl, hi, h, hz⟩
  unfold goOn
  split
  · next R =>
    split
    · next V hR =>
      have ht : Trip w (ex V) := by
        intro X
        have h1 := hz X
        rwa [RFr.on, pop_some hR] at h1
      have h1 := h.add (Trips.one ht)
      have h2 := hask (j + i + 1) (n - (i + 1)) V
      generalize ask (j + i + 1) (n - (i + 1)) V = r at h2
      cases r with
      | done s' => exact (h1.add h2).cast (by omega)
      | fail v z =>
        obtain ⟨i', w', rfl, h3, h4, h5⟩ := h2
        exact ⟨i + 1 + i', w', by omega, by omega, h1.add h4, h5⟩
      | stop => trivial
    · exact out
  · exact out

/-- Trips made before the rest of the count. -/
theorem AnsOk.after {j n c : Nat} {s s' : Runs} {a : Ans} (h : Trips c (ex s) (ex s')) (hc : c ≤ n)
    (ha : AnsOk (j + c) (n - c) s' a) : AnsOk j n s a := by
  cases a with
  | done V => exact (h.add ha).cast (by omega)
  | fail v z =>
    obtain ⟨i, w, rfl, h3, h4, h5⟩ := ha
    exact ⟨c + i, w, by omega, by omega, h.add h4, h5⟩
  | stop => trivial

theorem ask_ok : ∀ (fuel j n : Nat) (s : Runs), AnsOk j n s (ask fuel j n s) := by
  intro fuel
  induction fuel with
  | zero => intro j n s; trivial
  | succ fuel ih =>
    intro j n U
    rw [ask]
    split
    · next h0 => subst h0; exact .zero _
    · next h0 =>
      dsimp only
      have one : ∀ (x : Nat) (s : Runs), 3 + hd (ex U) = 3 + x → (ex U).tail = ex s →
          AnsOk j n U (goOn (ask fuel) j n 0 (run1 (ask fuel 0) lots (.a (push 0 (3 + x) []) 0 s))) := by
        intro x s h1 h2
        refine goOn_ok ih (by omega) (.zero _) (fun X => ?_)
        have h3 := run1_sound (ih 0) lots (.a (push 0 (3 + x) []) 0 s) X
        rw [h1, h2]
        have h4 : Reach 1 (.a X (3 + x) (ex s)) (.a (0 :: X) (2 + x) (ex s)) := by
          rw [show 3 + x = 2 + x + 1 by omega]; exact S.fill1 _ _ _
        have h5 := fill (2 + x) (0 :: X) (ex s)
        have e : zeros (2 + x) (0 :: X) = ex (push 0 (3 + x) []) ++ X := by
          rw [ex_push, ex, List.append_nil, zeros, show 3 + x = 2 + x + 1 by omega, List.replicate_succ', List.append_assoc]
          rfl
        rw [e] at h5
        exact ((h4.trans h5).trans h3).mono (by omega)
      split
      · next hU => exact one 0 [] (by rw [pop_none hU]; rfl) (by rw [pop_none hU]; rfl)
      · next x s hx =>
        have eU := pop_some hx
        have ox : AnsOk j n U (goOn (ask fuel) j n 0 (run1 (ask fuel 0) lots (.a (push 0 (3 + x) []) 0 s))) :=
          one x s (by rw [eU]; rfl) (by rw [eU]; rfl)
        split
        · next hx4 =>
          have ex' : x = 4 * (x / 4) + 1 := by omega
          simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul]
          have hp := Nat.two_pow_pos (x / 4)
          have hq : n / 2 ^ (x / 4) ≠ 0 → 2 ^ (x / 4) ≤ n := by
            intro h1
            by_cases h2 : 2 ^ (x / 4) ≤ n
            · exact h2
            · exact absurd (Nat.div_eq_of_lt (by omega)) h1
          split
          · next hz =>
            split
            · next hc =>
              generalize hj : min ((zeroRun s).1 / 2) (n / 2 ^ (x / 4) + 1).log2 = i at hc ⊢
              refine AnsOk.after ?_ hc (ih _ _ _)
              have hle : 2 * i ≤ (zeroRun s).1 := by omega
              have h1 := trips_pairs i (x / 4) (List.replicate ((zeroRun s).1 - 2 * i) 1 ++ ex (zeroRun s).2)
                (fun i z r _ => trips_merge i z r)
              rw [← ex', ones, ← List.append_assoc, List.replicate_append_replicate,
                show 2 * i + ((zeroRun s).1 - 2 * i) = (zeroRun s).1 by omega, ← zeroRun_spec] at h1
              rw [ex_push1, ex_push, eU]
              exact h1
            · trivial
          · split
            · exact ox
            · next y s₁ hy =>
              have es := pop_some hy
              split
              · next hy1 =>
                subst hy1
                split
                · exact ox
                · next w r hw =>
                  have es₁ := pop_some hw
                  split
                  · next hq0 =>
                    refine AnsOk.after ?_ (hq hq0) (ih _ _ _)
                    have h1 := trips_merge (x / 4) w (ex r)
                    rw [← ex'] at h1
                    rw [ex_push1, eU, es, es₁, show x + w + 3 = 4 * (x / 4) + 4 + w by omega]
                    exact h1
                  · refine AnsOk.after (Trips.one ?_) (by omega) (ih _ _ _)
                    have h1 := trip_zero (x / 4) w (ex r)
                    rw [← ex'] at h1
                    rw [ex_push, ex_push1, eU, es, es₁]
                    exact h1
              · split
                · next hy1 hy4 =>
                  have ey : y = 4 * (y / 4 - 1) + 5 := by omega
                  have hdm := Nat.div_mul_le_self n (2 ^ (x / 4))
                  have ha := ih 0 ((if n - n / 2 ^ (x / 4) * 2 ^ (x / 4) = 0 then n / 2 ^ (x / 4)
                    else n / 2 ^ (x / 4) + 1) * 2 ^ (y / 4 - 1)) s₁
                  have pass : ∀ (k : Nat) (w : List Nat), Trips (k * 2 ^ (y / 4 - 1)) (ex s₁) w →
                      Trips (k * 2 ^ (x / 4)) (ex U) (x :: y :: w) := by
                    intro k w h
                    have h1 := trips_pass_many (x / 4) (y / 4 - 1) k _ _ h
                    rwa [← ex', ← ey, ← es, ← eU] at h1
                  split
                  · next s' hs =>
                    rw [hs] at ha
                    split
                    · next hm =>
                      rw [ite_eq_left hm] at ha
                      have h1 := pass _ _ ha
                      rw [AnsOk, ex_push1, ex_push1]
                      exact h1.cast (by omega)
                    · next hm =>
                      rw [ite_eq_right hm] at ha
                      obtain ⟨w, h1, h2⟩ := Trips.split _ (Trips.cast ha (Nat.succ_mul _ _))
                      have h4 := trip_succ (x / 4) (y / 4 - 1) w (ex s') h2
                      rw [← ex', ← ey] at h4
                      have h5 := (pass _ _ h1).add (Trips.one h4)
                      have h6 := ih (j + (n / 2 ^ (x / 4) * 2 ^ (x / 4) + 1)) (n - n / 2 ^ (x / 4) * 2 ^ (x / 4) - 1)
                        (push 1 (2 * (x / 4) + 1) (push y 1 s'))
                      refine AnsOk.after (c := n / 2 ^ (x / 4) * 2 ^ (x / 4) + 1) ?_ (by omega) (by rwa [Nat.sub_sub] at h6)
                      rw [ex_push, ex_push1]
                      exact h5
                  · next v z hs =>
                    rw [hs] at ha
                    obtain ⟨v, w, rfl, _, h1, h2⟩ := ha
                    rw [Nat.zero_add]
                    generalize v / 2 ^ (y / 4 - 1) = i
                    split
                    · next hi =>
                      split
                      · next f hf =>
                        obtain ⟨w₁, h3, h4⟩ := Trips.split _ (h1.cast (Nat.add_sub_cancel' hi.2).symm)
                        refine goOn_ok ih hi.1 (pass _ _ h3) (fun X => ?_)
                        have h5 := run1_sound (ih 0) lots f X
                        have h6 := fall_sound hf h4 h2 X
                        have h7 := fill (3 + x) X (y :: w₁)
                        rw [ex_push, ex, List.append_nil, ← ey] at h6
                        exact ((h7.trans h6).trans h5).mono (by omega)
                      · trivial
                    · trivial
                  · trivial
                · exact ox
        · exact ox

/-! ## The run from blank tape -/

/-- E in front of the digit `a` beyond the last gap: it goes up as long as the word behind it answers. -/
def up (L : Runs) (a : Nat) (U : Runs) : Option (RFr × Nat) :=
  let m := a + 4096
  let T := 1 <<< (a + m) - 1 <<< a
  match ask lots 0 T U with
  | .done V => some (.e L 1 (push (4 * (a + m) + 1) 1 V), T)
  | .fail v z =>
    let m := (v >>> a + 1).log2
    let t := 1 <<< (a + m) - 1 <<< a
    if t ≤ v then (fall (v - t) z L (a + m)).map fun f => (f, v) else none
  | .stop => none

/-- Moves until the gaps are used up, and one move beyond the last gap. -/
def lap (f : RFr) : Option (RFr × Nat) :=
  let z := run1 (ask lots 0) lots f
  match z with
  | .e L 1 R =>
    match pop R with
    | some (x, U) =>
      if x % 4 = 1 ∧ (L.isEmpty ∨ L = [(0, 1)]) then up L (x / 4) U else (S.fin z).map fun f => (f, 0)
    | none => (S.fin z).map fun f => (f, 0)
  | _ => (S.fin z).map fun f => (f, 0)

theorem up_sound {L U : Runs} {a n : Nat} {f : RFr} (hL : ex L = [] ∨ ex L = [0]) (h : up L a U = some (f, n)) :
    Reach n (.e (ex L) 1 ((4 * a + 1) :: ex U)) (f.on []) := by
  unfold up at h
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at h
  have ha := ask_ok lots 0 (2 ^ (a + (a + 4096)) - 2 ^ a) U
  split at h
  · next V hV =>
    cases h
    rw [hV] at ha
    simp only [RFr.on, ex_push1, List.append_nil]
    exact climb_inf hL _ _ _ _ ha
  · next v z hV =>
    rw [hV] at ha
    obtain ⟨i, w, rfl, _, h1, h2⟩ := ha
    rw [Nat.zero_add] at h
    split at h
    · next hv =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      cases h
      obtain ⟨W, h3, h4⟩ := Trips.split _ (h1.cast (Nat.add_sub_cancel' hv).symm)
      have h5 := climb_inf hL _ _ _ _ h3
      have h6 := hop_inf hL (a + (n >>> a + 1).log2) W
      have h7 := fall_sound hg h4 h2 []
      rw [List.append_nil] at h7
      exact ((h5.trans h6).trans h7).mono (by omega)
    · cases h
  · cases h

theorem lap_sound {f g : RFr} {n : Nat} (h : lap f = some (g, n)) : Reach n (f.on []) (g.on []) := by
  have h1 := run1_sound (ask_ok lots 0) lots f []
  unfold lap at h
  dsimp only at h
  generalize run1 (ask lots 0) lots f = z at h h1
  have hf : (S.fin z).map (fun f => (f, 0)) = some (g, n) → Reach n (f.on []) (g.on []) := by
    intro h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨g', h2, h3⟩ := h
    cases h3
    exact h1.trans (S.fin_ok h2)
  split at h
  · next L R =>
    split at h
    · next x U hR =>
      split at h
      · next hx =>
        have hL : ex L = [] ∨ ex L = [0] := by
          rcases hx.2 with h2 | h2
          · rw [List.isEmpty_iff] at h2; subst h2; exact .inl rfl
          · subst h2; exact .inr rfl
        have h2 := up_sound hL h
        rw [show 4 * (x / 4) + 1 = x by omega] at h2
        rw [RFr.on, pop_some hR, List.append_nil] at h1
        exact (h1.trans h2).mono (by omega)
      · exact hf h
    · exact hf h
  · exact hf h

/-- `k` laps; `t` counts machine steps from below. -/
def go : Nat → RFr → Nat → Option Nat
  | 0, _, t => some t
  | k + 1, f, t =>
    match lap f with
    | some (g, n) => go k g (t + n)
    | none => none

theorem go_sound : ∀ (k : Nat) (f : RFr) (t t' : Nat), go k f t = some t' → ∃ g n, t' = t + n ∧ Reach n (f.on []) g
  | 0, f, t, t', h => by cases h; exact ⟨f.on [], 0, rfl, .refl _⟩
  | k + 1, f, t, t', h => by
    unfold go at h
    split at h
    · next g n hj =>
      obtain ⟨g', n', h1, h2⟩ := go_sound k g _ _ h
      exact ⟨g', n + n', by omega, (lap_sound hj).trans h2⟩
    · cases h

/-- `k` laps from the frame `f` count at least `2^T` steps. -/
def reaches (f : RFr) (k T : Nat) : Bool :=
  match go k f 0 with
  | some t => decide (T ≤ t.log2 ∧ t ≠ 0)
  | none => false

theorem reach_of_reaches {f : RFr} {k T : Nat} (h : reaches f k T = true) : ∃ g, Reach (2 ^ T) (f.on []) g := by
  unfold reaches at h
  split at h
  · next t ht =>
    obtain ⟨hT, h0⟩ := of_decide_eq_true h
    obtain ⟨g, n, h1, h2⟩ := go_sound k f 0 t ht
    have h5 : 2 ^ T ≤ t := Nat.le_trans (Nat.pow_le_pow_right (by omega) hT) (Nat.log2_self_le h0)
    exact ⟨g, h2.mono (by omega)⟩
  · cases h

end TM.DW
