import TM.MovingShield
import Walls

/-!
# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---: the head cannot halt before it comes back to the first word

After its trip into the first word of the tape the head runs back to the right in state D, over blocks of pairs
`(10)^b 00 (10)^b' 00 ...`, and it turns left again only near a block of zero pairs.  Here the tape is read two cells at a
time: a pair of cells is `0 = 00`, `1 = 10`, `2 = 01` or `3 = 11`.  Entering a pair, the head leaves it again within a few steps,
to the left in state A or E or to the right (`fromL`, `fromR`), and the only halts are F on `10` or `11` and B on `11`
from the left, and F on `01` or `11` from the right.

`cases374` is a finite list of cases: direction, state, the two pairs left of the head, the three pairs right of it, and whether
there is a `01` further right.  `third` lists the pairs that can stand to the left of two given ones.  `cases_ok` checks that
the list is closed and that none of its cases halts.  To the right there may be any pairs `10` and `00`, in any order and for ever,
so this covers all blocks, the last one and the blank tape behind it, and also the cycles that follow.

* `way_back`: start in state D with `X 0000` to the left, for any tape `X`, and only pairs `10` and `00` to the right.  If the
  machine halts, then the head came back before that to within two cells of `X`.
* `never_halts`: with blank tape to the left it never halts.
* `after_trip`: the same for the tapes of `Walls.lean`, after a trip into the first word and in front of any blocks.

Kernel only.
-/

namespace H70977

open TM

/-! ### Pairs of cells -/

/-- Left and right cell of a pair. -/
def cl (p : Nat) : Bool := p == 1 || p == 3
def cr (p : Nat) : Bool := p == 2 || p == 3

/-- A pair on the tape to the left (nearest cell first) and to the right of the head. -/
def pl (p : Nat) (s : Tape) : Tape := cons (cr p) (cons (cl p) s)
def pr (p : Nat) (s : Tape) : Tape := cons (cl p) (cons (cr p) s)

/-- The head enters a pair from the left: does it leave to the left, in which state, and what it leaves behind. -/
def fromL : St → Nat → Option (Bool × St × Nat)
  | .A, 0 => some (false, .C, 3)
  | .A, 1 => some (true, .E, 0)
  | .A, 2 => some (false, .F, 1)
  | .A, 3 => some (true, .E, 2)
  | .B, 0 => some (false, .D, 1)
  | .B, 1 => some (false, .A, 2)
  | .B, 2 => some (false, .B, 1)
  | .C, 0 => some (false, .E, 2)
  | .C, 1 => some (false, .C, 2)
  | .C, 2 => some (false, .C, 0)
  | .C, 3 => some (false, .F, 0)
  | .D, 0 => some (true, .E, 2)
  | .D, 1 => some (false, .D, 0)
  | .D, 2 => some (true, .E, 0)
  | .D, 3 => some (false, .B, 0)
  | .E, 0 => some (true, .A, 1)
  | .E, 1 => some (true, .A, 0)
  | .E, 2 => some (true, .A, 3)
  | .E, 3 => some (true, .A, 2)
  | .F, 0 => some (false, .B, 3)
  | .F, 2 => some (true, .A, 0)
  | _, _ => none

/-- The head enters a pair from the right. -/
def fromR : St → Nat → Option (Bool × St × Nat)
  | .A, 0 => some (false, .B, 2)
  | .A, 1 => some (false, .B, 3)
  | .A, 2 => some (true, .A, 1)
  | .A, 3 => some (true, .A, 0)
  | .E, 0 => some (false, .F, 1)
  | .E, 1 => some (true, .E, 2)
  | .E, 2 => some (false, .C, 3)
  | .E, 3 => some (true, .E, 0)
  | _, _ => none

/-- The head is at the left cell of a pair (`right` side `r`), or it has just gone left, to the right cell of the pair `p`. -/
def atL (q : St) (l r : Tape) : Config := ⟨l, r, q⟩
def atR (q : St) (p : Nat) (l r : Tape) : Config := ⟨cons (cl p) l, cons (cr p) r, q⟩

theorem fromL_right {q q' : St} {p w : Nat} (h : fromL q p = some (false, q', w)) (l r : Tape) :
    ∃ m, 0 < m ∧ steps m (atL q l (pr p r)) = some (atL q' (pl w l) r) := by
  unfold fromL at h
  split at h <;> cases h <;> first
    | exact ⟨2, by decide, rfl⟩
    | exact ⟨4, by decide, rfl⟩
    | exact ⟨6, by decide, rfl⟩

theorem fromL_left {q q' : St} {p w : Nat} (h : fromL q p = some (true, q', w)) (a : Nat) (l r : Tape) :
    ∃ m, 0 < m ∧ steps m (atL q (pl a l) (pr p r)) = some (atR q' a l (pr w r)) := by
  unfold fromL at h
  split at h <;> cases h <;> first
    | exact ⟨1, by decide, rfl⟩
    | exact ⟨3, by decide, rfl⟩
    | exact ⟨5, by decide, rfl⟩

theorem fromR_right {q q' : St} {p w : Nat} (h : fromR q p = some (false, q', w)) (l r : Tape) :
    ∃ m, 0 < m ∧ steps m (atR q p l r) = some (atL q' (pl w l) r) := by
  unfold fromR at h
  split at h <;> cases h <;> first
    | exact ⟨1, by decide, rfl⟩
    | exact ⟨3, by decide, rfl⟩
    | exact ⟨5, by decide, rfl⟩

theorem fromR_left {q q' : St} {p w : Nat} (h : fromR q p = some (true, q', w)) (a : Nat) (l r : Tape) :
    ∃ m, 0 < m ∧ steps m (atR q p (pl a l) r) = some (atR q' a l (pr w r)) := by
  unfold fromR at h
  split at h <;> cases h <;> first
    | exact ⟨2, by decide, rfl⟩
    | exact ⟨4, by decide, rfl⟩
    | exact ⟨6, by decide, rfl⟩

/-! ### The finite list -/

def St.num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- A case as one number: direction (to the left?), state, pairs `a`, `b` left of the head (nearest first), pairs `x`, `y`, `z`
right of it, and whether there is a `01` behind them. -/
def code (d : Bool) (q : St) (a b x y z : Nat) (g : Bool) : Nat :=
  x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat

def cases374 : List Nat :=
  [768, 769, 772, 773, 784, 785, 788, 789, 1796, 1812, 2432, 2436, 2448, 2452, 2496, 2528, 2688, 2689, 2690, 2692,
   2693, 2694, 2696, 2698, 2704, 2705, 2706, 2708, 2709, 2710, 2712, 2714, 2720, 2722, 2728, 2730, 2752, 2754, 2760,
   2762, 2784, 2786, 2792, 2794, 2944, 2948, 2954, 2960, 2961, 2964, 2970, 2976, 2978, 2984, 2986, 3008, 3010, 3016,
   3018, 3040, 3042, 3048, 3050, 3714, 3718, 3720, 3722, 3730, 3734, 3736, 3738, 3744, 3746, 3752, 3754, 3776, 3778,
   3784, 3786, 3808, 3810, 3816, 3818, 3972, 3988, 4992, 4996, 5008, 5012, 5376, 5377, 5380, 5381, 5392, 5393, 5396,
   5397, 5504, 5505, 5508, 5509, 5520, 5521, 5524, 5525, 5888, 5889, 5892, 5893, 5904, 5905, 5908, 5909, 6144, 6145,
   6148, 6149, 6160, 6161, 6164, 6165, 6656, 6657, 6660, 6661, 6672, 6673, 6676, 6677, 6784, 6785, 6786, 6788, 6789,
   6790, 6792, 6794, 6800, 6801, 6802, 6804, 6805, 6806, 6808, 6810, 6816, 6818, 6824, 6826, 6848, 6850, 6856, 6858,
   6880, 6882, 6888, 6890, 7808, 7809, 7812, 7813, 7816, 7818, 7824, 7825, 7828, 7829, 7832, 7834, 7840, 7842, 7848,
   7850, 7872, 7874, 7880, 7882, 7904, 7906, 7912, 7914, 9472, 9473, 9476, 9477, 9488, 9489, 9492, 9493, 9984, 9985,
   9988, 9989, 10000, 10001, 10004, 10005, 10370, 10374, 10386, 10390, 10408, 10432, 10434, 10440, 10464, 10466,
   10472, 10882, 10886, 10898, 10902, 10920, 10944, 10946, 10952, 10976, 10978, 10984, 12416, 12420, 12432, 12436,
   12480, 12512, 12928, 12932, 12944, 12945, 12948, 12992, 13024, 13060, 13076, 13185, 13189, 13201, 13205, 13568,
   13569, 13572, 13573, 13584, 13585, 13588, 13589, 13697, 13701, 13713, 13717, 13956, 13972, 14080, 14081, 14084,
   14085, 14096, 14097, 14100, 14101, 20482, 20486, 20498, 20502, 20520, 20544, 20546, 20552, 20576, 20578, 20584,
   20648, 20672, 20680, 20704, 20712, 20874, 20890, 20898, 20904, 20906, 20928, 20930, 20936, 20938, 20960, 20962,
   20968, 20970, 20994, 20998, 21010, 21014, 21032, 21056, 21058, 21064, 21088, 21090, 21096, 21120, 21122, 21124,
   21126, 21128, 21130, 21136, 21138, 21140, 21142, 21144, 21146, 21152, 21154, 21160, 21162, 21184, 21186, 21192,
   21194, 21216, 21218, 21224, 21226, 21248, 21252, 21264, 21268, 21386, 21402, 21410, 21416, 21418, 21440, 21442,
   21448, 21450, 21472, 21474, 21480, 21482, 22146, 22150, 22152, 22154, 22162, 22166, 22168, 22170, 22176, 22178,
   22184, 22186, 22208, 22210, 22216, 22218, 22240, 22242, 22248, 22250, 22410, 22426, 22434, 22440, 22442, 22464,
   22466, 22472, 22474, 22496, 22498, 22504, 22506]

def has (d : Bool) (q : St) (a b x y z : Nat) (g : Bool) : Bool := cases374.contains (code d q a b x y z g)

/-- Can the pair `c` stand to the left of `b`, `a` (`a` nearest)? -/
def third (a b c : Nat) : Bool := Nat.testBit 12443520541124173963 (a + 4 * b + 16 * c)

/-- What can stand behind three pairs: a pair and whether there is a `01` behind that. -/
def next : Bool → List (Nat × Bool)
  | true => [(2, true), (2, false), (0, true)]
  | false => [(0, false), (1, false)]

/-- Is there a `01` in the pair `z` and what is behind it?  `10` must not stand in front of a `01`. -/
def seen (z : Nat) (g : Bool) : Option Bool :=
  match z with
  | 0 => some g
  | 1 => if g then none else some false
  | 2 => some true
  | _ => none

def goodL (q : St) (a b x y z : Nat) (g : Bool) : Bool :=
  (next g).all fun n =>
    match fromL q x with
    | some (false, q', w) => third w a b && has false q' w a y z n.1 n.2
    | some (true, q', w) => has true q' a b w y z g
    | none => false

def goodR (q : St) (a b x y z : Nat) (g : Bool) : Bool :=
  [0, 1, 2, 3].all fun c => !third a b c ||
    match fromR q a with
    | some (false, q', w) => third w b c && has false q' w b x y z g
    | some (true, q', w) =>
      match seen z g with
      | some g' => has true q' b c w x y g'
      | none => false
    | none => false

def St.ofNum : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

/-- The check for one case, read off its number. -/
def goodCase (c : Nat) : Bool :=
  (if c / 12288 == 1 then goodR else goodL) (St.ofNum (c / 2048 % 6)) (c / 128 % 4) (c / 512 % 4) (c % 4) (c / 4 % 4) (c / 16 % 4)
    (c / 64 % 2 == 1)

theorem cases_ok : cases374.all goodCase = true := by decide +kernel

theorem good_of_has {d : Bool} {q : St} {a b x y z : Nat} {g : Bool} (h : has d q a b x y z g = true) (ha : a < 4) (hb : b < 4)
    (hx : x < 4) (hy : y < 4) (hz : z < 4) : (if d then goodR else goodL) q a b x y z g = true := by
  have h1 := List.all_eq_true.mp cases_ok _ (List.contains_iff_mem.mp h)
  have hq : q.num < 6 := by cases q <;> decide
  have hg : g.toNat < 2 := by cases g <;> decide
  have hd : d.toNat < 2 := by cases d <;> decide
  unfold goodCase code at h1
  rw [show (x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat) / 12288 = d.toNat by omega,
    show (x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat) / 2048 % 6 = q.num by omega,
    show (x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat) / 128 % 4 = a by omega,
    show (x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat) / 512 % 4 = b by omega,
    show (x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat) % 4 = x by omega,
    show (x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat) / 4 % 4 = y by omega,
    show (x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat) / 16 % 4 = z by omega,
    show (x + 4 * y + 16 * z + 64 * g.toNat + 128 * (a + 4 * b) + 2048 * q.num + 12288 * d.toNat) / 64 % 2 = g.toNat by omega,
    show St.ofNum q.num = q by cases q <;> rfl, show (g.toNat == 1) = g by cases g <;> rfl] at h1
  cases d <;> exact h1

/-! ### The two sides of the tape -/

/-- The tape to the left: allowed pairs on top of `X 0000`; `a` is the nearest pair, `b` the next one. -/
inductive LeftOk (X : Tape) : Nat → Nat → Tape → Prop
  | wall : LeftOk X 0 0 (pl 0 (pl 0 X))
  | push {w a b : Nat} {s : Tape} : LeftOk X a b s → third w a b = true → w < 4 → b < 4 → LeftOk X w a (pl w s)

/-- What is under the nearest pair `a`. -/
def Under (X : Tape) (a b : Nat) (l : Tape) : Prop := ∃ c, third a b c = true ∧ c < 4 ∧ LeftOk X b c l

theorem LeftOk.pop {X : Tape} {a b : Nat} {s : Tape} (h : LeftOk X a b s) :
    ∃ l, s = pl a l ∧ (Under X a b l ∨ (a = 0 ∧ b = 0 ∧ l = pl 0 X)) := by
  cases h with
  | wall => exact ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  | push h ht _ hb => exact ⟨_, rfl, .inl ⟨_, ht, hb, h⟩⟩

theorem LeftOk.lt {X : Tape} {a b : Nat} {s : Tape} (h : LeftOk X a b s) : a < 4 ∧ b < 4 := by
  induction h with
  | wall => decide
  | push _ _ hw _ ih => exact ⟨hw, ih.1⟩

/-- The tape to the right: pairs `10` and `00` only (`false`), or pairs `01` and `00`, the last of them a `01`, in front of that. -/
inductive RightOk : Bool → Tape → Prop
  | only {t : Tape} : (∀ i, t (2 * i + 1) = false) → RightOk false t
  | two {g : Bool} {t : Tape} : RightOk g t → RightOk true (pr 2 t)
  | zero {t : Tape} : RightOk true t → RightOk true (pr 0 t)

theorem RightOk.next {g : Bool} {t : Tape} (h : RightOk g t) : ∃ n ∈ next g, ∃ t', t = pr n.1 t' ∧ RightOk n.2 t' := by
  cases h with
  | @only t h =>
    have e : ∀ p, cl p = t 0 → cr p = false → t = pr p (fun i => t (i + 2)) := by
      intro p h0 h1
      funext i
      match i with
      | 0 => exact h0.symm
      | 1 => exact (h 0).trans h1.symm
      | i + 2 => rfl
    have r : RightOk false (fun i => t (i + 2)) := .only fun i => h (i + 1)
    cases h0 : t 0 with
    | false => exact ⟨(0, false), by decide, _, e 0 (by rw [h0]; rfl) rfl, r⟩
    | true => exact ⟨(1, false), by decide, _, e 1 (by rw [h0]; rfl) rfl, r⟩
  | @two g t h => cases g with
    | false => exact ⟨(2, false), by decide, _, rfl, h⟩
    | true => exact ⟨(2, true), by decide, _, rfl, h⟩
  | zero h => exact ⟨(0, true), by decide, _, rfl, h⟩

theorem RightOk.seen {z : Nat} {g g' : Bool} {t : Tape} (h : RightOk g t) (e : seen z g = some g') : RightOk g' (pr z t) := by
  unfold H70977.seen at e
  split at e
  · cases e
    cases g with
    | true => exact .zero h
    | false =>
      cases h with
      | only h => exact .only fun i => by cases i with
        | zero => rfl
        | succ i => exact h i
  · split at e
    · cases e
    · rename_i hg
      cases e
      cases g with
      | true => exact absurd rfl hg
      | false =>
        cases h with
        | only h => exact .only fun i => by cases i with
          | zero => rfl
          | succ i => exact h i
  · cases e; exact .two h
  · cases e

theorem next_lt {g : Bool} : ∀ n ∈ next g, n.1 < 4 := by cases g <;> decide

/-! ### The invariant -/

/-- One of the listed cases, with the head at a pair to its right (`toL = false`) or in the pair `a` to its left. -/
inductive Inv (X : Tape) : Config → Prop
  | right {q : St} {a b x y z : Nat} {g : Bool} {l r : Tape} : LeftOk X a b l → RightOk g r → x < 4 → y < 4 → z < 4 →
      has false q a b x y z g = true → Inv X (atL q l (pr x (pr y (pr z r))))
  | left {q : St} {a b x y z : Nat} {g : Bool} {l r : Tape} : LeftOk X a b (pl a l) → RightOk g r → x < 4 → y < 4 → z < 4 →
      has true q a b x y z g = true → Inv X (atR q a l (pr x (pr y (pr z r))))

/-- The head has come back to the pair of zeros next but one to `X`. -/
def AtWall (X : Tape) (c : Config) : Prop := ∃ q r, c = atR q 0 (pl 0 X) r

theorem fromL_lt {q q' : St} {p w : Nat} {d : Bool} (h : fromL q p = some (d, q', w)) : w < 4 := by
  unfold fromL at h
  split at h <;> cases h <;> decide

theorem fromR_lt {q q' : St} {p w : Nat} {d : Bool} (h : fromR q p = some (d, q', w)) : w < 4 := by
  unfold fromR at h
  split at h <;> cases h <;> decide

theorem pl_inj {a : Nat} {l l' : Tape} (h : pl a l = pl a l') : l = l' := by
  funext i
  exact congrFun h (i + 2)

/-- The head in a pair to its left that is not next to `X`. -/
theorem left_step {X : Tape} {q : St} {a b x y z : Nat} {g : Bool} {l r : Tape} (ha : a < 4) (hu : Under X a b l) (hr : RightOk g r)
    (hx : x < 4) (hy : y < 4) (hz : z < 4) (h : has true q a b x y z g = true) :
    ∃ m c', 0 < m ∧ steps m (atR q a l (pr x (pr y (pr z r)))) = some c' ∧ Inv X c' := by
  obtain ⟨c, h3, hc, hl⟩ := hu
  have hb := hl.lt.1
  have hg := good_of_has h ha hb hx hy hz
  have h1 := List.all_eq_true.mp hg c (by
    have : ∀ c, c < 4 → c ∈ [0, 1, 2, 3] := by decide
    exact this c hc)
  rw [h3] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  split at h1
  · rename_i q' w hq
    rw [Bool.and_eq_true] at h1
    obtain ⟨m, hm, hs⟩ := fromR_right hq l (pr x (pr y (pr z r)))
    exact ⟨m, _, hm, hs, .right (.push hl h1.1 (fromR_lt hq) hc) hr hx hy hz h1.2⟩
  · rename_i q' w hq
    split at h1
    · rename_i g' hs'
      obtain ⟨l', rfl, _⟩ := hl.pop
      obtain ⟨m, hm, hs⟩ := fromR_left hq b l' (pr x (pr y (pr z r)))
      exact ⟨m, _, hm, hs, .left hl (hr.seen hs') (fromR_lt hq) hx hy h1⟩
    · cases h1
  · cases h1

/-- The head at a pair to its right. -/
theorem right_step {X : Tape} {q : St} {a b x y z : Nat} {g : Bool} {l r : Tape} (hl : LeftOk X a b l) (hr : RightOk g r)
    (hx : x < 4) (hy : y < 4) (hz : z < 4) (h : has false q a b x y z g = true) :
    ∃ m c', 0 < m ∧ steps m (atL q l (pr x (pr y (pr z r)))) = some c' ∧ Inv X c' := by
  have hg := good_of_has h hl.lt.1 hl.lt.2 hx hy hz
  obtain ⟨n, hn, r', rfl, hr'⟩ := hr.next
  have h1 := List.all_eq_true.mp hg n hn
  split at h1
  · rename_i q' w hq
    rw [Bool.and_eq_true] at h1
    obtain ⟨m, hm, hs⟩ := fromL_right hq l (pr y (pr z (pr n.1 r')))
    exact ⟨m, _, hm, hs, .right (.push hl h1.1 (fromL_lt hq) hl.lt.2) hr' hy hz (next_lt n hn) h1.2⟩
  · rename_i q' w hq
    obtain ⟨l', rfl, _⟩ := hl.pop
    obtain ⟨m, hm, hs⟩ := fromL_left hq a l' (pr y (pr z (pr n.1 r')))
    exact ⟨m, _, hm, hs, .left hl hr (fromL_lt hq) hy hz h1⟩
  · cases h1

theorem inv_step {X : Tape} {c : Config} (h : Inv X c) : AtWall X c ∨ ∃ m c', 0 < m ∧ steps m c = some c' ∧ Inv X c' := by
  cases h with
  | right hl hr hx hy hz h => exact .inr (right_step hl hr hx hy hz h)
  | left hl hr hx hy hz h =>
    obtain ⟨l', e, hu⟩ := hl.pop
    cases pl_inj e
    rcases hu with hu | ⟨rfl, rfl, rfl⟩
    · exact .inr (left_step hl.lt.1 hu hr hx hy hz h)
    · exact .inl ⟨_, _, rfl⟩

theorem start_cases : ([0, 1].all fun x => [0, 1].all fun y => [0, 1].all fun z => has false .D 0 0 x y z false) = true := by
  decide +kernel

theorem inv_start (X R : Tape) (hR : ∀ i, R (2 * i + 1) = false) : Inv X ⟨pl 0 (pl 0 X), R, .D⟩ := by
  have h01 : ∀ n ∈ next false, n.2 = false ∧ n.1 ∈ [0, 1] := by decide
  obtain ⟨⟨x, g⟩, h1, r1, rfl, k1⟩ := (RightOk.only hR).next
  obtain ⟨e, x01⟩ := h01 _ h1; cases e
  obtain ⟨⟨y, g⟩, h2, r2, rfl, k2⟩ := k1.next
  obtain ⟨e, y01⟩ := h01 _ h2; cases e
  obtain ⟨⟨z, g⟩, h3, r3, rfl, k3⟩ := k2.next
  obtain ⟨e, z01⟩ := h01 _ h3; cases e
  exact .right .wall k3 (next_lt _ h1) (next_lt _ h2) (next_lt _ h3)
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp start_cases x x01) y y01) z z01)

/-! ### The theorems -/

theorem run_or_wall {X : Tape} {c : Config} (h : Inv X c) (n : Nat) :
    (∃ m c', steps m c = some c' ∧ AtWall X c') ∨ ∃ m c', n ≤ m ∧ steps m c = some c' ∧ Inv X c' := by
  induction n with
  | zero => exact .inr ⟨0, c, Nat.le_refl _, rfl, h⟩
  | succ n ih =>
    rcases ih with ih | ⟨m, c', hn, hs, hi⟩
    · exact .inl ih
    · rcases inv_step hi with hw | ⟨k, c'', hk, hs', hi'⟩
      · exact .inl ⟨m, c', hs, hw⟩
      · exact .inr ⟨m + k, c'', by omega, steps_seq H70977.trans hs hs', hi'⟩

theorem not_halts_of_unbounded {c : Config} (h : ∀ n, ∃ m c', n ≤ m ∧ steps m c = some c') : ¬ Halts trans c := by
  rintro ⟨n, c', hn, hh⟩
  obtain ⟨m, c'', hm, hs⟩ := h (n + 1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have := steps_halt trans hn hh k
  rw [show n + 1 + k = n + (k + 1) by omega] at hs
  first
    | exact absurd (hs.symm.trans this) (by simp)
    | (rw [show n + (k + 1) = n + 1 + k by omega] at hs; exact absurd (hs.symm.trans this) (by simp))

/-- **The way back is safe.**  State D, any tape `X` and four zeros to the left, and to the right any pairs `10` and `00` (so every
second cell is 0).  If the machine halts from here, the head came back to the pair of zeros next but one to `X`. -/
theorem way_back (X R : Tape) (hR : ∀ i, R (2 * i + 1) = false) (h : Halts trans ⟨app [false, false, false, false] X, R, .D⟩) :
    ∃ m c', steps m ⟨app [false, false, false, false] X, R, .D⟩ = some c' ∧ AtWall X c' := by
  by_cases hw : ∃ m c', steps m ⟨app [false, false, false, false] X, R, .D⟩ = some c' ∧ AtWall X c'
  · exact hw
  · refine absurd h (not_halts_of_unbounded fun n => ?_)
    rcases run_or_wall (inv_start X R hR) n with h1 | ⟨m, c', h1, h2, _⟩
    · exact absurd h1 hw
    · exact ⟨m, c', h1, h2⟩

theorem pl_blank : pl 0 blank = blank := by
  show cons false (cons false blank) = blank
  rw [cons_false_blank, cons_false_blank]

/-- With blank tape as `X` there is no wall. -/
theorem blank_step {c : Config} (h : Inv blank c) : ∃ m c', 0 < m ∧ steps m c = some c' ∧ Inv blank c' := by
  have hw : LeftOk blank 0 0 (pl 0 blank) := by
    have := @LeftOk.wall blank
    rwa [pl_blank] at this
  cases h with
  | right hl hr hx hy hz h => exact right_step hl hr hx hy hz h
  | left hl hr hx hy hz h =>
    obtain ⟨l', e, hu⟩ := hl.pop
    cases pl_inj e
    rcases hu with hu | ⟨rfl, rfl, rfl⟩
    · exact left_step hl.lt.1 hu hr hx hy hz h
    · exact left_step (by decide) ⟨0, by decide, by decide, hw⟩ hr hx hy hz h

/-- **With nothing on its left the machine never halts**: state D, blank tape to the left, any pairs `10` and `00` to the right. -/
theorem never_halts (R : Tape) (hR : ∀ i, R (2 * i + 1) = false) : ¬ Halts trans ⟨blank, R, .D⟩ := by
  have h0 := inv_start blank R hR
  rw [pl_blank, pl_blank] at h0
  refine not_halts_of_unbounded fun n => ?_
  suffices ∃ m c', n ≤ m ∧ steps m ⟨blank, R, .D⟩ = some c' ∧ Inv blank c' from
    let ⟨m, c', h1, h2, _⟩ := this; ⟨m, c', h1, h2⟩
  induction n with
  | zero => exact ⟨0, _, Nat.le_refl _, rfl, h0⟩
  | succ n ih =>
    obtain ⟨m, c', hn, hs, hi⟩ := ih
    obtain ⟨k, c'', hk, hs', hi'⟩ := blank_step hi
    exact ⟨m + k, c'', by omega, steps_seq H70977.trans hs hs', hi'⟩

/-! ### After a trip into the first word -/

theorem even_pair {R : Tape} (x : Bool) (hR : ∀ i, R (2 * i + 1) = false) : ∀ i, cons x (cons false R) (2 * i + 1) = false
  | 0 => rfl
  | i + 1 => hR i

theorem even_rep {R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (n : Nat) : ∀ i, rep n [true, false] R (2 * i + 1) = false := by
  induction n with
  | zero => exact hR
  | succ n ih => exact even_pair true ih

theorem even_right (bs : List Nat) : ∀ i, right bs (2 * i + 1) = false := by
  induction bs with
  | nil => intro i; rfl
  | cons m bs ih => exact even_pair false (even_rep ih m)

/-- **Only a trip into the first word can halt.**  A trip (`Trip` in `Walls.lean`) ends in state D in front of `n` pairs, with a word
`P` to the left.  If `n ≥ 2` and the machine halts from there, whatever the blocks `bs` are, then the head came back to `P`. -/
theorem after_trip (P : List Bool) (n : Nat) (bs : List Nat) (h : Halts trans (Sym.on ⟨P, [], n + 2, .D⟩ (right bs))) :
    ∃ c, Reach (Sym.on ⟨P, [], n + 2, .D⟩ (right bs)) c ∧ AtWall (app P blank) c := by
  have h1 : steps 4 (Sym.on ⟨P, [], n + 2, .D⟩ (right bs)) =
      some ⟨app [false, false, false, false] (app P blank), rep n [true, false] (right bs), .D⟩ := rfl
  obtain ⟨m, c, hs, hw⟩ := way_back _ _ (even_rep (even_right bs) n) ((halts_iff_of_steps trans h1).mp h)
  exact ⟨c, ⟨_, steps_seq H70977.trans h1 hs⟩, hw⟩

end H70977
