import CWaveLaw
import Stage

/-! # The C-wave ends at an item in phase 2, for 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---

Written by `py/absorb_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

At a change of stage every item is in the last unit of its chain-law step, in phases (a, b) of 1, 2 or 3.  Without a
phase 2 the return is the C-wave of `CWaveLaw.lean`.  Here: in this machine the wave goes no further left than the last
item that has a 2 among its phases.  Seen from the left, that item takes the carry as in an ordinary unit, and so does
every item before it (`chain_absorbs`):

- items after it: rewritten by the C-wave;
- that item: Q becomes 3 - a if b = 2, with a defect at its top digit and in the `01` after it (`topD`); if a = 2 and b is
  not 2, the block `10` before the item and its `11` become the cells `dA`;
- items before it: the chain law, Q becomes 3 - a and P becomes 3 - b, at the same widths.

So at an event whose first item has b = 2, or that has a phase 2 anywhere after the first item, a change of stage is an
ordinary event: one increment of the left words, and the event cell stays (`change_absorbed`).  In the second case
the result is an event of the layout again (`change_absorbed_event`).  Q has at least 2 and P at least 3 digits. -/

namespace H43701
open TM
set_option linter.unusedSimpArgs false

/-! ## Rows (written by `py/rowgen.py`) -/

/-- `A> 0101 x`, nested visits E→C A→F E→C A→D: out in state D, leaving `0001 x'`. The top digit of Q, phase b = 2. -/
theorem w_top2 {x x1 x2 x3 x4 : Tape} (h1 : Vis .E x .C x1) (h2 : Vis .A x1 .F x2) (h3 : Vis .E x2 .C x3) (h4 : Vis .A x3 .D x4) :
    Vis .A (cons false (cons true (cons false (cons true x)))) .D (cons false (cons false (cons false (cons true x4)))) := by
  intro a L
  have s0 : steps 6 ⟨cons a L, cons false (cons true (cons false (cons true x))), .A⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons true (cons false (cons true (cons a L))))
  have s1 : steps 1 ⟨cons true (cons false (cons true (cons a L))), cons false x1, .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons true (cons false (cons true (cons a L))))
  have s2 : steps 1 ⟨cons true (cons false (cons true (cons a L))), cons false x2, .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x2, .E⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons true (cons false (cons true (cons a L))))
  have s3 : steps 1 ⟨cons true (cons false (cons true (cons a L))), cons false x3, .C⟩ = some ⟨cons false (cons true (cons false (cons true (cons a L)))), x3, .A⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons false (cons true (cons a L))))
  have s4 : steps 4 ⟨cons true (cons false (cons true (cons a L))), cons false x4, .D⟩ = some ⟨L, cons a (cons false (cons false (cons false (cons true x4)))), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (s4))))))))⟩

/-- `B> 11 x`, nested visits A→D E→C A→E: out in state D, leaving `00 x'`. The block 11 of an item in phase a = 2. -/
theorem w_item_a2 {x x1 x2 x3 : Tape} (h1 : Vis .A x .D x1) (h2 : Vis .E x1 .C x2) (h3 : Vis .A x2 .E x3) :
    Vis .B (cons true (cons true x)) .D (cons false (cons false x3)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons true x), .B⟩ = some ⟨cons false (cons false (cons a L)), x, .A⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons false (cons a L))
  have s1 : steps 3 ⟨cons false (cons a L), cons false x1, .D⟩ = some ⟨cons false (cons true (cons a L)), x1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons true (cons a L))
  have s2 : steps 1 ⟨cons true (cons a L), cons false x2, .C⟩ = some ⟨cons false (cons true (cons a L)), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons true (cons a L))
  have s3 : steps 2 ⟨cons true (cons a L), cons false x3, .E⟩ = some ⟨L, cons a (cons false (cons false x3)), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (s3))))))⟩

/-- `E> 10 x`, nested visits B→D B→C: out in state A, leaving `10 x'`. The block 10 before that item. -/
theorem w_E_10_a2 {x x1 x2 : Tape} (h1 : Vis .B x .D x1) (h2 : Vis .B x1 .C x2) :
    Vis .E (cons true (cons false x)) .A (cons true (cons false x2)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons false x), .E⟩ = some ⟨cons true (cons false (cons a L)), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons a L))
  have s1 : steps 5 ⟨cons false (cons a L), cons true x1, .D⟩ = some ⟨cons true (cons false (cons a L)), x1, .B⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 true (cons false (cons a L))
  have s2 : steps 2 ⟨cons false (cons a L), cons true x2, .C⟩ = some ⟨L, cons a (cons true (cons false x2)), .A⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (s2))))⟩

/-- `B> 10 x`, nested visits B→D B→C: out in state A, leaving `10 x'`. The block 10 before that item. -/
theorem w_B_10_a2 {x x1 x2 : Tape} (h1 : Vis .B x .D x1) (h2 : Vis .B x1 .C x2) :
    Vis .B (cons true (cons false x)) .A (cons true (cons false x2)) := by
  intro a L
  have s0 : steps 4 ⟨cons a L, cons true (cons false x), .B⟩ = some ⟨cons true (cons false (cons a L)), x, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 true (cons false (cons a L))
  have s1 : steps 5 ⟨cons false (cons a L), cons true x1, .D⟩ = some ⟨cons true (cons false (cons a L)), x1, .B⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 true (cons false (cons a L))
  have s2 : steps 2 ⟨cons false (cons a L), cons true x2, .C⟩ = some ⟨L, cons a (cons true (cons false x2)), .A⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (s2))))⟩

/-! ## An item with b = 2 -/

/-- What the top digit of Q, the block `01` and P = 0 1^(m+2) become: six cells, then P. -/
def topD (m : Nat) (T' : Tape) : Tape := app [false, false, false, true, false, true] (rep (m + 3) [false, false, true, false] T')

/-- The top digit after one more increment of the word below it. -/
def topD1 (m : Nat) (T' : Tape) : Tape := app [false, true, false, true, false, true] (rep (m + 3) [false, false, true, false] T')

theorem topD_E (m : Nat) (T' : Tape) : Vis .E (topD m T') .C (topD m T') := v_E_00_none
theorem topD_A (m : Nat) (T' : Tape) : Vis .A (topD m T') .D (topD1 m T') := v_A_00_none

/-- The block `01`, then P in phase b = 2, then `T`. -/
def pTwo (m : Nat) (T : Tape) : Tape := app [false, true, true, false, false, false] (rep (m + 2) [true, false, true, false] T)

section
variable {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T')))
include hT

/-- The top digit of Q in phase b = 2: out in D, as at an ordinary wrap. -/
theorem top_absorbs (m : Nat) : Vis .A (app [false, true, false, true] (pTwo m T)) .D (topD m T') :=
  w_top2 v_E_01_none (v_A_01_EaBc l_p_E_0 (pwave_B hT (m + 2))) v_E_00_none v_A_00_none

/-- Q all ones: it wraps, as in the chain law. -/
theorem ones_absorb (n m : Nat) :
    Vis .A (rep n [false, true, false, true] (app [false, true, false, true] (pTwo m T))) .D
      (rep n [false, false, false, true] (topD m T')) := by
  induction n with
  | zero => exact top_absorbs hT m
  | succ n ih =>
    refine l_q_A_1d ?_ ih
    cases n with
    | zero => exact v_E_01_none
    | succ n => exact v_E_01_none
end

theorem zeros_E (n m : Nat) (T' : Tape) :
    Vis .E (rep n [false, false, false, true] (topD m T')) .C (rep n [false, false, false, true] (topD m T')) := by
  cases n with
  | zero => exact topD_E m T'
  | succ n => exact v_E_00_none

theorem ones_E (n m : Nat) (T : Tape) :
    Vis .E (rep n [false, true, false, true] (app [false, true, false, true] (pTwo m T))) .C
      (rep n [false, true, false, true] (app [false, true, false, true] (pTwo m T))) := by
  cases n with
  | zero => exact v_E_01_none
  | succ n => exact v_E_01_none

/-- One increment of a word of n zeros below the top. -/
def zeros1 (n m : Nat) (T' : Tape) : Tape :=
  match n with
  | 0 => topD1 m T'
  | n + 1 => app [false, true, false, true] (rep n [false, false, false, true] (topD m T'))

theorem zeros_A (n m : Nat) (T' : Tape) : Vis .A (rep n [false, false, false, true] (topD m T')) .D (zeros1 n m T') := by
  cases n with
  | zero => exact topD_A m T'
  | succ n => exact l_q_A_0

inductive Px where
  | one | two | three
  deriving DecidableEq

def qx : Px → Nat → List Bool
  | .one, w => List.replicate (w + 2) true
  | .two, w => false :: List.replicate (w + 1) true
  | .three, w => true :: false :: List.replicate w true

def pxs : Px → Nat → List Bool
  | .one, m => List.replicate (m + 3) true
  | .two, m => false :: List.replicate (m + 2) true
  | .three, m => true :: false :: List.replicate (m + 1) true

/-- `11 [Q] 01 [P]` in the phases a, b, then `T`. -/
def itemX (a b : Px) (w m : Nat) (T : Tape) : Tape :=
  app [true, true] (enc qd (qx a w) (app [false, true] (enc pd (pxs b m) T)))

/-- The item after its unit, b = 2: Q is 3 - a, with the defect at its top. -/
def outB : Px → Nat → Nat → Tape → Tape
  | .one, w, m, T' => app [true, true, false, false, false, true] (zeros1 w m T')
  | .two, w, m, T' => app [true, true, false, true, false, true] (rep w [false, false, false, true] (topD m T'))
  | .three, w, m, T' => app [true, true] (rep (w + 1) [false, false, false, true] (topD m T'))

theorem pTwo_eq (m : Nat) (T : Tape) : app [false, true] (enc pd (pxs .two m) T) = pTwo m T := by
  simp only [pxs, enc, enc_p1, pTwo, pd]; rfl

section
variable {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T')))
include hT

/-- **An item with b = 2 takes the carry as an ordinary unit**, whatever its a, although the wave comes back to it. -/
theorem item_b2 (a : Px) (w m : Nat) : UD (itemX a .two w m T) (outB a w m T') := by
  unfold itemX
  rw [pTwo_eq]
  cases a with
  | one =>
    have e : enc qd (qx .one w) (pTwo m T) = rep (w + 1) [false, true, false, true] (app [false, true, false, true] (pTwo m T)) := by
      simp only [qx, enc_q1]; exact (rep_app_comm (w + 1) _ _).symm
    rw [e]
    exact ud_d (ones_absorb hT (w + 1) m) v_E_00_none l_q_A_0 v_E_01_none (l_q_A_1d (zeros_E w m T') (zeros_A w m T'))
  | two =>
    have e : enc qd (qx .two w) (pTwo m T) = app [false, false, false, true]
        (rep w [false, true, false, true] (app [false, true, false, true] (pTwo m T))) := by
      simp only [qx, enc, enc_q1, qd]; rw [← rep_app_comm]
    rw [e]
    exact ud_d l_q_A_0 v_E_01_none (l_q_A_1d (ones_E w m T) (ones_absorb hT w m)) v_E_00_none l_q_A_0
  | three =>
    have e : enc qd (qx .three w) (pTwo m T) = app [false, true, false, true, false, false, false, true]
        (rep w [false, true, false, true] (pTwo m T)) := by
      simp only [qx, enc, enc_q1, qd]; rfl
    have e2 : app [false, true, false, true, false, true, false, true] (rep w [false, true, false, true] (pTwo m T)) =
        rep (w + 1) [false, true, false, true] (app [false, true, false, true] (pTwo m T)) := by
      rw [rep_app_comm]; rfl
    have h3 := ones_absorb hT (w + 1) m
    have b3 := ones_E (w + 1) m T
    rw [← e2] at h3 b3
    rw [e]
    exact ud_d (l_q_A_1d v_E_00_none l_q_A_0) v_E_00_none l_q_A_0 b3 h3
end

/-! ## An item with a = 2 and b = 1 or 3 -/

/-- The item after the wave, from its Q on. -/
def outA : Ph → Nat → Nat → Tape → Tape
  | .one, w, m, T' => rep (w + 2) [false, true, false, false] (app [false, true, false, true, true, false]
      (rep (m + 2) [false, false, true, false] T'))
  | .three, w, m, T' => rep (w + 1) [false, true, false, false] (app [false, true, false, true, true, false, false, false, true, false, true, false, true, false]
      (rep (m + 1) [false, false, true, false] T'))

def ofPh : Ph → Px
  | .one => .one
  | .three => .three

section
variable {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T')))
include hT

theorem item_a2 (b : Ph) (w m : Nat) : Vis .B (itemX .two (ofPh b) w m T) .D (cons false (cons false (outA b w m T'))) := by
  cases b with
  | one =>
    have h := w_item_a2 v_A_00_none v_E_01_none (qwave1 hT (w + 1) (m + 2))
    simp only [itemX, ofPh, qx, pxs, enc, enc_q1, enc_p1, qd]
    exact h
  | three =>
    have h := w_item_a2 v_A_00_none v_E_01_none (qwave3' hT w m)
    simp only [itemX, ofPh, qx, pxs, enc, enc_q1, enc_p1, qd, pd]
    exact h

/-- **An item with a = 2 and b not 2**: the P word before it sees an ordinary increment; the block `10` before the item
and the item's `11` become other cells. -/
theorem ps_a2 (b : Ph) (w m : Nat) :
    PS (app [true, false] (itemX .two (ofPh b) w m T)) (app [true, false, true, false] (outA b w m T')) :=
  ⟨w_E_10_a2 (item_a2 hT b w m) v_B_00_none, w_B_10_a2 (item_a2 hT b w m) v_B_00_none⟩
end

/-! ## An item before the one that ends the wave: the chain law -/

theorem incB_ones (n : Nat) : incB (List.replicate n true) = (List.replicate n false, true) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, incB, ih]

/-- The rest of the chain takes at most one unit: `false` before it, `true` after. -/
def oneK : Bool → Option Bool
  | false => some true
  | true => none

def teX (Y Y' : Tape) : Bool → Tape
  | false => Y
  | true => Y'

def qOut : Px → Nat → List Bool
  | .one, w => false :: true :: List.replicate w false
  | .two, w => true :: List.replicate (w + 1) false
  | .three, w => List.replicate (w + 2) false

def pOut : Px → Nat → List Bool
  | .one, m => false :: true :: List.replicate (m + 1) false
  | .two, m => true :: List.replicate (m + 2) false
  | .three, m => List.replicate (m + 3) false

theorem qUnit_phase (a b : Px) (w m : Nat) :
    qUnit oneK (qx a w) (pxs b m) false = some (qOut a w, pOut b m, true) := by
  cases a <;> cases b <;>
    simp [qUnit, qInc, pUnit, pInc, qx, pxs, qOut, pOut, oneK, incB, incB_ones, List.replicate_succ]

/-- The item after an ordinary unit. -/
def outO (a b : Px) (w m : Nat) (T' : Tape) : Tape :=
  app [true, true] (enc qd (qOut a w) (app [false, true] (enc pd (pOut b m) T')))

theorem item_ord {T T' : Tape} (hT : PS T T') (a b : Px) (w m : Nat) : UD (itemX a b w m T) (outO a b w m T') := by
  have hk : ∀ s s', oneK s = some s' → PS (teX T T' s) (teX T T' s') := by
    intro s s' h
    cases s <;> simp [oneK] at h
    subst h
    exact hT
  exact qUnit_sound oneK (teX T T') hk (qUnit_phase a b w m)

/-! ## The chain -/

/-- An item: its phases and its widths `w + 2` (Q) and `m + 3` (P). -/
structure XItem where
  a : Px
  b : Px
  w : Nat
  m : Nat

/-- The items after the first one at a change of stage, each with the `10` before it, then blank tape. -/
def chainX : List XItem → Tape
  | [] => blank
  | x :: xs => app [true, false] (itemX x.a x.b x.w x.m (chainX xs))

def XItem.two (x : XItem) : Bool := x.a == .two || x.b == .two

/-- Some item has a 2 among its phases. -/
def hasTwo (xs : List XItem) : Bool := xs.any XItem.two

def toPh : Px → Ph
  | .one => .one
  | _ => .three

def toW (x : XItem) : WItem := ⟨toPh x.a, toPh x.b, x.w, x.m⟩

/-- What the C-wave leaves of items without a phase 2 (`cwave`). -/
def waveOut (xs : List XItem) : Tape := nextT (kindOf (xs.map toW)) (chainOut (xs.map toW))

/-- The item that ends the wave, with the `10` before it. -/
def lastTwo (x : XItem) (T' : Tape) : Tape :=
  if x.b = .two then app [true, false] (outB x.a x.w x.m T') else app [true, false, true, false] (outA (toPh x.b) x.w x.m T')

/-- The chain after the change of stage, when some item has a phase 2. -/
def absOut : List XItem → Tape
  | [] => blank
  | x :: xs => if hasTwo xs then app [true, false] (outO x.a x.b x.w x.m (absOut xs)) else lastTwo x (waveOut xs)

theorem chain_noTwo : ∀ xs : List XItem, hasTwo xs = false → chainX xs = chainIn (xs.map toW)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [hasTwo, List.any_cons, Bool.or_eq_false_iff] at h
    have ih := chain_noTwo xs h.2
    obtain ⟨a, b, w, m⟩ := x
    simp only [chainX, List.map_cons, chainIn, ih]
    cases a <;> cases b <;> simp [XItem.two] at h <;> rfl

theorem wave_noTwo (xs : List XItem) (h : hasTwo xs = false) :
    Vis .B (cons true (cons false (chainX xs))) .A (cons true (cons false (waveOut xs))) := by
  rw [chain_noTwo xs h]
  exact cwave (xs.map toW)

theorem last_absorbs (x : XItem) (hx : x.two = true) {T T' : Tape}
    (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T'))) :
    PS (app [true, false] (itemX x.a x.b x.w x.m T)) (lastTwo x T') := by
  obtain ⟨a, b, w, m⟩ := x
  cases b with
  | two => exact a_ps (item_b2 hT a w m)
  | one => cases a with
    | two => exact ps_a2 hT .one w m
    | one => cases hx
    | three => cases hx
  | three => cases a with
    | two => exact ps_a2 hT .three w m
    | one => cases hx
    | three => cases hx

/-- **The C-wave ends at the last item with a phase 2**: the chain takes the carry as one ordinary increment. -/
theorem chain_absorbs : ∀ xs : List XItem, hasTwo xs = true → PS (chainX xs) (absOut xs)
  | [], h => by cases h
  | x :: xs, h => by
    by_cases h2 : hasTwo xs = true
    · simp only [chainX, absOut, h2, ite_true]
      exact a_ps (item_ord (chain_absorbs xs h2) x.a x.b x.w x.m)
    · have h3 : hasTwo xs = false := by simpa using h2
      have hx : x.two = true := by
        simp only [hasTwo, List.any_cons, Bool.or_eq_true] at h
        exact h.resolve_right h2
      simp only [chainX, absOut, h3]
      exact last_absorbs x hx (wave_noTwo xs h3)

/-! ## The event -/

/-- The right half of an event whose Z wraps (or is empty) and whose chain takes an ordinary unit. -/
theorem event_unit {z : List Bool} (hz : (incB z).2 = true) {X X' : Tape} (h : UD X X') (L : Tape) :
    ∃ t, steps t ⟨cons false L, cons false (enc zd z X), .A⟩ = some ⟨L, cons false (cons false (enc zd (incB z).1 X')), .D⟩ := by
  cases z with
  | nil =>
    obtain ⟨y1, y2, u1, u2, u3⟩ := h
    have s0 : steps 1 ⟨cons false L, cons false X, .A⟩ = some ⟨cons true (cons false L), X, .B⟩ := rfl
    obtain ⟨t1, c1⟩ := u1 true (cons false L)
    have s1 : steps 1 ⟨cons false L, cons true y1, .E⟩ = some ⟨cons false (cons false L), y1, .A⟩ := rfl
    obtain ⟨t3, c3⟩ := u2 false (cons false L)
    have s3 : steps 3 ⟨cons false L, cons false y2, .E⟩ = some ⟨cons true (cons false L), y2, .B⟩ := rfl
    obtain ⟨t4, c4⟩ := u3 true (cons false L)
    have s4 : steps 1 ⟨cons false L, cons true X', .C⟩ = some ⟨L, cons false (cons false X'), .D⟩ := rfl
    exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c3
      (steps_seq trans s3 (steps_seq trans c4 s4)))))⟩
  | cons b w =>
    exact l_e (z_inc (b :: w) (List.cons_ne_nil b w) (fun _ => h) (fun e => by rw [hz] at e; cases e)) false L

/-- The first item, whose unit meets the change of stage in the items `xs` after it. -/
def firstOut (x : XItem) (xs : List XItem) : Tape :=
  if hasTwo xs then outO x.a x.b x.w x.m (absOut xs) else outB x.a x.w x.m (waveOut xs)

theorem first_ud (x : XItem) (xs : List XItem) (h : x.b = .two ∨ hasTwo xs = true) :
    UD (itemX x.a x.b x.w x.m (chainX xs)) (firstOut x xs) := by
  by_cases h2 : hasTwo xs = true
  · simp only [firstOut, h2, ite_true]
    exact item_ord (chain_absorbs xs h2) x.a x.b x.w x.m
  · have h3 : hasTwo xs = false := by simpa using h2
    simp only [firstOut, h3]
    rw [h.resolve_right h2]
    exact item_b2 (wave_noTwo xs h3) x.a x.w x.m

/-- **A change of stage that ends as an ordinary event.**  At an event whose Z wraps (or is empty), with a chain of
wide items in the last unit of their steps and blank tape after R: if the first item has b = 2, or a later item has a
phase 2, the left words get one increment and the head is back on the event cell in A, at least one step later. -/
theorem change_absorbed (BL : Tape) {n : Nat} {us us' : List LU} (hl : linc n us = some us') {z : List Bool}
    (hz : (incB z).2 = true) (x : XItem) (xs : List XItem) (h : x.b = .two ∨ hasTwo xs = true) :
    ∃ t, steps (t + 1) ⟨cons false (lenc BL us), cons false (enc zd z (itemX x.a x.b x.w x.m (chainX xs))), .A⟩ =
      some ⟨cons false (lenc BL us'), cons false (enc zd (incB z).1 (firstOut x xs)), .A⟩ := by
  obtain ⟨t1, h1⟩ := event_unit hz (first_ud x xs h) (lenc BL us)
  obtain ⟨t2, h2⟩ := left_end BL hl (enc zd (incB z).1 (firstOut x xs))
  cases t1 with
  | zero => exact absurd (congrArg (fun c => c.map (·.st)) h1) (by simp [TM.steps])
  | succ t1 => exact ⟨t1 + t2, steps_congr trans (by omega) (steps_seq trans h1 h2)⟩

/-- When a later item has the phase 2, the result is an event of the layout again (`encT`): the first item is
clean, and the chain law takes any tape after it. -/
theorem change_absorbed_event (BL : Tape) {n : Nat} {us us' : List LU} (hl : linc n us = some us') {z : List Bool}
    (hz : (incB z).2 = true) (x : XItem) (xs : List XItem) (h : hasTwo xs = true) :
    ∃ t, steps (t + 1) ⟨cons false (lenc BL us), cons false (enc zd z (itemX x.a x.b x.w x.m (chainX xs))), .A⟩ =
      some ⟨cons false (lenc BL us'), cons false (enc zd (incB z).1 (encT (absOut xs) [] (qOut x.a x.w, pOut x.b x.m))), .A⟩ := by
  have h1 := change_absorbed BL hl hz x xs (Or.inr h)
  simp only [firstOut, h, ite_true] at h1
  exact h1

#print axioms change_absorbed_event

end H43701
