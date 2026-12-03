import CWaveLaw
import Stage

/-! # The change of stage, item 0: classes E, D and A, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

At a change of stage (`py/stage_change.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---) the event's unit
goes into the first item (item 0) and, when Q and then P of item 0 wrap, on into the rest of the chain, where a carry
leaves R.  What item 0 sees of the rest is one of two things:

- an ordinary unit (`UD`: visits B → E, A → E, B → C), when the change is absorbed further right.  Then the event is
  an ordinary one (`change_E`, `change_E_phase`): the left words get one increment, the event cell stays, and Q and P
  of item 0 become 3 - a and 3 - b at the same widths.  This is class E;
- the C-wave (`hT`: the visit in B of the last token of item 0's P comes back in A, as `cwave` proves when every item
  after item 0 is wide).  Then item 0 answers the event's visits with other states (`cross_a1`, `cross_a2`,
  `cross_a3`): the head comes back onto the event cell in state A if a = 1 and in state D if a ≥ 2
  (`first_cross_A`, `first_cross_D2`, `first_cross_D3`), the first crossing that decides classes A and D, with item 0
  rewritten.  On a wide chain this holds unconditionally (`first_cross_*_wide`).

The rest of classes D and A, from the first crossing to the next event, is in `StageTrans.lean`. -/

namespace H64715
open TM
set_option linter.unusedSimpArgs false

theorem incB_rep_true (n : Nat) : incB (List.replicate n true) = (List.replicate n false, true) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, incB, ih]

/-- The rest of the chain takes at most one unit: `false` before it, `true` after. -/
def oneK : Bool → Option Bool
  | false => some true
  | true => none

def teY (Y Y' : Tape) : Bool → Tape
  | false => cons true (cons false Y)
  | true => cons true (cons false Y')

def qOut : Ph → Nat → List Bool
  | .one, w => false :: true :: List.replicate w false
  | .two, w => true :: List.replicate (w + 1) false
  | .three, w => List.replicate (w + 2) false

def pOut : Ph → Nat → List Bool
  | .one, m => false :: true :: List.replicate (m + 1) false
  | .two, m => true :: List.replicate (m + 2) false
  | .three, m => List.replicate (m + 3) false

theorem qUnit_phase (a b : Ph) (w m : Nat) :
    qUnit oneK (qIn a w) (pIn b m) false = some (qOut a w, pOut b m, true) := by
  cases a <;> cases b <;>
    simp [qUnit, qInc, pUnit, pInc, qIn, pIn, qOut, pOut, oneK, incB, incB_rep_true, List.replicate_succ]


/-- The right half of an event whose unit into the first item is an ordinary one (`UD`). -/
theorem event_ud {X X' : Tape} (h : UD X X') (L : Tape) :
    ∃ t, steps t ⟨cons false L, cons false X, .A⟩ = some ⟨L, cons false (cons false X'), .D⟩ := by
  obtain ⟨y1, y2, u1, ub, u2, u3⟩ := h
  have s0 : steps 1 ⟨cons false L, cons false X, .A⟩ = some ⟨cons true (cons false L), X, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := u1 true (cons false L)
  have s1 : steps 1 ⟨cons false L, cons true y1, .E⟩ = some ⟨cons false (cons false L), y1, .E⟩ := rfl
  obtain ⟨t2, c2⟩ := ub false (cons false L)
  have s2 : steps 1 ⟨cons false L, cons false y1, .C⟩ = some ⟨cons false (cons false L), y1, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := u2 false (cons false L)
  have s3 : steps 3 ⟨cons false L, cons false y2, .E⟩ = some ⟨cons true (cons false L), y2, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := u3 true (cons false L)
  have s4 : steps 1 ⟨cons false L, cons true X', .C⟩ = some ⟨L, cons false (cons false X'), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2
    (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 s4)))))))⟩

/-- The first item `11 [Q] 01 [P] 10` and then any tape `Y`. -/
def item0 (q p : List Bool) (Y : Tape) : Tape :=
  cons true (cons true (enc qd q (cons false (cons true (enc pd p (cons true (cons false Y)))))))

/-- **A change of stage of class E.**  The unit of the event goes into the first item, its carry goes on into the
rest of the chain `Y`, and the rest takes it as an ordinary unit (`UD`: visits B → E, A → E, B → C), whatever
happens further right.  Then the event is an ordinary one: the left words get one increment, the event cell stays,
and the first item takes the unit by the chain law with exactly one carry out of it. -/
theorem change_E (BL : Tape) {n : Nat} {us us' : List LU} (hl : linc n us = some us') {q p q' p' : List Bool}
    (hq : qUnit oneK q p false = some (q', p', true)) {Y Y' : Tape} (hY : UD Y Y') :
    ∃ t, steps t ⟨cons false (lenc BL us), cons false (item0 q p Y), .A⟩ =
      some ⟨cons false (lenc BL us'), cons false (item0 q' p' Y'), .A⟩ := by
  have hk : ∀ s s', oneK s = some s' → PS (teY Y Y' s) (teY Y Y' s') := by
    intro s s' h
    cases s <;> simp [oneK] at h
    subst h
    exact a_ps hY
  have hu := qUnit_sound oneK (teY Y Y') hk hq
  obtain ⟨t1, h1⟩ := event_ud hu (lenc BL us)
  obtain ⟨t2, h2⟩ := left_end BL hl (item0 q' p' Y')
  exact ⟨_, steps_seq trans h1 h2⟩

/-- **The E rule.**  At a change of stage the first item is in phases `(a, b)` of its unit (`qIn`, `pIn`); if the
rest of the chain takes the carry as an ordinary unit, Q becomes `3 - a` and P becomes `3 - b`, at the same widths. -/
theorem change_E_phase (BL : Tape) {n : Nat} {us us' : List LU} (hl : linc n us = some us') (a b : Ph) (w m : Nat)
    {Y Y' : Tape} (hY : UD Y Y') :
    ∃ t, steps t ⟨cons false (lenc BL us), cons false (item0 (qIn a w) (pIn b m) Y), .A⟩ =
      some ⟨cons false (lenc BL us'), cons false (item0 (qOut a w) (pOut b m) Y'), .A⟩ :=
  change_E BL hl (qUnit_phase a b w m) hY


/-! ## Classes D and A: the C-wave reaches the first item

When the carry comes back from the rest of the chain as the C-wave (`hT`: the visit in B of the last token of the
first item's P comes back in A, as `cwave` proves for wide items), the first item answers the event's visit with
another state than in the chain law.  Phase a = 1: the visit in B comes back in A; a = 2: the visit in B comes back
in D; a = 3: the first visit is the ordinary one, then after a bounce in E the visit in A comes back in D.  That
state is the state of the first crossing into the event cell, which decides the class (A or D). -/

/-- The first item's tape at the first crossing in D (a = 2, 3): Q has become zeros and moved two cells left (its
`11` is gone from the right of the event cell), P is 0 (b = 1) or 2 (b ≥ 2). -/
def crossD : Ph → Nat → Nat → Tape → Tape
  | .one, w, m, X => rep (w + 3) [false, false, false, true] (app [false, true, true, false]
      (rep (m + 2) [false, false, true, false] X))
  | _, w, m, X => rep (w + 2) [false, false, false, true] (app [false, true, true, false, false, false, true, false, true, false, true, false]
      (rep (m + 1) [false, false, true, false] X))

/-- The first item in phase a = 3 after the ordinary first visit of the unit (`item_a3_first`): Q = 1 1 1^w. -/
def item3 (b : Ph) (w m : Nat) (T : Tape) : Tape :=
  app [false, true, false, true, false, true, false, true, false, true]
    (enc qd (List.replicate w true) (app [false, true] (enc pd (pIn b m) T)))

section
variable {T N : Tape} {K : Kd} (hT : Vis .B (app [true, false] T) .A (app [true, false] (nextT K N)))
include hT

/-- Phase a = 1: the visit in B comes back in A; the item is the C-wave's `newItem`, its `11` moved two cells right. -/
theorem cross_a1 (b : Ph) (w m : Nat) :
    Vis .B (inItem .one b w m T) .A (app [true, false] (newItem .one b K w m N)) := by
  cases b
  · have h := item_a1 (qwave1 hT (w + 1) (m + 2))
    cases K <;> simp only [inItem, newItem, qIn, qNew, pIn, pNew, nextT, enc_q1, enc_q0, enc_p1, enc_p0, enc, qd, pd] at h ⊢ <;>
      (refine vis_out (vis_in h ?_) ?_ <;> tnorm)
  · have h := item_a1 (qwave2' hT w (m + 1))
    cases K <;> simp only [inItem, newItem, qIn, qNew, pIn, pNew, nextT, enc_q1, enc_q0, enc_p1, enc_p0, enc, qd, pd] at h ⊢ <;>
      (refine vis_out (vis_in h ?_) ?_ <;> tnorm)
  · have h := item_a1 (qwave3' hT w m)
    cases K <;> simp only [inItem, newItem, qIn, qNew, pIn, pNew, nextT, enc_q1, enc_q0, enc_p1, enc_p0, enc, qd, pd] at h ⊢ <;>
      (refine vis_out (vis_in h ?_) ?_ <;> tnorm)


/-- Phase a = 2: the visit in B comes back in D. -/
theorem cross_a2 (b : Ph) (w m : Nat) : Vis .B (inItem .two b w m T) .D (crossD b w m (nextT K N)) := by
  cases b
  · have h := vis_out (item_a2 (qwave1 hT (w + 1) (m + 2))) (shD1 w m _)
    simp only [inItem, item3, crossD, qIn, pIn, enc_q1, enc_p1, enc, qd, pd] at h ⊢
    refine vis_out (vis_in h ?_) ?_ <;> tnorm
  · have h := vis_out (item_a2 (qwave2' hT w (m + 1))) (shD2 w m _)
    simp only [inItem, item3, crossD, qIn, pIn, enc_q1, enc_p1, enc, qd, pd] at h ⊢
    refine vis_out (vis_in h ?_) ?_ <;> tnorm
  · have h := vis_out (item_a2 (qwave3' hT w m)) (shD2 w m _)
    simp only [inItem, item3, crossD, qIn, pIn, enc_q1, enc_p1, enc, qd, pd] at h ⊢
    refine vis_out (vis_in h ?_) ?_ <;> tnorm

/-- Phase a = 3: after the ordinary first visit and a bounce, the visit in A comes back in D. -/
theorem cross_a3 (b : Ph) (w m : Nat) : Vis .A (item3 b w m T) .D (crossD b w m (nextT K N)) := by
  cases b
  · have h := vis_out (item_a3_wave (qwave1 hT (w + 1) (m + 2))) (shD1 w m _)
    simp only [inItem, item3, crossD, qIn, pIn, enc_q1, enc_p1, enc, qd, pd] at h ⊢
    refine vis_out (vis_in h ?_) ?_ <;> tnorm
  · have h := vis_out (item_a3_wave (qwave2' hT w (m + 1))) (shD2 w m _)
    simp only [inItem, item3, crossD, qIn, pIn, enc_q1, enc_p1, enc, qd, pd] at h ⊢
    refine vis_out (vis_in h ?_) ?_ <;> tnorm
  · have h := vis_out (item_a3_wave (qwave3' hT w m)) (shD2 w m _)
    simp only [inItem, item3, crossD, qIn, pIn, enc_q1, enc_p1, enc, qd, pd] at h ⊢
    refine vis_out (vis_in h ?_) ?_ <;> tnorm

/-- **The first crossing, class A** (a = 1): from the event, the head comes back onto the event cell in state A. -/
theorem first_cross_A (b : Ph) (w m : Nat) (L : Tape) :
    ∃ t, steps t ⟨cons false L, cons false (inItem .one b w m T), .A⟩ =
      some ⟨cons false L, cons true (app [true, false] (newItem .one b K w m N)), .A⟩ := by
  have s0 : steps 1 ⟨cons false L, cons false (inItem .one b w m T), .A⟩ =
      some ⟨cons true (cons false L), inItem .one b w m T, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := cross_a1 hT b w m true (cons false L)
  exact ⟨_, steps_seq trans s0 c1⟩

/-- **The first crossing, class D, a = 2**: the head comes back onto the event cell in state D. -/
theorem first_cross_D2 (b : Ph) (w m : Nat) (L : Tape) :
    ∃ t, steps t ⟨cons false L, cons false (inItem .two b w m T), .A⟩ =
      some ⟨cons false L, cons true (crossD b w m (nextT K N)), .D⟩ := by
  have s0 : steps 1 ⟨cons false L, cons false (inItem .two b w m T), .A⟩ =
      some ⟨cons true (cons false L), inItem .two b w m T, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := cross_a2 hT b w m true (cons false L)
  exact ⟨_, steps_seq trans s0 c1⟩

/-- **The first crossing, class D, a = 3**: an ordinary visit (two increments of Q), a bounce, and then the head
comes back onto the event cell in state D, the event cell left as 0. -/
theorem first_cross_D3 (b : Ph) (w m : Nat) (L : Tape) :
    ∃ t, steps t ⟨cons false L, cons false (inItem .three b w m T), .A⟩ =
      some ⟨cons false L, cons false (crossD b w m (nextT K N)), .D⟩ := by
  have s0 : steps 1 ⟨cons false L, cons false (inItem .three b w m T), .A⟩ =
      some ⟨cons true (cons false L), inItem .three b w m T, .B⟩ := rfl
  have v1 : Vis .B (inItem .three b w m T) .E (item3 b w m T) := item_a3_first
  obtain ⟨t1, c1⟩ := v1 true (cons false L)
  have s1 : steps 1 ⟨cons false L, cons true (item3 b w m T), .E⟩ =
      some ⟨cons false (cons false L), item3 b w m T, .E⟩ := rfl
  have v2 : Vis .E (item3 b w m T) .C (item3 b w m T) := v_E_01_none
  obtain ⟨t2, c2⟩ := v2 false (cons false L)
  have s2 : steps 1 ⟨cons false L, cons false (item3 b w m T), .C⟩ =
      some ⟨cons false (cons false L), item3 b w m T, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := cross_a3 hT b w m false (cons false L)
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 c3))))⟩

end

/-! ## Wide chains: the C-wave discharges `hT`

When every item after the first is wide enough for `cwave` (Q at least 2 and P at least 3 digits) the hypothesis
`hT` holds, so the class of the change of stage is set by the first item's phase a alone: A if a = 1, D if a ≥ 2. -/

theorem first_cross_A_wide (xs : List WItem) (b : Ph) (w m : Nat) (L : Tape) :
    ∃ t, steps t ⟨cons false L, cons false (inItem .one b w m (chainIn xs)), .A⟩ =
      some ⟨cons false L, cons true (app [true, false] (newItem .one b (kindOf xs) w m (chainOut xs))), .A⟩ :=
  first_cross_A (cwave xs) b w m L

theorem first_cross_D2_wide (xs : List WItem) (b : Ph) (w m : Nat) (L : Tape) :
    ∃ t, steps t ⟨cons false L, cons false (inItem .two b w m (chainIn xs)), .A⟩ =
      some ⟨cons false L, cons true (crossD b w m (nextT (kindOf xs) (chainOut xs))), .D⟩ :=
  first_cross_D2 (cwave xs) b w m L

theorem first_cross_D3_wide (xs : List WItem) (b : Ph) (w m : Nat) (L : Tape) :
    ∃ t, steps t ⟨cons false L, cons false (inItem .three b w m (chainIn xs)), .A⟩ =
      some ⟨cons false L, cons false (crossD b w m (nextT (kindOf xs) (chainOut xs))), .D⟩ :=
  first_cross_D3 (cwave xs) b w m L


/-! ## The tapes at the first crossing, split for the transients

The transients after the first crossing (`StageTrans.lean`) read only the event cell, the two lowest digits of the
first item's Q and the left units next to the event cell; the rest of the right side is any tape. -/

/-- What follows the two lowest digits of Q in `crossD`. -/
def Xd : Ph → Nat → Nat → Tape → Tape
  | .one, w, m, X => rep (w + 1) [false, false, false, true] (app [false, true, true, false]
      (rep (m + 2) [false, false, true, false] X))
  | _, w, m, X => rep w [false, false, false, true] (app [false, true, true, false, false, false, true, false, true, false, true, false]
      (rep (m + 1) [false, false, true, false] X))

theorem crossD_split (b : Ph) (w m : Nat) (X : Tape) :
    crossD b w m X = app [false, false, false, true, false, false, false, true] (Xd b w m X) := by
  cases b <;> rfl

/-- The zeros of Q left in `Xd`, and the P of `crossD`: 0 (b = 1) or 2 (b ≥ 2). -/
def qz : Ph → Nat → List Bool
  | .one, w => List.replicate (w + 1) false
  | _, w => List.replicate w false

def pD : Ph → Nat → List Bool
  | .one, m => List.replicate (m + 2) false
  | _, m => false :: true :: List.replicate (m + 1) false

theorem Xd_enc (b : Ph) (w m : Nat) (X : Tape) :
    Xd b w m X = enc qd (qz b w) (cons false (cons true (enc pd (pD b m) (cons true (cons false X))))) := by
  cases b <;> simp only [Xd, qz, pD, enc_q0, enc_p0, enc, pd] <;> tnorm

/-- A new first item whose lowest Q digits `qs` were written by the transient, over the rest of `crossD`. -/
theorem item0_of (qs : List Bool) (b : Ph) (w m : Nat) (X : Tape) :
    cons true (cons true (enc qd qs (Xd b w m X))) = item0 (qs ++ qz b w) (pD b m) X := by
  simp only [item0, enc_append, Xd_enc]

/-- The width parameter of the first item in class A: Q of the new item has `w + 2` zeros. -/
def wA : Ph → Nat → Nat
  | .one, w => w
  | _, w => w + 1

/-- The tape at the first crossing in class A: `10 11`, two zeros of Q, and the rest. -/
def Xa (b : Ph) (K : Kd) (w m : Nat) (N : Tape) : Tape :=
  enc qd (List.replicate w false) (app [false, true] (enc pd (pNew b K m) (app [true, false] N)))

theorem newItem_A (b : Ph) (K : Kd) (w m : Nat) (N : Tape) :
    app [true, false] (newItem .one b K (wA b w) m N) =
      app [true, false, true, true, false, false, false, true, false, false, false, true] (Xa b K w m N) := by
  cases b <;> rfl

theorem newItem_A' (b : Ph) (K : Kd) (w m : Nat) (N : Tape) :
    newItem .one b K (wA b w) m N =
      app [true, true, false, false, false, true, false, false, false, true] (Xa b K w m N) := by
  cases b <;> rfl

/-! ## Class A over a run of 0 digits

In class A with the nearest left digit 0 the head walks left over the whole run of 0 digits next to the event cell,
turning each into a 1 (`walkL`), does a few dozen steps at the first nonzero digit (`StageTrans.lean`), and walks
back right over the run (`walkR`). -/

theorem zeros_lenc (BL : Tape) (j : Nat) (r : List LU) :
    cons false (lenc BL (List.replicate j LU.d0 ++ r)) = rep j [false, false, true] (cons false (lenc BL r)) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ, List.cons_append, lenc, rep_succ, ← ih]; rfl

theorem walkL (j : Nat) (L R : Tape) :
    steps (j * 7) ⟨rep j [false, false, true] L, cons true R, .A⟩ =
      some ⟨L, cons true (rep j [true, false, true] R), .A⟩ :=
  cross_l trans (u := [true]) (fun _ _ => rfl) j L R

theorem walk_rot (j : Nat) (R : Tape) :
    cons true (rep j [true, false, true] R) = rep j [true, true, false] (cons true R) :=
  rep_rotate j [true] [true, false, true] [true, true, false] rfl R

theorem walkR (i : Nat) (L R : Tape) :
    steps (i * 5) ⟨L, rep i [true, true, false] R, .B⟩ = some ⟨rep i [true, false, false] L, R, .B⟩ :=
  cross_r trans (u := []) (fun _ _ => rfl) i L R

/-! ## The junction 0 in the left words

After a change of stage the left words may hold one junction cell between units at the new alignment and the old
units (`py/stage_change.py settle`).  A junction 0 is a unit's first cell followed directly by an old unit (its own
first cell 0 included).  An increment arriving there in D (`LVis`): before an old digit 0 it makes the junction and
that digit one separator at once; before an old digit 1 it takes two increments.  After that the left words are
units again, and further increments pass the separator doubled (`lv_sep`, `linc`). -/

/-- A junction 0 before an old digit 0: one increment makes them a separator. -/
theorem junction0_d0 (BL : Tape) (r : List LU) :
    LVis .D (cons false (lenc BL (.d0 :: r))) .E (lenc BL (.sep :: r)) := by
  intro a R
  exact ⟨3, rfl⟩

/-- A junction 0 before an old digit 1: the first increment ... -/
theorem junction0_d1a (BL : Tape) (r : List LU) :
    LVis .D (cons false (lenc BL (.d1 :: r))) .E (cons true (cons true (cons true (cons false (lenc BL r))))) := by
  intro a R
  exact ⟨3, rfl⟩

/-- ... and the second make them a separator. -/
theorem junction0_d1b (BL : Tape) (r : List LU) :
    LVis .D (cons true (cons true (cons true (cons false (lenc BL r))))) .E (lenc BL (.sep :: r)) := by
  intro a R
  exact ⟨7, rfl⟩

end H64715
