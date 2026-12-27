import FarCert
import Laws
import Window

/-!
# What each token of the old tape costs

`FarCert.lean` bounds from below how many carries the groups can still take.  This file follows that bound along any old tape, token by
token.  A token `t` after the class `l` (0: after two W's or a W at the start, 1: after a single W, 2: after another token,
3: after a `3.3`) turns the margin `X` into `2 ^ sl l t * X - co l t`:

* a w after a w costs nothing, and neither does a first W after a cluster, which doubles the margin (`sl 2 W = 1`);
* every further W of a gap costs one (`co 0 W = 1`);
* a W after a `3.3` does not double it (`sl 3 W = 0`).

`fits`: while the margin stays at least 4, the old tape is used up before the next overflow, for every old tape of the usual tokens
and whatever comes before it.
-/

namespace U89727.Cost

open TM U89727 GroupPot ReadCert Grow Runs Lower

/-! ## Costs, and the margin along a word -/

/-- How often the token `t` after the class `l` doubles the margin. -/
def sl (l : Nat) (t : Grp) : Nat :=
  (if t = (3, 3) then 0 else cp t) + (if l = 3 ∧ t ≠ Runs.W ∧ t ≠ (2, 5) ∧ t ≠ (4, 3) then 1 else 0) + if l = 2 ∧ t = Runs.W then 1 else 0

/-- What it costs then; a negative number is a gain, taken back later.  The rows are the classes; the columns W, a, d, w, f, g, P, F. -/
def coT : List (List Int) := [[1, 7, 9, 1, 5, 5, 8, 19], [-8, -11, 7, 0, 3, 3, 7, 15], [12, 25, 7, 0, 3, 3, 7, 15], [9, 5, 15, 2, 7, 7, 9, 23]]
def co (l : Nat) (t : Grp) : Int := (coT.getD l []).getD (toks.idxOf t) 0

abbrev Cw := List (Nat × Int)
instance : Add Cw := ⟨List.append⟩
instance : Zero Cw := ⟨([] : List (Nat × Int))⟩
theorem cw_assoc (x y z : Cw) : x + y + z = x + (y + z) := List.append_assoc x y z

def sQ : Aut Cw := fun l t => (Laws.nxt l t, [(sl l t, co l t)])
theorem sQ_lt (l : Nat) (t : Grp) : (sQ l t).1 < 10 := Laws.nxt_lt l t

/-- The margin after a word of costs. -/
def ap : Cw → Int → Int
  | [], x => x
  | (s, c) :: w, x => ap w (2 ^ s * x - c)

/-- The margin stays at least 4 along the word, and is at least `e` at its end. -/
def Kp (e : Int) : Cw → Int → Prop
  | [], x => 4 ≤ x ∧ e ≤ x
  | (s, c) :: w, x => 4 ≤ x ∧ Kp e w (2 ^ s * x - c)

instance decKp (e : Int) : ∀ (w : Cw) (x : Int), Decidable (Kp e w x)
  | [], x => inferInstanceAs (Decidable (4 ≤ x ∧ e ≤ x))
  | (s, c) :: w, x => @instDecidableAnd _ _ _ (decKp e w (2 ^ s * x - c))

theorem kp_four {e : Int} : ∀ {w : Cw} {x : Int}, Kp e w x → 4 ≤ x
  | [], _, h => h.1
  | (_, _) :: _, _, h => h.1

theorem kp_mono {e : Int} : ∀ {w : Cw} {x y : Int}, x ≤ y → Kp e w x → Kp e w y
  | [], _, _, h, k => ⟨Int.le_trans k.1 h, Int.le_trans k.2 h⟩
  | (s, c) :: w, x, y, h, k => ⟨Int.le_trans k.1 h, kp_mono (by
      have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (pow_pos' s)); omega) k.2⟩

theorem kp_app {e : Int} : ∀ {w v : Cw} {x : Int}, Kp e (w ++ v) x → Kp e v (ap w x)
  | [], _, _, h => h
  | (_, _) :: w, _, _, h => kp_app (w := w) h.2

/-- The word as one map `x ↦ 2 ^ s * x + c`. -/
def cm : Cw → Nat × Int
  | [] => (0, 0)
  | (s, c) :: w => (s + (cm w).1, (cm w).2 - 2 ^ (cm w).1 * c)

theorem ap_cm : ∀ (w : Cw) (x : Int), ap w x = 2 ^ (cm w).1 * x + (cm w).2
  | [], x => by simp [ap, cm]
  | (s, c) :: w, x => by
    simp only [ap, cm, ap_cm w, Int.mul_sub, Nat.add_comm s, Int.pow_add, Int.mul_assoc]; omega

theorem ap_mono (w : Cw) {x y : Int} (h : x ≤ y) : ap w x ≤ ap w y := by
  rw [ap_cm, ap_cm]
  have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (pow_pos' (cm w).1)); omega

/-! ## The table of half-read tokens -/

abbrev St := Nat × List Bool × Nat × Nat
/-- For every state of the reading `(p, b, fr, l)`: the margin is `2 ^ e * x + h`, `x` the bound for the groups; and a rank that
falls with every pass that reads no new token. -/
def tab : List (St × Nat × Int × Nat) :=
  [((0, [], 1, 10), 0, 3, 0),
   ((0, [], 1, 11), 0, 3, 0),
   ((0, [], 2, 10), 0, 3, 0),
   ((0, [], 2, 11), 0, 3, 0),
   ((0, [], 4, 10), 1, 3, 0),
   ((0, [], 4, 11), 1, 3, 0),
   ((0, [], 5, 10), 1, 3, 0),
   ((0, [], 5, 11), 1, 3, 0),
   ((0, [], 6, 10), 2, 3, 0),
   ((0, [], 6, 11), 2, 3, 0),
   ((0, [false, false, true, false], 1, 3), 0, -4, 1),
   ((0, [false, false, true, false], 2, 1), 1, -6, 1),
   ((0, [false, false, true, false], 4, 0), 1, 1, 1),
   ((0, [false, false, true, false], 4, 1), 2, -10, 1),
   ((0, [false, false, true, false], 5, 1), 2, -10, 1),
   ((0, [false, false, true, false], 6, 1), 3, -10, 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 1, 2), 2, -3, 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 2, 2), 1, -1, 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 4, 2), 2, -3, 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 5, 2), 2, -7, 1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 6, 2), 3, -23, 1),
   ((0, [false, true, false, false, true, false], 1, 0), 1, 0, 1),
   ((0, [false, true, false, false, true, false], 1, 2), 1, -1, 1),
   ((0, [false, true, false, false, true, false], 2, 2), 0, 3, 1),
   ((0, [false, true, false, false, true, false], 4, 2), 1, 1, 1),
   ((0, [false, true, false, false, true, false], 5, 2), 1, 1, 1),
   ((0, [false, true, false, false, true, false], 6, 2), 2, 1, 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 1, 3, 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), 2, -1, 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 2, -1, 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 3, -1, 1),
   ((0, [false, true, false, true, false, false, true, false], 2, 3), 0, -4, 2),
   ((0, [false, true, false, true, false, false, true, false], 4, 3), 1, -6, 2),
   ((0, [false, true, false, true, false, false, true, false], 5, 3), 1, -6, 2),
   ((0, [false, true, false, true, false, false, true, false], 6, 3), 2, -6, 2),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 2, -3, 2),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), 3, -11, 2),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 3, -11, 2),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 4, -11, 2),
   ((0, [false, true, false, true, false, true, false, false, true, false], 2, 2), 1, -1, 2),
   ((0, [false, true, false, true, false, true, false, false, true, false], 4, 2), 2, -5, 2),
   ((0, [false, true, false, true, false, true, false, false, true, false], 5, 2), 2, -5, 2),
   ((0, [false, true, false, true, false, true, false, false, true, false], 6, 2), 3, -5, 2),
   ((2, [], 0, 10), 0, 3, 0),
   ((2, [], 0, 11), 0, 3, 0),
   ((3, [], 1, 10), 0, 3, 0),
   ((3, [], 1, 11), 0, 3, 0),
   ((3, [], 3, 10), 1, 3, 0),
   ((3, [], 3, 11), 1, 3, 0),
   ((3, [], 5, 10), 2, 3, 0),
   ((3, [], 5, 11), 2, 3, 0),
   ((3, [], 6, 10), 2, 3, 0),
   ((3, [], 6, 11), 2, 3, 0),
   ((3, [], 7, 10), 3, 3, 0),
   ((3, [], 7, 11), 3, 3, 0),
   ((3, [false, false, true, false], 1, 0), 0, 2, 1),
   ((3, [false, false, true, false], 3, 0), 1, 2, 1),
   ((3, [false, false, true, false], 5, 0), 2, -2, 1),
   ((3, [false, false, true, false], 6, 0), 2, -2, 1),
   ((3, [false, false, true, false], 7, 0), 3, -2, 1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 1, 2), 1, -1, 1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 3, 2), 2, -1, 1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 5, 2), 3, -9, 1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 6, 2), 3, -9, 1),
   ((3, [false, false, true, false, false, true, false, false, true, false], 7, 2), 4, -9, 1),
   ((3, [false, true, false, false, true, false], 1, 2), 0, 2, 1),
   ((3, [false, true, false, false, true, false], 3, 2), 1, 3, 1),
   ((3, [false, true, false, false, true, false], 5, 2), 2, -2, 1),
   ((3, [false, true, false, false, true, false], 6, 2), 2, 2, 1),
   ((3, [false, true, false, false, true, false], 7, 2), 3, -10, 1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), 1, 1, 1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), 2, 3, 1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 3, -7, 1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 3, 1, 1),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), 4, -23, 1),
   ((3, [false, true, false, true, false, false, true, false], 1, 3), 0, -5, 2),
   ((3, [false, true, false, true, false, false, true, false], 3, 3), 1, -3, 2),
   ((3, [false, true, false, true, false, false, true, false], 5, 3), 2, -9, 2),
   ((3, [false, true, false, true, false, false, true, false], 6, 3), 2, -5, 2),
   ((3, [false, true, false, true, false, false, true, false], 7, 3), 3, -17, 2),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), 2, -7, 2),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), 3, 1, 2),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 4, -23, 2),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 4, -7, 2),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), 5, -55, 2),
   ((3, [false, true, false, true, false, true, false, false, true, false], 1, 2), 1, -3, 2),
   ((3, [false, true, false, true, false, true, false, false, true, false], 3, 2), 2, 1, 2),
   ((3, [false, true, false, true, false, true, false, false, true, false], 5, 2), 3, -11, 2),
   ((3, [false, true, false, true, false, true, false, false, true, false], 6, 2), 3, -3, 2),
   ((3, [false, true, false, true, false, true, false, false, true, false], 7, 2), 4, -27, 2),
   ((4, [], 0, 10), 0, 3, 0),
   ((4, [], 0, 11), 0, 3, 0),
   ((4, [false, false, true, false], 0, 1), 0, -12, 1),
   ((4, [false, false, true, false, false, true, false, false, true, false], 0, 2), 1, -11, 1),
   ((4, [false, true, false, false, true, false], 0, 2), 1, -8, 1),
   ((4, [false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), 2, -19, 1),
   ((4, [false, true, false, true, false, false, true, false], 0, 3), 1, -15, 2),
   ((4, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), 3, -47, 2),
   ((4, [false, true, false, true, false, true, false, false, true, false], 0, 2), 1, -21, 2)]

def lk (s : St) : Option (Nat × Int × Nat) := (tab.find? fun r => r.1 == s).map (·.2)

/-- What is asked of the states where all tokens are read. -/
def endok (p : Nat) (b : List Bool) (fr : Nat) : Bool := b.isEmpty && decide (p ≤ 4) && decide (fr ≤ 7) && (fr != 0 || decide (2 ≤ p))

/-- The reading ends in a state of the table, with the margin the costs allow.  Before, it is at most `2 ^ es * z + k` for a number
`z ≥ z0`, and the groups that were not read over can take `z` carries. -/
def fin (es : Nat) (k z0 : Int) (rk : Nat) (E : Bool) (a : List Grp) (p : Nat) (b : List Bool) (l : Nat) (w : Cw) : Bool :=
  !(E && a.isEmpty) && a.all cl && match lk (p, b, frt a, l) with
    | some (e, h, r) =>
      let u := ll (if 2 ≤ frt a then a.tail else a)
      decide ((cm w).1 + es ≤ e + u.1) &&
        decide (2 ^ (cm w).1 * (2 ^ es * z0 + k) + (cm w).2 ≤ 2 ^ e * (2 ^ u.1 * z0 + u.2) + h) &&
        (!w.isEmpty || decide (r < rk)) && (decide (l < 10) || (endok p b (frt a) && decide (e ≤ 3)))
    | none => false

def row (s : St × Nat × Int × Nat) : Bool :=
  let y := repw s.1.1 [true, false] ++ s.1.2.1
  let fr := s.1.2.2.1; let e := s.2.1; let h := s.2.2.1; let r := s.2.2.2
  decide (10 ≤ s.1.2.2.2) || (
  (decide (2 ≤ fr) || ck sQ (fin e (2 ^ e + h) 0 r false) 60 2 0 [] y s.1.2.2.2 0) &&
  (fr == 1 || ck sQ (if fr = 0 then fin (e + 1) (5 * 2 ^ e + h) (-2) r true else fin e h 1 r true) 60 (if fr = 0 then 3 else fr + 1) 2 [] y
    s.1.2.2.2 0))

theorem tab_ok : tab.all (fun s => row s && decide (s.2.2.1 ≤ 3) && decide (s.2.2.2 ≤ 9)) = true := by decide +kernel

theorem lk_row {s : St} {e : Nat} {h : Int} {r : Nat} (hs : lk s = some (e, h, r)) : row (s, e, h, r) = true ∧ h ≤ 3 ∧ r ≤ 9 := by
  simp only [lk, Option.map_eq_some_iff] at hs
  obtain ⟨x, hx, hr⟩ := hs
  have h1 := List.mem_of_find?_eq_some hx
  have h2 := List.find?_some hx
  simp only [beq_iff_eq] at h2
  have := List.all_eq_true.mp tab_ok x h1
  obtain ⟨x1, x2⟩ := x
  simp only at h2 hr; subst h2; subst hr
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using this

/-! ## One pass -/

/-- A frame while the tokens are read, with a margin `X`; `T` are the unread ones. -/
def In (M : Nat) (en : Int) (f : XF) (T : List Grp) (X : Int) (r : Nat) : Prop :=
  ∃ m k p b fr l e h x, lk (p, b, fr, l) = some (e, h, r) ∧ pad f.y = repw p [false, true] ++ false :: (b ++ rst T m k) ∧
    Sd l T m k ∧ m ≤ M ∧ Grow.Good T ∧ FarCert.Mt fr f.gs x ∧ X ≤ 2 ^ e * x + h ∧ Kp en (tot sQ l T) X ∧ l < 10

/-- All tokens are read. -/
def Ed (M : Nat) (en : Int) (f : XF) : Prop :=
  ∃ m k p fr x, m ≤ M ∧ p ≤ 4 ∧ fr ≤ 7 ∧ (fr = 0 → 2 ≤ p) ∧ pad f.y = repw p [false, true] ++ false :: (repw m Z4 ++ zs k) ∧
    FarCert.Mt fr f.gs x ∧ en ≤ 8 * x + 3

theorem nxt_frt (a : List Grp) (w : Int) : FarCert.nxt a w = (frt a, FarCert.val (if 2 ≤ frt a then a.tail else a) w) ∨
    ∃ p t, a = (p, 1) :: t ∧ p < 2 := by
  cases a with
  | nil => exact Or.inl rfl
  | cons g a =>
    obtain ⟨p, q⟩ := g
    by_cases hq : q = 1
    · subst hq
      by_cases hp : 2 ≤ p
      · exact Or.inl (by simp [FarCert.nxt, frt, hp])
      · exact Or.inr ⟨p, a, rfl, by omega⟩
    · exact Or.inl (by simp [FarCert.nxt, frt, hq])

theorem len_tot : ∀ (l : Nat) (T : List Grp), List.length (tot sQ l T) = T.length
  | _, [] => rfl
  | l, t :: T => by
    show List.length ([(sl l t, co l t)] ++ tot sQ (sQ l t).1 T) = _
    rw [List.length_append, len_tot]; simp [Nat.add_comm]

theorem fin_next {M m m' k es rk l p : Nat} {en K z0 z X : Int} {E : Bool} {a o : List Grp} {y b : List Bool} {w : Cw} {T T0 : List Grp} {l0 : Nat}
    (h : fin es K z0 rk E a p b l w = true) (hy : pad y = repw p [false, true] ++ false :: (b ++ rst T m k)) (hS : Sd l T m k)
    (hm : m ≤ m') (hM : m' ≤ M) (hG : Grow.Good T) (ho : gc o = true) (hz : z0 ≤ z) (hL : FarCert.Low o z) (hF : a = [] → Fr2 o)
    (hX : X ≤ 2 ^ es * z + K) (hw : w + tot sQ l T = tot sQ l0 T0) (hK : Kp en (tot sQ l0 T0) X) :
    Ed M en ⟨a ++ o, y⟩ ∨ ∃ X' r', In M en ⟨a ++ o, y⟩ T X' r' ∧ 10 * T.length + r' < 10 * T0.length + rk := by
  simp only [fin, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  case h_2 => cases h3
  rename_i e hh r hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := h3
  have hMt := FarCert.mt_nxt h2 ho hL hF
  have hn := (nxt_frt a z).resolve_right (by
    rintro ⟨p', t, rfl, hp⟩
    simp only [List.all_cons, Bool.and_eq_true] at h2
    have := cl_two h2.1; simp only at this; omega)
  rw [hn] at hMt
  rw [← hw] at hK
  have hK' : Kp en (tot sQ l T) (ap w X) := kp_app hK
  have hle : ap w X ≤ 2 ^ e * FarCert.val (if 2 ≤ frt a then a.tail else a) z + hh := by
    refine Int.le_trans (ap_mono w hX) ?_
    rw [ap_cm, FarCert.val_ll]
    generalize ll (if 2 ≤ frt a then a.tail else a) = u at s1 s2 ⊢
    generalize cm w = v at s1 s2 ⊢
    obtain ⟨d, rfl⟩ : ∃ d : Nat, z = z0 + d := ⟨(z - z0).toNat, by omega⟩
    have hp := Int.mul_le_mul_of_nonneg_right (pow_mono s1) (Int.natCast_nonneg d)
    simp only [Int.pow_add] at hp
    simp only [Int.mul_add, ← Int.mul_assoc] at s2 ⊢
    omega
  have hlen := congrArg List.length hw
  have e1 : List.length (w + tot sQ l T) = w.length + T.length := by rw [← len_tot l T]; exact List.length_append
  rw [e1, len_tot] at hlen
  have hr := (lk_row hl).2.2
  by_cases hl10 : l < 10
  · refine Or.inr ⟨_, r, ⟨m, k, p, b, frt a, l, e, hh, _, hl, hy, hS, by omega, hG, hMt, hle, hK', hl10⟩, ?_⟩
    rcases s3 with s3 | s3
    · have : 0 < w.length := by cases w with
        | nil => simp at s3
        | cons _ _ => simp
      omega
    · omega
  · obtain ⟨s4, s5⟩ := s4.resolve_left hl10
    simp only [endok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, bne_iff_ne] at s4
    obtain ⟨⟨⟨rfl, q1⟩, q2⟩, q3⟩ := s4
    have hT : T = [] := by
      obtain ⟨c1, c2, c3, -⟩ := hS
      by_cases h : l = 10
      · exact c2 h
      · exact (c3 (by omega)).1
    subst hT
    refine Or.inl ⟨m, k, p, frt a, _, by omega, q1, q2, fun h => q3.resolve_left (by simp [h]), by rw [hy]; rfl, hMt, ?_⟩
    obtain ⟨k1, k2⟩ := hK'
    have h3 := (lk_row hl).2.1
    have e2 : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    generalize FarCert.val _ z = v at hle ⊢
    rcases e2 with rfl | rfl | rfl | rfl <;> simp only [Int.pow_zero, Int.reducePow, Int.one_mul] at hle <;> omega

theorem in_novf {M : Nat} {en X : Int} {f : XF} {T : List Grp} {r : Nat} (hI : In M en f T X r) : ¬ Ovf f := by
  obtain ⟨m, k, p, b, fr, l, e, h, x, hl, hy, hS, hM, hG, hMt, hX, hK, hl10⟩ := hI
  have h4 := kp_four hK
  have hh := (lk_row hl).2.1
  have hx : 1 ≤ x := by
    refine Int.not_lt.mp fun hx => ?_
    have := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) (Int.le_of_lt (pow_pos' e))
    omega
  rcases hMt with ⟨-, -, -, hv⟩ | ⟨-, -, -, hv⟩ | ⟨h0, t', hg, -, -⟩
  · exact FarCert.low_ovf hv hx
  · exact FarCert.low_ovf hv hx
  · rintro ⟨q, hq⟩
    rw [hg, List.dropWhile_cons, show isPass (fr, 1) = false by simp [isPass]] at hq
    simp only [Bool.false_eq_true, ite_false, List.cons.injEq, Prod.mk.injEq] at hq
    omega

/-- **One pass.** -/
theorem in_step {M : Nat} {en X : Int} {f f' : XF} {T : List Grp} {r : Nat} (hI : In M en f T X r) (hs : spass f = some f') :
    Ed M en f' ∨ ∃ T' X' r', In M en f' T' X' r' ∧ 10 * T'.length + r' < 10 * T.length + r := by
  have hn := in_novf hI
  obtain ⟨m, k, p, b, fr, l, e, h, x, hl, hy, hS, hM, hG, hMt, hX, hK, hl10⟩ := hI
  have hr := (lk_row hl).1
  simp only [row, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨hC, hE⟩ := hr.resolve_left (by omega)
  have hy' : pad f.y = false :: (repw p [true, false] ++ b ++ rst T m k) := by
    rw [hy, Grow.flip]; simp [List.append_assoc]
  have h4 := kp_four hK
  have hh := (lk_row hl).2.1
  have hx : 1 ≤ x := by
    refine Int.not_lt.mp fun hx => ?_
    have := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) (Int.le_of_lt (pow_pos' e))
    omega
  rcases spass_split f f' hs hn with ⟨o, ho, hs⟩ | ⟨-, ⟨h0, -⟩ | ⟨p', r', hp', hgs, hs⟩⟩
  · have hM' : fr < 2 ∧ gc f.gs = true ∧ FarCert.Low f.gs x := by
      rcases hMt with ⟨h0, hg, -, hv⟩ | ⟨h0, hg, -, hv⟩ | ⟨h0, t', hg, -, -⟩
      · exact ⟨by omega, hg, hv⟩
      · exact ⟨by omega, hg, hv⟩
      · rw [hg] at ho
        have := core_nonpass (g := (fr, 1)) (by simp [isPass]) ho
        simp at this
    obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e0, e2, S, g, hw, hm, hk⟩ :=
      ck_scanM cw_assoc sQ sQ_lt _ _ _ _ _ _ _ _ T m k hG hS (hC.resolve_left (by omega))
    simp only [scanC, hy', e0, Option.map_some, Option.some.injEq] at hs
    rw [← hs]
    rcases fin_next hk e2 S hm hM g (core_gc _ _ hM'.2.1 ho) (show 0 ≤ x - 1 by omega) (FarCert.low_core hM'.2.2 hx ho)
      (fun _ => core_fr2 ho) (by rw [Int.mul_sub]; omega) hw hK with h | ⟨X', r', h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨T1, X', r', h, h'⟩
  · rw [h0] at hMt; simp [FarCert.Mt, gc] at hMt
  · have hM' : fr ≠ 1 ∧ p' + 1 = (if fr = 0 then 3 else fr + 1) ∧ gc r' = true ∧
        ((fr = 0 ∧ FarCert.Low r' (x / 2 - 2)) ∨ (fr ≠ 0 ∧ FarCert.Low r' x)) := by
      rcases hMt with ⟨rfl, hg, h2, hv⟩ | ⟨h0, -, h2, -⟩ | ⟨h0, t', hg, hg', hv⟩
      · obtain rfl := h2 _ _ hgs
        rw [hgs] at hg hv
        have hr : gc r' = true := by
          rcases gc_cases hg with ⟨-, hf⟩ | ⟨-, h⟩
          · simp [isFar] at hf
          · exact h
        exact ⟨by decide, rfl, hr, Or.inl ⟨rfl, FarCert.low_front hv⟩⟩
      · exact absurd hgs (h2 _ _)
      · rw [hg] at hgs
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hgs
        obtain ⟨rfl, rfl⟩ := hgs
        exact ⟨by omega, by rw [ite_eq_right (by omega)], hg', Or.inr ⟨by omega, hv⟩⟩
    obtain ⟨hf1, hP, hr', hw'⟩ := hM'
    have hE := hE.resolve_left hf1
    rw [← hP] at hE
    simp only [scanE, hy'] at hs
    rw [ite_eq_left (by omega)] at hs
    rcases hw' with ⟨rfl, hv⟩ | ⟨h0, hv⟩
    · simp only [ite_true] at hE
      obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e0, e2, S, g, hw, hm, hk⟩ :=
        ck_scanM cw_assoc sQ sQ_lt _ _ _ _ _ _ _ _ T m k hG hS hE
      rw [e0, Option.map_some, Option.some.injEq] at hs
      rw [← hs]
      have hne : a = [] → Fr2 r' := fun ha => by subst ha; simp [fin] at hk
      have hX' : X ≤ 2 ^ (e + 1) * (x / 2 - 2) + (5 * 2 ^ e + h) := by
        have := Int.mul_le_mul_of_nonneg_left (show x ≤ 2 * (x / 2) + 1 by omega) (Int.le_of_lt (pow_pos' e))
        rw [Int.pow_succ, Int.mul_assoc]
        rw [Int.mul_add] at this
        rw [show (2 : Int) * (x / 2 - 2) = 2 * (x / 2) - 4 by omega, Int.mul_sub]
        omega
      rcases fin_next hk e2 S hm hM g hr' (show -2 ≤ x / 2 - 2 by omega) hv hne hX' hw hK with h | ⟨X', r', h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨T1, X', r', h, h'⟩
    · simp only [h0, ite_false] at hE
      obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e0, e2, S, g, hw, hm, hk⟩ :=
        ck_scanM cw_assoc sQ sQ_lt _ _ _ _ _ _ _ _ T m k hG hS hE
      rw [e0, Option.map_some, Option.some.injEq] at hs
      rw [← hs]
      have hne : a = [] → Fr2 r' := fun ha => by subst ha; simp [fin] at hk
      rcases fin_next hk e2 S hm hM g hr' hx hv hne hX hw hK with h | ⟨X', r', h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨T1, X', r', h, h'⟩

/-! ## After the last token: `0101`'s, then blank -/

/-- With `m` blocks `0101` left the certificate holds if the groups can take `6 * m + 10` more carries. -/
theorem val_one {g : Grp} (hg : cl g = true) {v : Int} (h : 4 ≤ v) : v ≤ FarCert.val [g] v := by
  have h1 := (L_basic hg).1
  have h2 := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ 2 ^ cp g - 1 by have := pow_pos' (cp g); omega)
  simp only [FarCert.val]
  rw [Int.sub_mul, Int.sub_mul] at h2
  omega

theorem nxt_one {g : Grp} (h : g.2 ≠ 1) (v : Int) : FarCert.nxt [g] v = (1, FarCert.val [g] v) := by simp [FarCert.nxt, h]

theorem scan_z4 (p q : Nat) (r : List Bool) : scan p q [] (Z4 ++ r) =
    some (if q = 0 then ([], repw p [false, true] ++ false :: r) else ([(p, q)], false :: r)) := by
  simp only [Z4, List.cons_append, List.nil_append, scan]

theorem pad_z (a : List Bool) (m k : Nat) : pad (a ++ false :: (repw m Z4 ++ zs k)) = a ++ false :: (repw m Z4 ++ zs (k + 4)) := by
  simp only [pad, List.append_assoc, List.cons_append, show [false, false, false, false] = zs 4 from rfl]
  simp only [zs, List.replicate_append_replicate]

theorem cl_C : ((List.range 5).all fun p => decide (p ≤ 1) || cl (2, p)) = true := by decide
theorem cl_E : ((List.range 8).all fun fr => decide (fr ≤ 1) || (List.range 5).all fun p => cl (fr + 1, p + 2)) = true := by decide

theorem usd_zs (k : Nat) : usd (zs k) = true := by
  unfold usd; split
  · rename_i h; simp [zs] at h
    cases k with
    | zero => cases h
    | succ k => cases k with
      | zero => cases h
      | succ k => simp [List.replicate_succ] at h
  · simp [zs]

theorem cert_end : ∀ (m p fr : Nat) (y : List Bool) (k : Nat) (v : Int) (n : Nat), pad y = repw p [false, true] ++ false :: (repw m Z4 ++ zs k) →
    p ≤ 4 → fr ≤ 7 → (fr = 0 → 2 ≤ p) → 6 * m + 10 ≤ v → m + 1 ≤ n → FarCert.cert n fr y v = true := by
  intro m
  induction m with
  | zero =>
    intro p fr y k v n hy hp hf h0 hv hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hz : repw 0 Z4 ++ zs k = zs k := rfl
    rw [Grow.flip, hz] at hy
    simp only [FarCert.cert, hy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hu : ∀ n fr v, FarCert.cert n fr [] v = true := fun n fr v => by cases n <;> simp [FarCert.cert, usd]
    have hu' : ∀ n fr v, FarCert.cert n fr (repw 2 [false, true]) v = true := fun n fr v => by
      cases n <;> simp [FarCert.cert, usd, repw]
    refine Or.inr ⟨Or.inr ⟨by omega, ?_⟩, ?_⟩
    · rw [scan_10s, zs, scan_zeros]
      by_cases hp0 : p = 0
      · subst hp0; simp [hu']
      · simp only [Nat.zero_add, hp0, ite_false, List.all_cons, List.all_nil, Bool.and_true, hu]
        by_cases hp1 : p = 1
        · subst hp1; decide
        · have := List.all_eq_true.mp cl_C p (List.mem_range.mpr (by omega))
          simpa [show ¬ p ≤ 1 by omega] using this
    · by_cases h1 : fr = 1
      · exact Or.inl h1
      · refine Or.inr ?_
        rw [scan_10s, zs, scan_zeros]
        simp only [show ¬ 2 + p = 0 by omega, ite_false, List.isEmpty_cons, Bool.not_false, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, hu, true_and]
        have h := List.all_eq_true.mp cl_E (if fr = 0 then 2 else fr) (List.mem_range.mpr (by split <;> omega))
        simp only [show ¬ (if fr = 0 then 2 else fr) ≤ 1 by split <;> omega, decide_false, Bool.false_or] at h
        have := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
        rw [Nat.add_comm 2 p]
        by_cases h2 : fr = 0
        · subst h2; exact this
        · simpa [h2] using this
  | succ m ih =>
    intro p fr y k v n hy hp hf h0 hv hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Grow.flip, repw_cons, List.append_assoc] at hy
    simp only [FarCert.cert, hy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine Or.inr ⟨Or.inr ⟨by omega, ?_⟩, ?_⟩
    · rw [scan_10s, scan_z4]
      by_cases hp0 : p = 0
      · subst hp0
        simp only [Nat.zero_add, ite_true, List.all_nil, Bool.true_and, FarCert.nxt]
        exact ih 2 0 _ (k + 4) (v - 1) n (pad_z _ m k) (by omega) (by omega) (fun _ => Nat.le_refl _) (by omega) (by omega)
      · simp only [Nat.zero_add, hp0, ite_false, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        by_cases hp1 : p = 1
        · subst hp1
          exact ⟨by decide, ih 0 2 _ (k + 4) (v - 1) n (pad_z [] m k) (by omega) (by omega) (fun h => by cases h) (by omega) (by omega)⟩
        · have hc := List.all_eq_true.mp cl_C p (List.mem_range.mpr (by omega))
          simp only [show ¬ p ≤ 1 by omega, decide_false, Bool.false_or] at hc
          refine ⟨hc, ?_⟩
          rw [nxt_one (g := (2, p)) hp1]
          have := val_one hc (show 4 ≤ v - 1 by omega)
          exact ih 0 1 _ (k + 4) _ n (pad_z [] m k) (by omega) (by omega) (fun h => by cases h) (by omega) (by omega)
    · by_cases h1 : fr = 1
      · exact Or.inl h1
      · refine Or.inr ?_
        rw [scan_10s, scan_z4]
        simp only [show ¬ 2 + p = 0 by omega, ite_false, List.isEmpty_cons, Bool.not_false, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, true_and]
        have h := List.all_eq_true.mp cl_E (if fr = 0 then 2 else fr) (List.mem_range.mpr (by split <;> omega))
        simp only [show ¬ (if fr = 0 then 2 else fr) ≤ 1 by split <;> omega, decide_false, Bool.false_or] at h
        have hc := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
        rw [Nat.add_comm 2 p]
        by_cases h2 : fr = 0
        · subst h2
          simp only [ite_true] at hc ⊢
          refine ⟨hc, ?_⟩
          rw [nxt_one (g := (3, p + 2)) (by simp)]
          have h3 : v - 6 ≤ FarCert.val [(3, p + 2)] (v / 2 - 2) := by
            have : p = 2 ∨ p = 3 ∨ p = 4 := by have := h0 rfl; omega
            rcases this with rfl | rfl | rfl
            · show v - 6 ≤ 2 ^ 1 * (v / 2 - 2) + (-1); omega
            · show v - 6 ≤ 2 ^ 1 * (v / 2 - 2) + (-1); omega
            · show v - 6 ≤ 2 ^ 2 * (v / 2 - 2) + (-1); omega
          exact ih 0 1 _ (k + 4) _ n (pad_z [] m k) (by omega) (by omega) (fun h => by cases h) (by omega) (by omega)
        · simp only [h2, ite_false] at hc ⊢
          refine ⟨hc, ?_⟩
          rw [nxt_one (g := (fr + 1, p + 2)) (by simp)]
          have := val_one hc (show 4 ≤ v by omega)
          exact ih 0 1 _ (k + 4) _ n (pad_z [] m k) (by omega) (by omega) (fun h => by cases h) (by omega) (by omega)

theorem ed_el {M : Nat} {en : Int} {f : XF} (h : Ed M en f) (hen : 48 * M + 83 ≤ en) : El f := by
  obtain ⟨m, k, p, fr, x, hm, hp, hf, h0, hy, hMt, hx⟩ := h
  exact FarCert.cert_el (m + 1) fr f x hMt (cert_end m p fr f.y k x (m + 1) hy hp hf h0 (by omega) (Nat.le_refl _))

/-! ## The race -/

/-- **While the margin lasts, the old tape is used up before the next overflow.** -/
theorem in_el {M : Nat} {en : Int} (hen : 48 * M + 83 ≤ en) : ∀ (n : Nat) (f : XF) (T : List Grp) (X : Int) (r : Nat),
    10 * T.length + r < n → In M en f T X r → El f := by
  intro n
  induction n with
  | zero => intro f T X r h; omega
  | succ n ih =>
    intro f T X r h hI
    have hn := in_novf hI
    cases hs : spass f with
    | none =>
      refine ⟨1, fun i g hi hg => ?_, fun g hg => ?_⟩
      · obtain rfl : i = 0 := by omega
        simp only [sIter, Option.some.injEq] at hg; subst hg; exact hn
      · simp [sIter, hs] at hg
    | some f1 =>
      have h1 : El f1 := by
        rcases in_step hI hs with h1 | ⟨T', X', r', h1, h2⟩
        · exact ed_el h1 hen
        · exact ih f1 T' X' r' (by omega) h1
      exact FarCert.el_later 1 f f1 (by simp [sIter, hs]) (fun i g hi hg => by
        obtain rfl : i = 0 := by omega
        simp only [sIter, Option.some.injEq] at hg; subst hg; exact hn) h1

/-! ## From the overflow, with a known far end -/

theorem tpass_novf {f g : XF} (h : tpass f = some g) : ¬ Ovf f := by
  rintro ⟨q, hq⟩
  have ht : turn (f.gs.dropWhile isPass) = none := by rw [hq]; simp [turn]
  have hc : core f.gs = none := by simp only [core, ht]
  simp only [tpass, hc, ht] at h
  split at h
  · rename_i h1; cases h1
  · cases h

theorem tIter_novf : ∀ (n : Nat) (gs : List Grp) (w r : List Bool) (f : XF), tIter n ⟨gs, w⟩ = some f →
    ∀ i h, i < n → sIter i ⟨gs, w ++ r⟩ = some h → ¬ Ovf h
  | 0, _, _, _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, gs, w, r, f, h, i, g, hi, hg => by
    simp only [tIter] at h
    cases hp : tpass ⟨gs, w⟩ with
    | none => simp [hp] at h
    | some f1 =>
      simp only [hp, Option.bind_some] at h
      cases i with
      | zero =>
        simp only [sIter, Option.some.injEq] at hg; subst hg
        rintro ⟨q, hq⟩; exact tpass_novf hp ⟨q, hq⟩
      | succ i =>
        simp only [sIter, tpass_window gs w r f1 hp, Option.bind_some] at hg
        exact tIter_novf n f1.gs f1.y (pad r) f h i g (by omega) hg

/-- What is known of the groups in front. -/
def bnd (gs : List Grp) : Option (Nat × Int) := match gs with
  | (p, 1) :: t => if 2 ≤ p ∧ gc t = true then (FarCert.best t).map fun x => (p, x) else none
  | gs => if gc gs = true then (FarCert.best gs).map fun x => (1, x) else none

theorem bnd_mt {gs : List Grp} {fr : Nat} {x : Int} (h : bnd gs = some (fr, x)) : FarCert.Mt fr gs x := by
  unfold bnd at h
  split at h
  · rename_i p t
    split at h
    · rename_i hp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x', hx, rfl, rfl⟩ := h
      exact Or.inr (Or.inr ⟨hp.1, t, rfl, hp.2, FarCert.best_low _ _ hx⟩)
    · cases h
  · rename_i hg
    split at h
    · rename_i hp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x', hx, rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨rfl, hp, hg, FarCert.best_low _ _ hx⟩)
    · cases h

/-- After `n` passes over the tokens `H` the reading is in the state `(p, b, _, l)` with the margin `X`. -/
def head (H : List Grp) (n p : Nat) (b : List Bool) (l : Nat) (X : Int) : Bool :=
  match tIter n ⟨[(1, 2)], false :: ([false, true, false, false, true, false] ++ cells H)⟩ with
  | some f => f.y == repw p [false, true] ++ false :: b && decide (l < 10) && match bnd f.gs with
    | some (fr, x) => match lk (p, b, fr, l) with
      | some (e, h, _) => decide (X ≤ 2 ^ e * x + h)
      | none => false
    | none => false
  | none => false

theorem padN_rst (T : List Grp) (m : Nat) : ∀ n k, padN n (rst T m k) = rst T m (k + 4 * n)
  | 0, k => rfl
  | n + 1, k => by
    have : pad (rst T m k) = rst T m (k + 4) := by
      simp only [pad, rst, List.append_assoc, show [false, false, false, false] = zs 4 from rfl]
      simp only [zs, List.replicate_append_replicate]
    rw [padN, this, padN_rst T m n (k + 4)]; congr 1; omega

/-- **The race for a whole tape.** The old tape is `H ++ T` (farthest first), `H` a checked head.  If the margin lasts along `T`, the
old tape is used up at the next overflow, whatever `T` is.  `m` counts the `0101`'s left behind `T` by the epoch before. -/
theorem race {H : List Grp} {n p l : Nat} {b : List Bool} {X : Int} (hh : head H n p b l X = true) (hH : Grow.Good H)
    (T : List Grp) (hT : Grow.Good T) (m k : Nat) (g : XF) (hg : post ⟨(H ++ T).reverse ++ [(1, 4)], repw m Z4 ++ zs k⟩ = some g)
    (hK : Kp (48 * m + 83) (tot sQ l T) X) : El g := by
  have hG : Grow.Good (H ++ T) := fun t h => (List.mem_append.mp h).elim (hH t) (hT t)
  obtain ⟨h1, h2⟩ := grow_first (H ++ T) hG _ g hg
  have hy : g = ⟨[(1, 2)], false :: ([false, true, false, false, true, false] ++ cells H) ++ rst T m (k + 4)⟩ := by
    obtain ⟨gs, y⟩ := g
    simp only at h1 h2; subst h1; subst h2
    simp only [rst, cells, List.map_append, List.flatten_append, List.append_assoc, List.cons_append, List.nil_append]
    simp only [show [false, false, false, false] = zs 4 from rfl, zs, List.replicate_append_replicate]
  unfold head at hh
  split at hh
  case h_2 => cases hh
  rename_i f hf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨hfy, hl10⟩, hh⟩ := hh
  split at hh
  case h_2 => cases hh
  rename_i fr x hb
  split at hh
  case h_2 => cases hh
  rename_i e h r hl
  simp only [decide_eq_true_eq] at hh
  rw [hy]
  refine FarCert.el_later n _ _ (tIter_window n _ _ _ f hf) (tIter_novf n _ _ _ f hf) ?_
  refine in_el (M := m) (en := 48 * m + 83) (Int.le_refl _) _ _ T X r (Nat.lt_succ_self _) ?_
  refine ⟨m, k + 4 + 4 * n + 4, p, b, fr, l, e, h, x, hl, ?_, ⟨by omega, by omega, by omega, fun _ => by omega⟩, Nat.le_refl _, hT, bnd_mt hb,
    hh, hK, hl10⟩
  simp only [hfy, padN_rst]
  have := padN_rst T m 1 (k + 4 + 4 * n)
  simp only [padN] at this
  rw [← this]; simp [pad, List.append_assoc]

/-! ## Walls and gaps of any length, and the two far ends -/

/-- **A wall costs nothing**, however long: `w`'s after a token other than W and `3.3`. -/
theorem kp_wall {en : Int} (T : List Grp) {X : Int} (h : Kp en (tot sQ 2 T) X) : ∀ n, Kp en (tot sQ 2 (List.replicate n (2, 3) ++ T)) X
  | 0 => h
  | n + 1 => by
    show 4 ≤ X ∧ Kp en (tot sQ 2 (List.replicate n (2, 3) ++ T)) (2 ^ 0 * X - 0)
    rw [Int.pow_zero, Int.one_mul, Int.sub_zero]
    exact ⟨kp_four h, kp_wall T h n⟩

/-- **A gap costs one for each W** after the first two. -/
theorem kp_gap {en : Int} (T : List Grp) : ∀ (n : Nat) {X : Int}, Kp en (tot sQ 0 T) (X - n) → Kp en (tot sQ 0 (List.replicate n Runs.W ++ T)) X
  | 0, X, h => by simpa using h
  | n + 1, X, h => by
    show 4 ≤ X ∧ Kp en (tot sQ 0 (List.replicate n Runs.W ++ T)) (2 ^ 0 * X - 1)
    have := kp_four h
    rw [Int.pow_zero, Int.one_mul]
    exact ⟨by omega, kp_gap T n (by rw [show X - 1 - (n : Int) = X - (n + 1 : Nat) by omega]; exact h)⟩

/-- `a w f w w f`. -/
def headA : List Grp := [(2, 5), (2, 3), (3, 5), (2, 3), (2, 3), (3, 5)]
/-- `g f f`. -/
def headG : List Grp := [(2, 6), (3, 5), (3, 5)]
theorem headA_ok : head headA 6 0 [false, true, false, false, true, false, false, true, false, false, true, false] 2 15 = true := by
  decide +kernel
theorem headG_ok : head headG 3 0 [false, true, false, false, true, false, false, true, false, false, true, false] 2 13 = true := by
  decide +kernel

/-- **The race for the two far ends of the later rounds**, with any tape `T` behind them. -/
theorem race_far (H : List Grp) (X : Int) (hH : (H = headA ∧ X = 15) ∨ (H = headG ∧ X = 13)) (T : List Grp) (hT : Grow.Good T) (m k : Nat) (g : XF)
    (hg : post ⟨(H ++ T).reverse ++ [(1, 4)], repw m Z4 ++ zs k⟩ = some g) (hK : Kp (48 * m + 83) (tot sQ 2 T) X) : El g := by
  rcases hH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact race headA_ok (by unfold Grow.Good; decide) T hT m k g hg hK
  · exact race headG_ok (by unfold Grow.Good; decide) T hT m k g hg hK

/-- The far words of both real starts after 16 rounds, behind `headG` and `headA`. -/
def farA : List Grp := runs [((2, 3), 4), ((3, 5), 1), ((2, 3), 4), ((3, 3), 1), ((2, 3), 1), ((3, 3), 1), ((2, 3), 1), ((3, 3), 1), ((2, 3), 7), ((3, 3), 1),
  ((2, 3), 4), ((3, 3), 1), ((2, 3), 12), ((3, 3), 1), ((2, 3), 25), ((3, 3), 1), ((2, 3), 9)]
def farE : List Grp := runs [((2, 3), 4), ((3, 5), 1), ((2, 3), 2), ((3, 3), 3), ((2, 3), 2), ((3, 3), 1), ((2, 3), 1), ((3, 3), 1), ((2, 3), 1), ((3, 3), 1),
  ((2, 3), 2), ((3, 3), 1), ((2, 3), 2), ((3, 3), 1), ((2, 3), 8), ((3, 3), 1), ((2, 3), 2), ((3, 3), 1), ((2, 3), 4), ((3, 3), 1), ((2, 3), 2)]

/-- The margin never falls below its start on them, and is then this large. -/
theorem far_margin : Kp 912 (tot sQ 2 farA) 13 ∧ Kp 22544 (tot sQ 2 farE) 15 := by decide +kernel

end U89727.Cost
