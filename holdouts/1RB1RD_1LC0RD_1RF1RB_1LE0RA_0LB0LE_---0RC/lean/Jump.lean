import DMMap
import TM.PowSieve
import TM.RadixWalk

/-!
# 1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC: many steps of the map at once

The map `next` of `DMMap.lean` on `C(k, a, b)` looks at `a` modulo 2 and 6 and at `b` modulo 2 and 6, and divides by them.  From a state
with one large number `n` on, all numbers are `m n' + b`, where `n'` are the base-6 digits of `n` not yet read.  So they can be kept as
pairs `(m, b)` in the state of a walk on the one number `n'` (`TM/RadixWalk.lean`, base 6), which does many steps at once.  The recursion
of `drainB` is taken one call at a time.
-/

set_option autoImplicit false

namespace H135376.Jump

open TM TM.RadixWalk

/-- The number `m n + b`, for the unread `n`. -/
structure L where
  m : Nat
  b : Int

def cst (b : Int) : L := ⟨0, b⟩

inductive Sym where
  | C (k a b : L)
  /-- `C k a' b'` for the `a'`, `b'` that `drainB b w` gives. -/
  | D (k b w : L)

/-- `6 m n + b` is at least 7 for every `n ≥ 2^27`. -/
def ok (l : L) : Bool := l.m != 0 && decide (-2 ^ 26 ≤ l.b)

/-- After a pass that reads the digit `r` (`d`) or nothing: `x = 6 m q + b`. -/
def lo (d : Bool) (r : Nat) (l : L) : L := if d then ⟨l.m, l.m * r + l.b⟩ else ⟨l.m / 6, l.b⟩

/-- The same as `x = m q + b`. -/
def fu (d : Bool) (r : Nat) (l : L) : L := if d then ⟨6 * l.m, l.m * r + l.b⟩ else l

/-- Only `a` is a large number, but it is not the unread number itself. -/
def fresh (k a b : L) : Bool := k.m == 0 && b.m == 0 && !(a.m == 1 && a.b == 0)

def goC (k a b : L) : Option Sym :=
  if !ok a then none else
  if a.b % 2 = 1 then
    let q : L := ⟨a.m, a.b / 6⟩
    if a.b % 6 = 3 then some (.C (cst 0) ⟨5 * k.m + 6 * q.m + b.m, 5 * k.b + 6 * q.b + b.b + 6⟩ (cst 0))
    else if a.b % 6 = 5 then some (.C (cst 0) ⟨5 * k.m + 5 * q.m, 5 * k.b + 5 * q.b + 6⟩ ⟨b.m + q.m, b.b + q.b + 1⟩)
    else some (.D (cst 0) ⟨b.m + q.m, b.b + q.b - 2⟩ ⟨5 * k.m + 5 * q.m, 5 * k.b + 5 * q.b + 7⟩)
  else if b.m = 0 ∧ b.b = 0 then some (.C (cst 0) ⟨5 * k.m + 15 * a.m, 5 * (k.b + (a.b - 2) / 2) + 6⟩ (cst 0))
  else some (.D ⟨k.m, k.b + 1⟩ b ⟨6 * a.m, a.b - 3⟩)

def goD (k b w : L) : Option Sym :=
  if b.m = 0 ∧ (b.b = 0 ∨ b.b = 1) then some (.C k ⟨w.m, w.b + 1⟩ (cst 0))
  else if b.m = 0 ∧ b.b = 3 then some (.C k ⟨w.m, w.b + 1⟩ (cst 1))
  else if (b.m = 0 ∧ b.b = 5) ∨ (b.m ≠ 0 ∧ ok b = false) then none
  else if b.b % 2 = 0 then some (.C k ⟨15 * b.m + w.m, 5 * (b.b / 2 - 1) + w.b + 6⟩ (cst 0))
  else
    let u := (b.b - 7) / 2
    if u % 3 = 0 then some (.C k ⟨6 * b.m + w.m, 6 * (u / 3) + w.b + 7⟩ (cst 0))
    else if u % 3 = 1 then some (.C k ⟨5 * b.m + w.m, 5 * (u / 3) + w.b + 6⟩ ⟨b.m, u / 3 + 2⟩)
    else some (.D k ⟨b.m, u / 3⟩ ⟨5 * b.m + w.m, 5 * (u / 3) + w.b + 12⟩)

/-- Whether the pass reads a digit. -/
def rds : Sym → Bool
  | .C k a b => !fresh k a b && a.m % 6 != 0
  | .D _ b _ => b.m % 6 != 0

def nxt (s : Sym) (r : Nat) : Option (Sym × Int) :=
  match s with
  | .C k a b =>
    if fresh k a b then (if a.m = 0 then none else some (.C k ⟨1, 0⟩ b, a.b))
    else
      let d := a.m % 6 != 0
      (goC (fu d r k) (lo d r a) (fu d r b)).map fun s => (s, 0)
  | .D k b w =>
    let d := b.m % 6 != 0
    (goD (fu d r k) (lo d r b) (fu d r w)).map fun s => (s, 0)

def W : Walk Sym where
  p := 6
  lp := 3
  gap := 13
  digs s := if rds s then 1 else 0
  mul s := match s with
    | .C k a b => if fresh k a b && a.m != 0 then a.m else 1
    | _ => 1
  nxt := nxt
  need _ := 2 ^ 30

/-! ## The pairs follow the map -/

/-- `x` is `m n + b`. -/
def V (l : L) (n x : Nat) : Prop := (x : Int) = l.m * n + l.b

/-- `x` is `6 m n + b`. -/
def V6 (l : L) (n x : Nat) : Prop := (x : Int) = 6 * (l.m * n) + l.b

/-- The machine comes from `c` to the state `s`. -/
def Rc (c : Config) (s : State) : Prop := ∃ t, steps t c = some (enc s)

/-- The machine comes from `c` to the state behind a symbolic one, with `n` unread. -/
def P (c : Config) : Sym → Nat → Prop
  | .C k a b, n => ∃ k' a' b', V k n k' ∧ V a n a' ∧ V b n b' ∧ Rc c (.C k' a' b')
  | .D k b w, n => ∃ k' b' w', V k n k' ∧ V b n b' ∧ V w n w' ∧ ∀ p, drainB b' w' = some p → Rc c (.C k' p.1 p.2)

theorem Rc.next {c : Config} {s s' : State} (h : Rc c s) (e : next s = some s') : Rc c s' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨k, a, b⟩ := s
  have hs := step_state k a b
  rw [e] at hs
  obtain ⟨u, hu⟩ := hs
  exact ⟨_, steps_seq H135376.trans ht hu⟩

theorem Rc.odd {c : Config} (r : Nat) (hr : r % 2 = 1) : ∀ (q k b : Nat), Rc c (.C k (6 * q + r) b) → Rc c (.C (k + q) r (b + q)) := by
  intro q
  induction q with
  | zero => intro k b h; simpa using h
  | succ q ih =>
    intro k b h
    have h' := ih (k + 1) (b + 1) (h.next (by
      simp only [H135376.next]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 2 <;> omega))
    rwa [show k + 1 + q = k + (q + 1) by omega, show b + 1 + q = b + (q + 1) by omega] at h'

theorem drain0 (w : Nat) : drainB 0 w = some (w + 1, 0) := by rw [drainB]; rfl

theorem drain1 (w : Nat) : drainB 1 w = some (w + 1, 0) := by rw [drainB]; rfl

theorem drain3 (w : Nat) : drainB 3 w = some (w + 1, 1) := by rw [drainB]; rfl

theorem Rc.even {c : Config} : ∀ (j k : Nat), Rc c (.C k (2 * j + 2) 0) → Rc c (.C (k + j) 2 0) := by
  intro j
  induction j with
  | zero => intro k h; simpa using h
  | succ j ih =>
    intro k h
    have h' := ih (k + 1) (h.next (by
      simp only [H135376.next]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), drain0]
      simp only; congr 2 <;> omega))
    rwa [show k + 1 + j = k + (j + 1) by omega] at h'

theorem ok_ge {l : L} {n x : Nat} (h : ok l = true) (hn : 2 ^ 27 ≤ n) (hv : V6 l n x) : 7 ≤ x := by
  simp only [ok, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold V6 at hv
  have : n ≤ l.m * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
  have : (n : Int) ≤ l.m * n := by exact_mod_cast this
  omega

theorem big {d : Bool} {q r : Nat} (hr : r < 6 ^ (if d then 1 else 0)) (hn : 2 ^ 30 ≤ 6 ^ (if d then 1 else 0) * q + r) : 2 ^ 27 ≤ q := by
  cases d
  · simp only [Bool.false_eq_true, ite_false, Nat.pow_zero] at *; omega
  · simp only [ite_true, Nat.pow_one] at *; omega

theorem v_fu {l : L} {d : Bool} {q r x : Nat} (h : V l (6 ^ (if d then 1 else 0) * q + r) x) (hr : r < 6 ^ (if d then 1 else 0)) :
    V (fu d r l) q x := by
  unfold V fu at *
  cases d
  · simp only [Bool.false_eq_true, ite_false, Nat.pow_zero] at *
    have : r = 0 := by omega
    subst this; rw [h]; simp
  · simp only [ite_true, Nat.pow_one] at *; rw [h]; push_cast; grind

theorem v_lo {l : L} {d : Bool} {q r x : Nat} (h : V l (6 ^ (if d then 1 else 0) * q + r) x) (hr : r < 6 ^ (if d then 1 else 0))
    (hd : d = false → l.m % 6 = 0) : V6 (lo d r l) q x := by
  unfold V at h
  unfold V6 lo
  cases d
  · simp only [Bool.false_eq_true, ite_false, Nat.pow_zero] at *
    have : r = 0 := by omega
    subst this
    have h6 : l.m = 6 * (l.m / 6) := by have := hd trivial; omega
    rw [h]; generalize l.m / 6 = y at *; rw [h6]; push_cast; grind
  · simp only [ite_true, Nat.pow_one] at *; rw [h]; push_cast; grind

/-- Linear arithmetic on the values, with the products `m n` as atoms. -/
macro "vals" : tactic =>
  `(tactic| (simp only [V, V6, cst, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_assoc, Int.natCast_zero, Int.zero_mul,
    show ((5 : Nat) : Int) = 5 from rfl, show ((6 : Nat) : Int) = 6 from rfl, show ((15 : Nat) : Int) = 15 from rfl] at *; omega))

theorem goC_ok {c : Config} {n : Nat} (hn : 2 ^ 27 ≤ n) {k a b : L} {k' a' b' : Nat} {s : Sym} (hk : V k n k') (ha : V6 a n a') (hb : V b n b')
    (h : Rc c (.C k' a' b')) (e : goC k a b = some s) : P c s n := by
  unfold goC at e
  split at e
  · cases e
  next hok =>
  have h7 := ok_ge (by simpa using hok) hn ha
  have hbig : n ≤ a.m * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by
    intro h0; simp [ok, h0] at hok))
  have hbig' : (n : Int) ≤ a.m * n := by exact_mod_cast hbig
  have hob : -2 ^ 26 ≤ a.b := by simp [ok] at hok; omega
  split at e
  · next hodd =>
    simp only at e
    have hq : ∀ r : Nat, a.b % 6 = r → r % 2 = 1 → a' = 6 * (a' / 6) + r ∧ V ⟨a.m, a.b / 6⟩ n (a' / 6) := by
      intro r h1 h2
      constructor
      · vals
      · vals
    split at e
    · next h3 =>
      cases e
      obtain ⟨h4, h5⟩ := hq 3 h3 rfl
      rw [h4] at h
      have h' := (h.odd 3 rfl).next (s' := .C 0 (5 * (k' + a' / 6) + (b' + a' / 6) + 6) 0) (by simp [H135376.next])
      exact ⟨0, _, 0, by vals, by vals, by vals, h'⟩
    split at e
    · next h3 =>
      cases e
      obtain ⟨h4, h5⟩ := hq 5 h3 rfl
      rw [h4] at h
      have h' := (h.odd 5 rfl).next (s' := .C 0 (5 * (k' + a' / 6) + 6) (b' + a' / 6 + 1)) (by simp [H135376.next])
      exact ⟨0, _, _, by vals, by vals, by vals, h'⟩
    · next h3 h3' =>
      cases e
      obtain ⟨h4, h5⟩ := hq 1 (by omega) rfl
      rw [h4] at h
      have h' := h.odd 1 rfl
      have hge : 2 ≤ a' / 6 := by vals
      refine ⟨0, b' + a' / 6 - 2, 5 * (k' + a' / 6) + 7, by vals, by vals, by vals, ?_⟩
      intro p hp
      refine h'.next ?_
      simp only [H135376.next]
      simp only [ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hp, ite_eq_right (by omega)]
  · next heven =>
    have he : a' % 2 = 0 := by vals
    split at e
    · next h0 =>
      cases e
      have hb0 : b' = 0 := by unfold V at hb; rw [h0.1, h0.2] at hb; simp at hb; omega
      subst hb0
      rw [show a' = 2 * ((a' - 2) / 2) + 2 by omega] at h
      have h' := (h.even).next (s' := .C 0 (5 * (k' + (a' - 2) / 2) + 6) 0) (by simp [H135376.next])
      exact ⟨0, _, 0, by vals, by vals, by vals, h'⟩
    · cases e
      refine ⟨k' + 1, b', a' - 3, by vals, hb, by vals, ?_⟩
      intro p hp
      refine h.next ?_
      simp only [H135376.next]
      rw [ite_eq_left he, ite_eq_right (by omega), ite_eq_right (by omega), hp]

theorem goD_ok {c : Config} {n : Nat} (hn : 2 ^ 27 ≤ n) {k b w : L} {k' b' w' : Nat} {s : Sym} (hk : V k n k') (hb : V6 b n b') (hw : V w n w')
    (h : ∀ p, drainB b' w' = some p → Rc c (.C k' p.1 p.2)) (e : goD k b w = some s) : P c s n := by
  unfold goD at e
  have hc : b.m = 0 → (b' : Int) = b.b := by intro h0; unfold V6 at hb; rw [h0] at hb; simpa using hb
  split at e
  · next h0 =>
    cases e
    have h1 := hc h0.1
    have h2 : drainB b' w' = some (w' + 1, 0) := by
      have : b' = 0 ∨ b' = 1 := by omega
      rcases this with rfl | rfl
      · exact drain0 _
      · exact drain1 _
    exact ⟨k', w' + 1, 0, hk, by vals, by vals, h _ h2⟩
  split at e
  · next h0 =>
    cases e
    have h1 := hc h0.1
    have : b' = 3 := by omega
    subst this
    exact ⟨k', w' + 1, 1, hk, by vals, by vals, h _ (drain3 _)⟩
  split at e
  · cases e
  next n1 n2 n3 =>
  have hge : b' = 2 ∨ b' = 4 ∨ b' = 6 ∨ 7 ≤ b' := by
    by_cases h0 : b.m = 0
    · have h1 := hc h0
      simp only [h0, true_and, ne_eq, not_true_eq_false, false_and, or_false] at n1 n2 n3
      omega
    · right; right; right
      refine ok_ge ?_ hn hb
      cases ho : ok b
      · exact absurd (Or.inr ⟨h0, ho⟩) n3
      · rfl
  clear n1 n2 n3 hc
  split at e
  · next heven =>
    cases e
    have he : b' % 2 = 0 := by vals
    have h2 : drainB b' w' = some (5 * (b' / 2 - 1) + w' + 6, 0) := by
      rw [drainB, ite_eq_left he, ite_eq_right (by omega)]
    exact ⟨k', _, 0, hk, by clear h; vals, by clear h; vals, h _ h2⟩
  · next hodd =>
    have he : ¬ b' % 2 = 0 := by clear h; vals
    have h7 : 7 ≤ b' := by omega
    have hdr : drainB b' w' = if (b' / 2 - 3) % 3 = 0 then some (6 * ((b' / 2 - 3) / 3) + w' + 7, 0)
        else if (b' / 2 - 3) % 3 = 1 then some (5 * ((b' / 2 - 3) / 3) + w' + 6, (b' / 2 - 3) / 3 + 2)
        else drainB ((b' / 2 - 3) / 3) (5 * ((b' / 2 - 3) / 3) + w' + 12) := by
      rw [drainB, ite_eq_right he, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hdr] at h
    simp only at e
    split at e
    · cases e
      rw [ite_eq_left (by clear h hdr; vals)] at h
      exact ⟨k', _, 0, hk, by clear h hdr; vals, by clear h hdr; vals, h _ rfl⟩
    split at e
    · cases e
      rw [ite_eq_right (by clear h hdr; vals), ite_eq_left (by clear h hdr; vals)] at h
      exact ⟨k', _, _, hk, by clear h hdr; vals, by clear h hdr; vals, h _ rfl⟩
    · cases e
      rw [ite_eq_right (by clear h hdr; vals), ite_eq_right (by clear h hdr; vals)] at h
      exact ⟨k', _, _, hk, by clear h hdr; vals, by clear h hdr; vals, h⟩

theorem rule (c : Config) : RadixWalk.Rule W (P c) := by
  intro s q r s' a hr hn hx hP
  cases s with
  | C k l b =>
    obtain ⟨k', a', b', hk, ha, hb, h⟩ := hP
    simp only [W, rds, nxt] at hr hn hx hk ha hb ⊢
    split at hx
    · next hf =>
      split at hx
      · cases hx
      next h0 =>
      cases hx
      simp only [hf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Nat.pow_zero] at hr hk ha hb ⊢
      have : r = 0 := by omega
      subst this
      simp only [fresh, Bool.and_eq_true, beq_iff_eq] at hf
      refine ⟨a', ⟨k', a', b', ?_, ?_, ?_, h⟩, ?_⟩
      · unfold V at hk ⊢; rw [hf.1.1] at hk ⊢; simpa using hk
      · unfold V; simp
      · unfold V at hb ⊢; rw [hf.1.2] at hb ⊢; simpa using hb
      · unfold V at ha; rw [ha]; simp [h0]
    · next hf =>
      have hf' : fresh k l b = false := by simpa using hf
      simp only [hf', Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false] at hr hn hk ha hb ⊢
      simp only [Option.map_eq_some_iff] at hx
      obtain ⟨s₁, hg, e⟩ := hx
      cases e
      have hq := big hr hn
      exact ⟨q, goC_ok hq (v_fu hk hr) (v_lo ha hr (by intro hd; simpa using hd)) (v_fu hb hr) h hg, by simp⟩
  | D k l w =>
    obtain ⟨k', b', w', hk, hb, hw, h⟩ := hP
    simp only [W, rds, nxt] at hr hn hx hk hb hw ⊢
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨s₁, hg, e⟩ := hx
    cases e
    have hq := big hr hn
    exact ⟨q, goD_ok hq (v_fu hk hr) (v_lo hb hr (by intro hd; simpa using hd)) (v_fu hw hr) h hg, by simp⟩

theorem mul_pos (s : Sym) : 0 < W.mul s := by
  cases s with
  | D => exact Nat.one_pos
  | C k a b =>
    simp only [W]; split
    · next h => simp at h; omega
    · decide

/-! ## The run from blank tape -/

theorem len_le {t k a b : Nat} (h : steps t init = some (enc (.C k a b))) : a ≤ t := by
  cases a with
  | zero => omega
  | succ a =>
    have hr : ∀ (n i : Nat) (X : Tape), i < n → rep n [true] X i = true := by
      intro n
      induction n with
      | zero => intro i X h; omega
      | succ n ih =>
        intro i X h
        cases i with
        | zero => rfl
        | succ i => exact ih i X (by omega)
    have := TM.PowSieve.time_ge h (i := a + 3) (Or.inr (hr (a + 1) a _ (by omega)))
    omega

/-- The map with its loops at once: `a` down by 6 (odd), or by 2 (even, `b = 0`). -/
def fast : State → Option State
  | .C k a b =>
    if a % 2 = 1 ∧ 7 ≤ a then some (.C (k + a / 6) (a % 6) (b + a / 6))
    else if a % 2 = 0 ∧ 4 ≤ a ∧ b = 0 then some (.C (k + (a - 2) / 2) 2 0)
    else H135376.next (.C k a b)

def fasts : Nat → State → Option State
  | 0, s => some s
  | m + 1, s => (fast s).bind (fasts m)

theorem fast_ok {c : Config} {s s' : State} (h : Rc c s) (e : fast s = some s') : Rc c s' := by
  obtain ⟨k, a, b⟩ := s
  simp only [fast] at e
  split at e
  · cases e
    rw [show a = 6 * (a / 6) + a % 6 by omega] at h
    exact h.odd _ (by omega)
  split at e
  · next h1 =>
    cases e
    obtain ⟨h1, h2, rfl⟩ := h1
    rw [show a = 2 * ((a - 2) / 2) + 2 by omega] at h
    exact h.even
  · exact h.next e

theorem fasts_ok {c : Config} : ∀ (m : Nat) (s s' : State), Rc c s → fasts m s = some s' → Rc c s' := by
  intro m
  induction m with
  | zero => intro s s' h e; cases e; exact h
  | succ m ih =>
    intro s s' h e
    simp only [fasts, Option.bind_eq_some_iff] at e
    obtain ⟨s₁, e₁, e₂⟩ := e
    exact ih s₁ s' (fast_ok h e₁) e₂

/-- Single passes on the whole number, until the state is a `C` with `a ≥ 10^e`; at most `f`. -/
def done (e : Nat) : Nat → Sym → Nat → Bool
  | 0, _, _ => false
  | f + 1, s, n =>
    (match s with
      | .C _ a _ => decide (((10 ^ e : Nat) : Int) ≤ a.m * n + a.b)
      | .D .. => false) ||
    let D := 6 ^ W.digs s
    decide (2 ^ 30 ≤ n) && match nxt s (n % D) with
      | some (s', a) => done e f s' (W.mul s * (n / D : Nat) + a).toNat
      | none => false

theorem done_ok {e : Nat} : ∀ (f : Nat) (s : Sym) (n : Nat), P init s n → done e f s n = true → ∃ t c, 10 ^ e ≤ t ∧ steps t init = some c := by
  intro f
  induction f with
  | zero => intro s n _ h; cases h
  | succ f ih =>
    intro s n hp h
    simp only [done, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h⟩
    · cases s with
      | D => cases h
      | C k a b =>
        obtain ⟨k', a', b', -, ha, -, t, ht⟩ := hp
        have h3 := of_decide_eq_true h
        unfold V at ha
        rw [← ha] at h3
        exact ⟨t, _, Nat.le_trans (by exact_mod_cast h3) (len_le ht), ht⟩
    · split at h
      case h_2 => cases h
      next s' a hn =>
      have e₁ := Nat.div_add_mod n (6 ^ W.digs s)
      obtain ⟨n', p', e'⟩ := rule init s (n / 6 ^ W.digs s) (n % 6 ^ W.digs s) s' a (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (by show 2 ^ 30 ≤ _; rw [show W.p = 6 from rfl, e₁]; exact of_decide_eq_true h1) hn (by rw [show W.p = 6 from rfl, e₁]; exact hp)
      rw [← e', Int.toNat_natCast] at h
      exact ih s' n' p' h

/-- `m` steps one by one, then jumps until the unread number has more than `B` binary digits; then `a ≥ 10^e`. -/
def far (e B m f : Nat) : Bool := match fasts m start with
  | some (.C k a b) => match RadixWalk.run W B f (.C (cst k) ⟨1, 0⟩ (cst b)) a with
    | some (s, n) => done e 20 s n
    | _ => false
  | none => false

/-- **Bounded run.** If `far e B m f` evaluates to `true`, the machine does not halt in its first `10^e` steps. -/
theorem far_sound {e B m f : Nat} (h : far e B m f = true) : ∀ t, t ≤ 10 ^ e → ∃ c, steps t init = some c := by
  unfold far at h
  split at h
  case h_2 => cases h
  next k a b e0 =>
  split at h
  case h_2 => cases h
  next s n hw =>
  obtain ⟨u, hu⟩ := fasts_ok m _ _ ⟨10, init_start⟩ e0
  obtain ⟨hp, -⟩ := run_sound (by decide) mul_pos (rule init) B f _ _ _ _ hw
    ⟨k, a, b, by unfold V cst; simp, by unfold V; simp, by unfold V cst; simp, u, hu⟩
  obtain ⟨t, c, h2, ht⟩ := done_ok 20 s n hp h
  exact TM.PowSieve.runs_to fun _ => ⟨t, _, h2, ht⟩

end H135376.Jump

#print axioms H135376.Jump.far_sound
