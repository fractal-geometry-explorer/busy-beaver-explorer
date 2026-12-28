import TM
import Std.Data.HashMap

/-!
# Round trips that take running parities: 2^k of them at once

For tables whose round trip acts on a long word of bits, cut into slots of a fixed width, by replacing every bit by the
parity of all bits up to it, counted from a fixed end of the tape.  At the other end is a *zone*, a short piece of tape in no
slot form.  A round trip gives it one bit, the last parity; the zone changes and appends slots at its side, and never takes one away.

* `Dat`, `Rule`: the data of such a table (what a slot is, what the two sweeps carry) and what has to be proved of it, one
  slot at a time.  `trip`: a round trip then does the above, for any number of slots.
* So with `u` the bits as a number (nearest to the fixed end lowest, below them a 1 for the fixed end itself) a round trip is
  `u ↦ u / (1 + z)` over GF(2), and `2^k` of them are `u ↦ u / (1 + z^(2^k))`.  The bits that the zone gets in that time
  depend only on the highest `2^k` bits of that quotient: `rec'` finds them by a recursion over halves (`rec_ok`).
* `run`, `run_ok`: long runs with few operations on large numbers.  The zone's moves come from a table that is built by a search
  (`build`) and then checked entry by entry (`Tab.ok`), so the search needs no proof.  `go_ok` is the statement to use.

The zone is at the left end here and the fixed end at the right; a table with the two exchanged is read in a mirror (`mtab`).
The first machines this was made for: 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- and five others with its tapes.
-/

namespace TM.Parity

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))

/-- At least `N` steps lead from `a` to `b`. -/
def Rc (N : Nat) (a b : Cfg Q) : Prop := ∃ n, N ≤ n ∧ steps δ n a = some b

variable {δ} in
theorem Rc.seq {M N : Nat} {a b c : Cfg Q} (h : Rc δ M a b) (h' : Rc δ N b c) : Rc δ (M + N) a c := by
  obtain ⟨m, h1, h2⟩ := h; obtain ⟨n, h3, h4⟩ := h'
  exact ⟨m + n, by omega, steps_seq δ h2 h4⟩

variable {δ} in
theorem Rc.mono {M N : Nat} {a b : Cfg Q} (h : Rc δ M a b) (hN : N ≤ M) : Rc δ N a b := by
  obtain ⟨m, h1, h2⟩ := h; exact ⟨m, by omega, h2⟩

/-- The data of a table with this rule.  `blk`: a slot; `pre m`, `mst m`: what the sweep to the left has behind it in mode `m`,
and its state; `out m s`: what it leaves for a slot `s`; `X`: the fixed end; `car m`, `R`: what the sweep to the right has
behind it, and its state.  `a`, `b`: steps for a slot on the way there and back; `c`: least steps for a slot on average, the
unevenness of the modes `e` counted in. -/
structure Dat (Q : Type) where
  blk : Bool → List Bool
  pre : Bool → List Bool
  mst : Bool → Q
  out : Bool → Bool → List Bool
  X : List Bool
  car : Bool → List Bool
  R : Q
  a : Bool → Bool → Nat
  b : Bool → Bool → Nat
  c : Nat
  e : Bool → Nat
  E : Nat

/-- The rule, one slot at a time, for any tape around it. -/
structure Rule (d : Dat Q) : Prop where
  left : ∀ m s L Y, Rc δ (d.a m s) ⟨app (d.blk s) L, app (d.pre m) Y, d.mst m⟩
    ⟨L, app (d.pre (bne m s)) (app (d.out m s) Y), d.mst (bne m s)⟩
  right : ∀ m s L Y, Rc δ (d.b m s) ⟨app (d.car (bne m s)) L, app (d.out m s) Y, d.R⟩
    ⟨app (d.car m) (app (d.blk (bne m s)) L), Y, d.R⟩
  turn : ∀ L, Rc δ 0 ⟨app (d.car true) L, app d.X blank, d.R⟩ ⟨L, app (d.pre true) (app d.X blank), d.mst true⟩
  cost : ∀ m s, d.c + d.e m ≤ d.a m s + d.b m s + d.e (bne m s)
  top : ∀ m, d.e m ≤ d.E

variable {δ} {d : Dat Q}

/-- Slots in front of a tape, the nearest first. -/
def blks (d : Dat Q) : List Bool → Tape → Tape
  | [], L => L
  | s :: ss, L => app (d.blk s) (blks d ss L)

theorem blks_append (a b : List Bool) (L : Tape) : blks d (a ++ b) L = blks d a (blks d b L) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, blks, ih]

/-- Running parities. -/
def dig : Bool → List Bool → List Bool
  | _, [] => []
  | m, s :: ss => bne m s :: dig (bne m s) ss

/-- The last parity. -/
def aft : Bool → List Bool → Bool
  | m, [] => m
  | m, s :: ss => aft (bne m s) ss

/-- Both sweeps over the slots with whatever the left end makes of it in between. -/
theorem sweeps (h : Rule δ d) (z L' : Tape) (W : List Bool) : ∀ (m : Bool) (Y : Tape),
    (∀ Y', Rc δ 0 ⟨z, app (d.pre (aft m W)) Y', d.mst (aft m W)⟩ ⟨app (d.car (aft m W)) L', Y', d.R⟩) →
    Rc δ (d.c * W.length + d.e m - d.E) ⟨blks d W z, app (d.pre m) Y, d.mst m⟩
      ⟨app (d.car m) (blks d (dig m W) L'), Y, d.R⟩ := by
  induction W with
  | nil => intro m Y hz; exact (hz Y).mono (by have := h.top m; simp; omega)
  | cons s W ih =>
    intro m Y hz
    have h1 := h.left m s (blks d W z) Y
    have h2 := ih (bne m s) (app (d.out m s) Y) hz
    have h3 := h.right m s (blks d (dig (bne m s) W) L') Y
    refine Rc.mono (Rc.seq (Rc.seq h1 h2) h3) ?_
    have h4 := h.cost m s
    rw [List.length_cons, Nat.mul_succ]
    generalize d.c * W.length = x
    omega

/-- The configuration at the start of a sweep to the left: slots `W`, zone `z`. -/
def cfg0 (d : Dat Q) (W z : List Bool) : Cfg Q :=
  ⟨blks d W (app z blank), app (d.pre true) (app d.X blank), d.mst true⟩

/-- What a move of the zone is: in mode `m` it goes from `z` to `z'` and appends the slots `p`. -/
def Move (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (m : Bool) (z p z' : List Bool) : Prop :=
  ∀ Y, Rc δ 0 ⟨app z blank, app (d.pre m) Y, d.mst m⟩ ⟨app (d.car m) (blks d p (app z' blank)), Y, d.R⟩

theorem trip0 (h : Rule δ d) {W z p z' : List Bool} (hz : Move δ d (aft true W) z p z') :
    Rc δ (d.c * W.length - d.E) (cfg0 d W z) (cfg0 d (dig true W ++ p) z') := by
  have h1 := sweeps h (app z blank) (blks d p (app z' blank)) W true (app d.X blank) hz
  have h2 := h.turn (blks d (dig true W) (blks d p (app z' blank)))
  unfold cfg0
  rw [blks_append]
  exact Rc.mono (h1.seq h2) (by omega)

/-! ## Slots as numbers -/

/-- The lowest `n` bits of a number as a word, lowest first. -/
def up : Nat → Nat → List Bool
  | _, 0 => []
  | x, n + 1 => x.testBit 0 :: up (x >>> 1) n

theorem up_length (n : Nat) : ∀ x, (up x n).length = n := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp [up, ih]

theorem tb1 (x k : Nat) : (x >>> 1).testBit k = x.testBit (k + 1) := by
  rw [Nat.testBit_shiftRight, Nat.add_comm]

theorem up_congr (n : Nat) : ∀ x y : Nat, (∀ i, i < n → x.testBit i = y.testBit i) → up x n = up y n := by
  induction n with
  | zero => intro x y _; rfl
  | succ n ih =>
    intro x y h
    simp only [up]
    rw [h 0 (by omega), ih (x >>> 1) (y >>> 1) (fun i hi => by rw [tb1, tb1]; exact h _ (by omega))]

theorem up_add (n e : Nat) : ∀ x, up x (n + e) = up x n ++ up (x >>> n) e := by
  induction n with
  | zero => intro x; simp [up]
  | succ n ih =>
    intro x
    rw [show n + 1 + e = (n + e) + 1 by omega]
    simp only [up, List.cons_append, ih]
    rw [← Nat.shiftRight_add, Nat.add_comm 1 n]

/-- Bit `i` of `u / (1 + z^J)`. -/
def D (J : Nat) (u : Nat → Bool) (i : Nat) : Bool :=
  if h : 0 < J ∧ J ≤ i then bne (u i) (D J u (i - J)) else u i
termination_by i
decreasing_by omega

theorem D_lt {J : Nat} {u : Nat → Bool} {i : Nat} (h : i < J) : D J u i = u i := by
  rw [D]; simp [show ¬ J ≤ i by omega]

theorem D_ge {J : Nat} {u : Nat → Bool} {i : Nat} (h0 : 0 < J) (h : J ≤ i) : D J u i = bne (u i) (D J u (i - J)) := by
  rw [D]; simp [h0, h]

theorem D_not {J : Nat} {u : Nat → Bool} {i : Nat} (h : ¬(0 < J ∧ J ≤ i)) : D J u i = u i := by
  rw [D]; simp [h]

theorem D_congr {J : Nat} {u v : Nat → Bool} : ∀ i, (∀ k, k ≤ i → u k = v k) → D J u i = D J v i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases hc : 0 < J ∧ J ≤ i
    · rw [D_ge hc.1 hc.2, D_ge hc.1 hc.2, h i (Nat.le_refl _), ih (i - J) (by omega) (fun k hk => h k (by omega))]
    · rw [D_not hc, D_not hc]; exact h i (Nat.le_refl _)

/-- The recurrence has one solution. -/
theorem D_uniq {J n : Nat} {u v : Nat → Bool} (h : ∀ i, i < n → v i = bne (u i) (decide (0 < J ∧ J ≤ i) && v (i - J))) :
    ∀ i, i < n → v i = D J u i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rw [h i hi, D]
    split
    · rename_i hc
      rw [ih (i - J) (by omega) (by omega)]; simp [hc]
    · rename_i hc; simp [hc]

/-- In terms of `u / (1 + z^(2J))`: `u / (1 + z^J)` is that plus its shift by `J`. -/
theorem D_half {J : Nat} (hJ : 0 < J) (u : Nat → Bool) (i : Nat) :
    D J u i = bne (D (2 * J) u i) (decide (J ≤ i) && D (2 * J) u (i - J)) := by
  symm
  apply D_uniq (n := i + 1) (v := fun i => bne (D (2 * J) u i) (decide (J ≤ i) && D (2 * J) u (i - J))) _ i (by omega)
  intro i _
  by_cases h1 : J ≤ i
  · by_cases h2 : 2 * J ≤ i
    · simp only [h1, hJ, decide_true, Bool.true_and, and_self, D_ge (show 0 < 2 * J by omega) h2, show J ≤ i - J by omega,
        show i - J - J = i - 2 * J by omega]
      cases u i <;> cases D (2 * J) u (i - 2 * J) <;> cases D (2 * J) u (i - J) <;> rfl
    · simp only [h1, hJ, decide_true, Bool.true_and, and_self, show ¬ J ≤ i - J by omega, decide_false, Bool.false_and,
        D_lt (show i < 2 * J by omega)]
      simp
  · simp [h1, D_lt (show i < 2 * J by omega)]

/-- Dividing twice by `1 + z^J` is dividing by `1 + z^(2J)`. -/
theorem D_twice {J : Nat} (hJ : 0 < J) (u : Nat → Bool) (i : Nat) : D J (D J u) i = D (2 * J) u i := by
  symm
  apply D_uniq (n := i + 1) _ i (by omega)
  intro i _
  rw [D_half hJ]
  by_cases h1 : J ≤ i
  · simp [h1, hJ]
  · simp [h1]

theorem dig_up (n : Nat) : ∀ (u : Nat) (m : Bool) (v : Nat), (∀ i, i < n → v.testBit i = bne (u.testBit i) (if i = 0 then m else v.testBit (i - 1))) →
    dig m (up u n) = up v n ∧ aft m (up u n) = (if n = 0 then m else v.testBit (n - 1)) := by
  induction n with
  | zero => intro u m v _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro u m v h
    have h0 := h 0 (by omega)
    simp only [↓reduceIte] at h0
    have h1 : bne m (u.testBit 0) = v.testBit 0 := by rw [h0]; cases m <;> cases u.testBit 0 <;> rfl
    obtain ⟨a, b⟩ := ih (u >>> 1) (v.testBit 0) (v >>> 1) (by
      intro i hi
      rw [tb1, tb1, h (i + 1) (by omega)]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · simp only [hi0, ↓reduceIte, tb1, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, Nat.add_sub_cancel]
        rw [show i - 1 + 1 = i by omega])
    simp only [up, dig, aft, h1, a, b]
    refine ⟨trivial, ?_⟩
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, tb1, Nat.add_sub_cancel]
      rw [show n - 1 + 1 = n by omega]

/-- The configuration of a number of `n` bits: bit 0 is a 1, the others are the slots. -/
def cf (d : Dat Q) (u n : Nat) (z : List Bool) : Cfg Q := cfg0 d (up (u >>> 1) (n - 1)) z

/-- The least number of steps of a round trip. -/
def cost (d : Dat Q) (n : Nat) : Nat := d.c * (n - 1) - d.E

theorem cost_mono (d : Dat Q) {n m : Nat} (h : n ≤ m) : cost d n ≤ cost d m := by
  unfold cost
  have := Nat.mul_le_mul_left d.c (show n - 1 ≤ m - 1 by omega)
  omega

/-- **One round trip on numbers.** -/
theorem trip (h : Rule δ d) {u v n T e : Nat} {z z' : List Bool} (hn : 1 ≤ n) (h0 : u.testBit 0 = true)
    (hv : ∀ i, i < n → v.testBit i = D 1 u.testBit i) (ht : ∀ i, i < e → v.testBit (n + i) = T.testBit i)
    (hz : Move δ d (D 1 u.testBit (n - 1)) z (up T e) z') :
    Rc δ (cost d n) (cf d u n z) (cf d v (n + e) z') := by
  have r0 : v.testBit 0 = true := by rw [hv 0 (by omega), D_lt (by omega), h0]
  have hr : ∀ i, 0 < i → i < n → v.testBit i = bne (u.testBit i) (v.testBit (i - 1)) := by
    intro i hi hi'
    rw [hv i hi', D_ge (by omega) hi, ← hv (i - 1) (by omega)]
  obtain ⟨a, b⟩ := dig_up (n - 1) (u >>> 1) true (v >>> 1) (by
    intro i hi
    rw [tb1, tb1, hr (i + 1) (by omega) (by omega)]
    by_cases hi0 : i = 0
    · subst hi0; simp [r0]
    · rw [ite_eq_right hi0, tb1, show i - 1 + 1 = i + 1 - 1 by omega])
  have b' : aft true (up (u >>> 1) (n - 1)) = D 1 u.testBit (n - 1) := by
    rw [b, ← hv (n - 1) (by omega)]
    by_cases h2 : n - 1 = 0
    · rw [ite_eq_left h2, h2, r0]
    · rw [ite_eq_right h2, tb1, show n - 1 - 1 + 1 = n - 1 by omega]
  have key := trip0 (z := z) (z' := z') (p := up T e) h (b' ▸ hz)
  unfold cf
  rw [show n + e - 1 = (n - 1) + e by omega, up_add, ← a, ← Nat.shiftRight_add, show 1 + (n - 1) = n by omega]
  rw [show up (v >>> n) e = up T e from up_congr e _ _ (fun i hi => by rw [Nat.testBit_shiftRight]; exact ht i hi)]
  refine key.mono ?_
  rw [up_length]; exact Nat.le_refl _

/-! ## The zone's moves -/

/-- A run on a finite piece of tape: left of it blank tape, right of it unknown tape, which the run may not read.  It ends when
the head leaves the piece to the right. -/
def prun (δ : Q → Bool → Option (Bool × Dir × Q)) : Nat → List Bool → List Bool → Q → Option (List Bool × Q)
  | _, l, [], q => some (l, q)
  | 0, _, _ :: _, _ => none
  | f + 1, l, y :: r, q =>
    match δ q y with
    | none => none
    | some (w, .R, q') => prun δ f (w :: l) r q'
    | some (w, .L, q') => prun δ f l.tail (l.headD false :: w :: r) q'

theorem prun_ok : ∀ (f : Nat) (l r : List Bool) (q : Q) (l' : List Bool) (q' : Q), prun δ f l r q = some (l', q') →
    ∀ Y, Rc δ 0 ⟨app l blank, app r Y, q⟩ ⟨app l' blank, Y, q'⟩ := by
  intro f
  induction f with
  | zero =>
    intro l r q l' q' h Y
    cases r with
    | nil => simp only [prun, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact ⟨0, by omega, rfl⟩
    | cons y r => simp [prun] at h
  | succ f ih =>
    intro l r q l' q' h Y
    cases r with
    | nil => simp only [prun, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact ⟨0, by omega, rfl⟩
    | cons y r =>
      simp only [prun] at h
      cases ht : δ q y with
      | none => rw [ht] at h; simp at h
      | some t =>
        obtain ⟨w, dr, q1⟩ := t
        rw [ht] at h
        cases dr with
        | R =>
          have h1 : steps δ 1 ⟨app l blank, app (y :: r) Y, q⟩ = some ⟨app (w :: l) blank, app r Y, q1⟩ := by
            simp only [steps, step, app]
            rw [show cons y (app r Y) 0 = y from rfl, ht]; rfl
          exact (Rc.seq ⟨1, Nat.zero_le _, h1⟩ (ih _ _ _ _ _ h Y)).mono (Nat.zero_le _)
        | L =>
          have h1 : steps δ 1 ⟨app l blank, app (y :: r) Y, q⟩ =
              some ⟨app l.tail blank, app (l.headD false :: w :: r) Y, q1⟩ := by
            simp only [steps, step, app]
            rw [show cons y (app r Y) 0 = y from rfl, ht]
            simp only [app_tail, app_head]
            rfl
          exact (Rc.seq ⟨1, Nat.zero_le _, h1⟩ (ih _ _ _ _ _ h Y)).mono (Nat.zero_le _)

/-- Two words that differ only in 0s at the end. -/
def same0 : List Bool → List Bool → Bool
  | [], b => b.all (!·)
  | a, [] => a.all (!·)
  | x :: a, y :: b => (x == y) && same0 a b

theorem app_zeros : ∀ a : List Bool, a.all (!·) = true → app a blank = blank := by
  intro a
  induction a with
  | nil => intro _; rfl
  | cons x a ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app, ih h.2, h.1]
    funext n; cases n <;> rfl

theorem same0_ok : ∀ a b : List Bool, same0 a b = true → app a blank = app b blank := by
  intro a
  induction a with
  | nil => intro b h; exact (app_zeros b (by simpa [same0] using h)).symm
  | cons x a ih =>
    intro b h
    cases b with
    | nil => exact app_zeros _ (by simpa [same0] using h)
    | cons y b =>
      simp only [same0, Bool.and_eq_true, beq_iff_eq] at h
      rw [app, app, h.1, ih b h.2]

theorem app_append (a b : List Bool) (L : Tape) : app (a ++ b) L = app a (app b L) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, app, ih]

/-- The slots as cells. -/
def cells (d : Dat Q) (p : List Bool) : List Bool := p.flatMap d.blk

omit [DecidableEq Q] in
theorem blks_cells (p : List Bool) (L : Tape) : blks d p L = app (cells d p) L := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [blks, ih, cells, List.flatMap_cons, app_append]

/-- One move of the zone, checked. -/
def moveOk (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (f : Nat) (m : Bool) (z p z' : List Bool) : Bool :=
  match prun δ f z (d.pre m) (d.mst m) with
  | some (l, q) => decide (q = d.R) && same0 l (d.car m ++ (cells d p ++ z'))
  | none => false

theorem moveOk_ok {f : Nat} {m : Bool} {z p z' : List Bool} (h : moveOk δ d f m z p z' = true) : Move δ d m z p z' := by
  intro Y
  unfold moveOk at h
  cases hp : prun δ f z (d.pre m) (d.mst m) with
  | none => rw [hp] at h; simp at h
  | some x =>
    obtain ⟨l, q⟩ := x
    rw [hp] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := prun_ok f _ _ _ _ _ hp Y
    rw [same0_ok _ _ h.2, h.1] at this
    rw [blks_cells, ← app_append (cells d p), ← app_append (d.car m)]
    exact this

/-- The table: the zones, and for zone `i` and mode `m` at place `2 i + m` the next zone and the appended slots. -/
structure Tab where
  zs : Array (List Bool)
  nx : Array (Option (Nat × Nat × Nat))
deriving Inhabited

def Tab.z (t : Tab) (i : Nat) : List Bool := t.zs.getD i []
def Tab.get (t : Tab) (i : Nat) (m : Bool) : Option (Nat × Nat × Nat) := t.nx.getD (2 * i + m.toNat) none

def Tab.ok (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (f : Nat) (t : Tab) : Bool :=
  Nat.beq t.nx.size (2 * t.zs.size) && (List.range t.nx.size).all fun k =>
    match t.nx.getD k none with
    | none => true
    | some (j, T, e) => moveOk δ d f (Nat.beq (k % 2) 1) (t.z (k / 2)) (up T e) (t.z j)

theorem Tab.move {f : Nat} {t : Tab} (h : t.ok δ d f = true) {i j T e : Nat} {m : Bool} (hg : t.get i m = some (j, T, e)) :
    Move δ d m (t.z i) (up T e) (t.z j) := by
  simp only [Tab.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hk : 2 * i + m.toNat < t.nx.size := by
    apply Classical.byContradiction
    intro hc
    unfold Tab.get at hg
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hg
    simp at hg
  have := h.2 _ hk
  unfold Tab.get at hg
  rw [hg] at this
  have h2 := moveOk_ok this
  rw [show (2 * i + m.toNat) / 2 = i by cases m <;> simp <;> omega] at h2
  rw [show Nat.beq ((2 * i + m.toNat) % 2) 1 = m by
    cases m
    · rw [show (2 * i + false.toNat) % 2 = 0 by simp]; rfl
    · rw [show (2 * i + true.toNat) % 2 = 1 by show (2 * i + 1) % 2 = 1; omega]; rfl] at h2
  exact h2

/-! ## The jump -/

def low (n x : Nat) : Nat := x &&& ((1 <<< n) - 1)

theorem low_bit (n x i : Nat) : (low n x).testBit i = (decide (i < n) && x.testBit i) := by
  unfold low
  rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, Bool.and_comm]

/-- `x / (1 + z^t)` below `z^L`, by doubling. -/
def ul : Nat → Nat → Nat → Nat → Nat
  | 0, _, L, x => low L x
  | f + 1, t, L, x => bif Nat.ble L t then low L x else ul f (t + t) L (low L (x ^^^ (x <<< t)))

theorem D_sq {J : Nat} (hJ : 0 < J) (u : Nat → Bool) (i : Nat) :
    D J u i = D (2 * J) (fun i => bne (u i) (decide (J ≤ i) && u (i - J))) i := by
  apply D_uniq (n := i + 1) _ i (by omega)
  intro i _
  by_cases h1 : J ≤ i
  · rw [D_ge hJ h1]
    by_cases h2 : J ≤ i - J
    · rw [D_ge hJ h2]
      simp only [h1, decide_true, Bool.true_and, show 0 < 2 * J ∧ 2 * J ≤ i by omega, and_self, show i - 2 * J = i - J - J by omega]
      cases u i <;> cases u (i - J) <;> cases D J u (i - J - J) <;> rfl
    · rw [D_lt (show i - J < J by omega)]
      simp only [h1, decide_true, Bool.true_and, show ¬ (0 < 2 * J ∧ 2 * J ≤ i) by omega, decide_false, Bool.false_and]
      simp
  · rw [D_lt (by omega)]
    simp only [h1, decide_false, Bool.false_and, show ¬ (0 < 2 * J ∧ 2 * J ≤ i) by omega]
    simp

theorem ul_ok : ∀ (f t L x : Nat), 0 < t → L ≤ t * 2 ^ f →
    ∀ i, (ul f t L x).testBit i = (decide (i < L) && D t x.testBit i) := by
  intro f
  induction f with
  | zero =>
    intro t L x _ hL i
    unfold ul
    rw [low_bit]
    by_cases hi : i < L
    · rw [D_lt (by simpa using Nat.lt_of_lt_of_le hi hL)]
    · simp [hi]
  | succ f ih =>
    intro t L x ht hL i
    unfold ul
    cases h : Nat.ble L t with
    | true =>
      rw [Bool.cond_true, low_bit]
      by_cases hi : i < L
      · rw [D_lt (Nat.lt_of_lt_of_le hi (Nat.le_of_ble_eq_true h))]
      · simp [hi]
    | false =>
      rw [Bool.cond_false, ih (t + t) L _ (by omega) (by rw [Nat.pow_succ, ← Nat.mul_assoc] at hL; rw [Nat.add_mul]; omega) i]
      by_cases hi : i < L
      · congr 1
        rw [D_sq ht, show t + t = 2 * t by omega]
        apply D_congr
        intro k hk
        rw [low_bit, Nat.testBit_xor, Nat.testBit_shiftLeft]
        simp [show k < L by omega]
      · simp [hi]

/-- With as much fuel as bits it always gets there. -/
theorem ul_ok' {t : Nat} (ht : 0 < t) (L x i : Nat) : (ul L t L x).testBit i = (decide (i < L) && D t x.testBit i) :=
  ul_ok L t L x ht (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_left _ ht)) i

/-- `2^k` round trips for a zone, given the highest `2^k` bits `F` of the quotient: the zone after them, the appended slots. -/
def rec' (t : Tab) : Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, F, i => t.get i (F.testBit 0)
  | k + 1, F, i =>
    let J := 2 ^ k
    let hi := F >>> J
    match rec' t k (low J (F ^^^ hi)) i with
    | none => none
    | some (i1, T1, e1) =>
      let G := ul (J + e1) J (J + e1) (hi ^^^ (T1 <<< J))
      match rec' t k (G >>> e1) i1 with
      | none => none
      | some (i2, T2, e2) => some (i2, (G >>> J) ^^^ (T2 <<< e1), e1 + e2)

theorem ex_bits (f : Nat → Bool) : ∀ n, ∃ x : Nat, ∀ i, i < n → x.testBit i = f i := by
  intro n
  induction n with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨low n x ^^^ ((f n).toNat <<< n), fun i hi => ?_⟩
    rw [Nat.testBit_xor, low_bit, Nat.testBit_shiftLeft]
    by_cases h : i < n
    · rw [hx i h]; simp [h, show ¬ n ≤ i by omega]
    · have : i = n := by omega
      subst this
      cases f i <;> simp

theorem rec_ok (h : Rule δ d) {fu : Nat} {t : Tab} (ht : t.ok δ d fu = true) : ∀ (k F i j T e : Nat), rec' t k F i = some (j, T, e) →
    F < 2 ^ 2 ^ k → ∀ (u n v : Nat), 1 ≤ n → u.testBit 0 = true →
    (∀ r, r < 2 ^ k → F.testBit r = (decide (2 ^ k ≤ n + r) && D (2 ^ k) u.testBit (n + r - 2 ^ k))) →
    (∀ i, i < n → v.testBit i = D (2 ^ k) u.testBit i) → (∀ i, i < e → v.testBit (n + i) = T.testBit i) →
    Rc δ (2 ^ k * cost d n) (cf d u n (t.z i)) (cf d v (n + e) (t.z j)) := by
  intro k
  induction k with
  | zero =>
    intro F i j T e hr hF u n v hn h0 hf hv hT
    have h1 := hf 0 (by simp)
    simp only [Nat.pow_zero, Nat.add_zero, show 1 ≤ n by omega, decide_true, Bool.true_and] at h1
    unfold rec' at hr
    rw [h1] at hr
    have := trip h hn h0 hv hT (Tab.move ht hr)
    simpa using this
  | succ k ih =>
    intro F i j T e hr hF u n v hn h0 hf hv hT
    simp only [rec'] at hr
    have hJ : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2J : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2J] at hF hf hv ⊢
    generalize 2 ^ k = J at *
    have hiB : ∀ r, (F >>> J).testBit r = (decide (r < J) && D (2 * J) u.testBit (n + r - J) && decide (J ≤ n + r)) := by
      intro r
      rw [Nat.testBit_shiftRight]
      by_cases hr' : r < J
      · rw [hf (J + r) (by omega), show n + (J + r) - 2 * J = n + r - J by omega]
        by_cases hc : J ≤ n + r
        · simp [hr', hc, show 2 * J ≤ n + (J + r) by omega]
        · simp [hc, show ¬ 2 * J ≤ n + (J + r) by omega]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hF (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp [hr']
    cases hr1 : rec' t k (low J (F ^^^ (F >>> J))) i with
    | none => rw [hr1] at hr; simp at hr
    | some x =>
    obtain ⟨i1, T1, e1⟩ := x
    rw [hr1] at hr
    simp only at hr
    have hG := ul_ok' hJ (J + e1) (F >>> J ^^^ (T1 <<< J))
    revert hr hG
    generalize ul (J + e1) J (J + e1) (F >>> J ^^^ (T1 <<< J)) = G
    intro hr hG
    cases hr2 : rec' t k (G >>> e1) i1 with
    | none => rw [hr2] at hr; simp at hr
    | some x =>
    obtain ⟨i2, T2, e2⟩ := x
    rw [hr2] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨g1, g2, g3⟩ := hr
    subst g1; subst g2; subst g3
    -- the state after the first half
    obtain ⟨u1, hu1⟩ := ex_bits (fun i => if i < n then D J u.testBit i else T1.testBit (i - n)) (n + e1)
    have hu1a : ∀ i, i < n → u1.testBit i = D J u.testBit i := fun i hi => by rw [hu1 i (by omega)]; simp [hi]
    have hu1b : ∀ i, i < e1 → u1.testBit (n + i) = T1.testBit i := fun i hi => by
      rw [hu1 (n + i) (by omega)]; simp [show ¬ n + i < n by omega]
    have s1 := ih _ _ _ _ _ hr1 (by
        apply Nat.lt_pow_two_of_testBit
        intro i hi; rw [low_bit]; simp [show ¬ i < J by omega]) u n u1 hn h0 (by
      intro r hr'
      rw [low_bit, Nat.testBit_xor, hiB, hf r (by omega)]
      simp only [hr', decide_true, Bool.true_and]
      by_cases hc : J ≤ n + r
      · rw [D_half hJ u.testBit (n + r - J)]
        by_cases hc2 : 2 * J ≤ n + r
        · simp only [hc, hc2, show J ≤ n + r - J by omega, decide_true, Bool.true_and, Bool.and_true,
            show n + r - J - J = n + r - 2 * J by omega]
          cases D (2 * J) u.testBit (n + r - 2 * J) <;> cases D (2 * J) u.testBit (n + r - J) <;> rfl
        · simp [hc, hc2, show ¬ J ≤ n + r - J by omega]
      · simp [hc, show ¬ 2 * J ≤ n + r by omega]) hu1a hu1b
    -- the second half sees the quotient `G`
    have key : ∀ i, i < J + e1 → G.testBit i = (decide (J ≤ n + i) && D J u1.testBit (n + i - J)) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ihi =>
        intro hi
        rw [hG]
        simp only [hi, decide_true, Bool.true_and]
        by_cases hc : i < J
        · rw [D_lt hc, Nat.testBit_xor, hiB, Nat.testBit_shiftLeft]
          simp only [hc, decide_true, Bool.true_and, show ¬ i ≥ J by omega, decide_false, Bool.false_and, Bool.xor_false]
          by_cases hc2 : J ≤ n + i
          · rw [← D_twice hJ, D_congr (u := u1.testBit) (v := D J u.testBit) (n + i - J) (fun k hk => hu1a k (by omega))]
            simp [hc2]
          · simp [hc2]
        · have := ihi (i - J) (by omega) (by omega)
          rw [hG] at this
          simp only [show i - J < J + e1 by omega, decide_true, Bool.true_and] at this
          rw [D_ge hJ (by omega), this, Nat.testBit_xor, hiB, Nat.testBit_shiftLeft]
          simp only [hc, decide_false, Bool.false_and, show i ≥ J by omega, decide_true, Bool.true_and, Bool.false_xor,
            show J ≤ n + i by omega]
          have e : u1.testBit (n + i - J) = T1.testBit (i - J) := by
            rw [← hu1b (i - J) (by omega)]; congr 1; omega
          by_cases hc2 : J ≤ n + (i - J)
          · rw [D_ge hJ (show J ≤ n + i - J by omega), e, show n + (i - J) - J = n + i - J - J by omega]
            simp [hc2]
          · rw [D_lt (show n + i - J < J by omega), e]
            simp [hc2]
    have s2 := ih _ _ _ _ _ hr2 (by
        apply Nat.lt_pow_two_of_testBit
        intro i hi; rw [Nat.testBit_shiftRight, hG]; simp [show ¬ e1 + i < J + e1 by omega]) u1 (n + e1) v (by omega)
      (by rw [hu1a 0 (by omega), D_lt hJ, h0]) (by
      intro r hr'
      rw [Nat.testBit_shiftRight, key (e1 + r) (by omega), show n + (e1 + r) = n + e1 + r by omega]) (by
      intro i hi
      by_cases hc : i < n
      · rw [hv i hc, ← D_twice hJ]
        exact (D_congr i (fun k hk => hu1a k (by omega))).symm
      · have h1 := hT (i - n) (by omega)
        rw [show n + (i - n) = i by omega] at h1
        rw [h1, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, key (J + (i - n)) (by omega),
          show n + (J + (i - n)) - J = i by omega]
        simp [show J ≤ n + (J + (i - n)) by omega, show ¬ i - n ≥ e1 by omega]) (by
      intro i hi
      have h1 := hT (e1 + i) (by omega)
      rw [show n + e1 + i = n + (e1 + i) by omega, h1, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, hG]
      simp [show ¬ J + (e1 + i) < J + e1 by omega])
    have := s1.seq s2
    rw [show n + (e1 + e2) = n + e1 + e2 by omega]
    refine this.mono ?_
    have h3 : J * cost d n ≤ J * cost d (n + e1) := Nat.mul_le_mul_left _ (cost_mono d (by omega))
    rw [Nat.mul_assoc]; omega

/-- Eight round trips at once, for the first 500 zones and every 8 bits. -/
def base (t : Tab) : Array (Option (Nat × Nat × Nat)) :=
  Array.ofFn (n := 256 * 500) fun x => rec' t 3 (x.val % 256) (x.val / 256)

/-- `rec'` from level 3 on, with the lowest three levels looked up. -/
def recB (t : Tab) (b : Array (Option (Nat × Nat × Nat))) : Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, F, i => bif Nat.blt F 256 && Nat.blt i 500 then b.getD (256 * i + F) none else rec' t 3 F i
  | k + 1, F, i =>
    let J := 2 ^ (k + 3)
    let hi := F >>> J
    match recB t b k (low J (F ^^^ hi)) i with
    | none => none
    | some (i1, T1, e1) =>
      let G := ul (J + e1) J (J + e1) (hi ^^^ (T1 <<< J))
      match recB t b k (G >>> e1) i1 with
      | none => none
      | some (i2, T2, e2) => some (i2, (G >>> J) ^^^ (T2 <<< e1), e1 + e2)

theorem recB_eq (t : Tab) : ∀ k F i, recB t (base t) k F i = rec' t (k + 3) F i := by
  intro k
  induction k with
  | zero =>
    intro F i
    unfold recB
    cases h : (Nat.blt F 256 && Nat.blt i 500) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      have hx : 256 * i + F < 256 * 500 := by omega
      rw [Bool.cond_true, base, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      simp only [hx, ↓reduceDIte, Option.getD_some, Nat.zero_add]
      rw [show (256 * i + F) % 256 = F by omega, show (256 * i + F) / 256 = i by omega]
  | succ k ih =>
    intro F i
    rw [show k + 1 + 3 = (k + 3) + 1 by omega]
    simp only [recB, rec', ih]

/-- `rec'` by the faster way. -/
def recF (t : Tab) (b : Array (Option (Nat × Nat × Nat))) : Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | k + 3, F, i => recB t b k F i
  | k, F, i => rec' t k F i

theorem recF_eq (t : Tab) (k F i : Nat) : recF t (base t) k F i = rec' t k F i := by
  match k with
  | 0 | 1 | 2 => rfl
  | k + 3 => exact recB_eq t k F i

/-- `2^k` round trips of the whole tape. -/
def big (t : Tab) (b : Array (Option (Nat × Nat × Nat))) (k u n i : Nat) : Option (Nat × Nat × Nat) :=
  let J := 2 ^ k
  bif Nat.ble J n then
    let v := ul n J n u
    match recF t b k (v >>> (n - J)) i with
    | none => none
    | some (j, T, e) => some (v ^^^ (T <<< n), n + e, j)
  else none

theorem big_ok (h : Rule δ d) {fu : Nat} {t : Tab} (ht : t.ok δ d fu = true) {k u n i u' n' j : Nat} (hn : 1 ≤ n) (h0 : u.testBit 0 = true)
    (hb : big t (base t) k u n i = some (u', n', j)) :
    1 ≤ n' ∧ u'.testBit 0 = true ∧ Rc δ (2 ^ k * cost d n) (cf d u n (t.z i)) (cf d u' n' (t.z j)) := by
  unfold big at hb
  dsimp only at hb
  rw [recF_eq] at hb
  have hJ : 0 < 2 ^ k := Nat.two_pow_pos k
  cases hl : Nat.ble (2 ^ k) n with
  | false => rw [hl] at hb; simp at hb
  | true =>
  have hl' := Nat.le_of_ble_eq_true hl
  rw [hl, Bool.cond_true] at hb
  have hv := ul_ok' hJ n u
  revert hv hb
  generalize ul n (2 ^ k) n u = v
  intro hb hv
  cases hr : rec' t k (v >>> (n - 2 ^ k)) i with
  | none => rw [hr] at hb; simp at hb
  | some x =>
  obtain ⟨j', T, e⟩ := x
  rw [hr] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨g1, g2, g3⟩ := hb
  subst g1; subst g2; subst g3
  have b1 : ∀ i, i < n → (v ^^^ (T <<< n)).testBit i = D (2 ^ k) u.testBit i := by
    intro i hi
    rw [Nat.testBit_xor, hv, Nat.testBit_shiftLeft]; simp [hi, show ¬ i ≥ n by omega]
  refine ⟨by omega, by rw [b1 0 (by omega), D_lt hJ, h0], ?_⟩
  apply rec_ok h ht _ _ _ _ _ _ hr _ u n _ hn h0 _ b1
  · intro i hi
    rw [Nat.testBit_xor, hv, Nat.testBit_shiftLeft, show n + i - n = i by omega]
    simp [show ¬ n + i < n by omega]
  · apply Nat.lt_pow_two_of_testBit
    intro i hi; rw [Nat.testBit_shiftRight, hv]; simp [show ¬ n - 2 ^ k + i < n by omega]
  · intro r hr'
    rw [Nat.testBit_shiftRight, hv, show n - 2 ^ k + r = n + r - 2 ^ k by omega]
    simp [show n + r - 2 ^ k < n by omega, show 2 ^ k ≤ n + r by omega]

/-- Round trips until `N` steps are certain.  The number at once is about a tenth of the number of slots. -/
def run (d : Dat Q) (t : Tab) (b : Array (Option (Nat × Nat × Nat))) (N : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | f + 1, u, n, i, acc =>
    bif Nat.ble N acc then true
    else
      let k := n.log2 - 3
      match big t b k u n i with
      | none => false
      | some (u', n', j) => run d t b N f u' n' j (acc + 2 ^ k * cost d n)

theorem run_ok (h : Rule δ d) {fu : Nat} {t : Tab} (ht : t.ok δ d fu = true) (N : Nat) : ∀ (f u n i acc : Nat), 1 ≤ n → u.testBit 0 = true →
    run d t (base t) N f u n i acc = true → ∃ b k, N ≤ acc + k ∧ Rc δ k (cf d u n (t.z i)) b := by
  intro f
  induction f with
  | zero => intro u n i acc _ _ h; simp [run] at h
  | succ f ih =>
    intro u n i acc hn h0 hr
    unfold run at hr
    cases h1 : Nat.ble N acc with
    | true => exact ⟨_, 0, Nat.le_of_ble_eq_true h1, 0, Nat.le_refl 0, rfl⟩
    | false =>
      rw [h1, Bool.cond_false] at hr
      simp only at hr
      cases hb : big t (base t) (n.log2 - 3) u n i with
      | none => rw [hb] at hr; simp at hr
      | some x =>
        obtain ⟨u', n', j⟩ := x
        rw [hb] at hr
        obtain ⟨a1, a2, a3⟩ := big_ok h ht hn h0 hb
        obtain ⟨b, k, h3, h4⟩ := ih _ _ _ _ a1 a2 hr
        exact ⟨b, _, by omega, a3.seq h4⟩

/-- All at once: the table is right, and the run reaches `N` steps. -/
def go (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (fu : Nat) (t : Tab) (N f u n i : Nat) (z : List Bool) : Bool :=
  t.ok δ d fu && (decide (t.z i = z) && (Nat.ble 1 n && (u.testBit 0 && run d t (base t) N f u n i 0)))

theorem go_ok (h : Rule δ d) {fu N f u n i : Nat} {t : Tab} {z : List Bool} (hg : go δ d fu t N f u n i z = true) :
    ∃ c, steps δ N (cf d u n z) = some c := by
  simp only [go, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  obtain ⟨b, k, a1, k', a2, a3⟩ := run_ok h h1 N f u n i 0 (Nat.le_of_ble_eq_true h3) h4 h5
  rw [← h2]
  rw [show k' = N + (k' - N) by omega] at a3
  exact steps_le δ a3

/-! ## A table read in a mirror -/

def mtab (δ : Q → Bool → Option (Bool × Dir × Q)) (q : Q) (b : Bool) : Option (Bool × Dir × Q) :=
  (δ q b).map fun t => (t.1, t.2.1.flip, t.2.2)

/-- A run of the mirrored table from blank tape is a run of the table. -/
theorem runs_of_mirror (δ : Q → Bool → Option (Bool × Dir × Q)) {N : Nat} {q : Q} {c : Cfg Q}
    (h : steps (mtab δ) N (blankCfg q) = some c) : ∃ c, steps δ N (blankCfg q) = some c := by
  have key : ∀ (n : Nat) (c : Cfg Q), steps (mtab δ) n (mirrorCfg id c) = (steps δ n c).map (mirrorCfg id) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      rw [steps, steps, step_mirrorCfg δ (mtab δ) id (fun _ _ => rfl) c]
      cases step δ c with
      | none => rfl
      | some c' => exact ih c'
  have h3 := key N (blankCfg q)
  rw [mirrorCfg_blank, id, h] at h3
  cases h4 : steps δ N (blankCfg q) with
  | none => rw [h4] at h3; simp at h3
  | some c => exact ⟨c, rfl⟩

/-! ## The start -/

/-- After `s` steps from blank tape the machine is at the start of a sweep to the left, with the number `u` of `n` bits and zone `z`. -/
def startOk (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (q : Q) (s u n : Nat) (z : List Bool) : Bool :=
  match fsteps δ s (FCfg.blank q) with
  | some c => decide (c.st = d.mst true) && (same0 c.l (cells d (up (u >>> 1) (n - 1)) ++ z) && same0 c.r (d.pre true ++ d.X))
  | none => false

theorem start_ok {q : Q} {s u n : Nat} {z : List Bool} (h : startOk δ d q s u n z = true) :
    steps δ s (blankCfg q) = some (cf d u n z) := by
  unfold startOk at h
  cases hf : fsteps δ s (FCfg.blank q) with
  | none => rw [hf] at h; simp at h
  | some c =>
    rw [hf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [blank_reaches _ hf]
    unfold cf cfg0
    rw [blks_cells, ← app_append, ← app_append, ← same0_ok _ _ h2, ← same0_ok _ _ h3, ← h1]
    rfl

/-- **The statement to use**: the start and the run are two evaluations, and then `N` steps from blank tape make no halt. -/
theorem no_halt (h : Rule δ d) {fu N f u n i s : Nat} {t : Tab} {q : Q} {z : List Bool} (h1 : startOk δ d q s u n z = true)
    (h2 : go δ d fu t N f u n i z = true) : ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := go_ok h h2
  have h3 := steps_seq δ (start_ok h1) hc
  rw [Nat.add_comm] at h3
  exact steps_le δ h3

/-! ## Building the table (a search; nothing about it needs proof) -/

/-- Take whole slots off the front of a word of cells. -/
partial def unslot (d : Dat Q) (l : List Bool) (p : List Bool) : List Bool × List Bool :=
  if l.take (d.blk false).length == d.blk false then unslot d (l.drop (d.blk false).length) (false :: p)
  else if l.take (d.blk true).length == d.blk true then unslot d (l.drop (d.blk true).length) (true :: p)
  else (p.reverse, l)

def trim (l : List Bool) : List Bool := (l.reverse.dropWhile (!·)).reverse

def toNat (p : List Bool) : Nat := p.foldr (fun b x => 2 * x + b.toNat) 0

/-- One move by simulation. -/
def tryMove (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (f : Nat) (m : Bool) (z : List Bool) : Option (List Bool × List Bool) :=
  match prun δ f z (d.pre m) (d.mst m) with
  | none => none
  | some (l, _) =>
    let (p, z') := unslot d (trim (l.drop (d.car m).length)) []
    some (z', p)

/-- A table under construction, with the place of every zone. -/
structure Grow where
  zs : Array (List Bool)
  nx : Array (Option (Nat × Nat × Nat))
  ix : Std.HashMap (List Bool) Nat
deriving Inhabited

/-- Fill in the moves that are missing within `R` round trips of zone `i`, whatever bits they get. -/
def extend (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (f R i : Nat) (g : Grow) : Grow := Id.run do
  let mut zs := g.zs
  let mut nx := g.nx
  let mut ix := g.ix
  let mut todo := #[(i, R)]
  let mut k := 0
  while k < todo.size do
    let (i, r) := todo.getD k (0, 0)
    k := k + 1
    for m in [false, true] do
      if (nx.getD (2 * i + m.toNat) none).isNone then
        if let some (z', p) := tryMove δ d f m (zs.getD i []) then
          let mut j := zs.size
          match ix.get? z' with
          | some j' => j := j'
          | none =>
            zs := zs.push z'
            nx := (nx.push none).push none
            ix := ix.insert z' j
            if r > 1 then todo := todo.push (j, r - 1)
          nx := nx.set! (2 * i + m.toNat) (some (j, toNat p, p.length))
  return ⟨zs, nx, ix⟩

/-- `recF` on a table that grows where a move is missing (then all moves within 12 round trips are added). -/
def recU (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (f : Nat) (b : Array (Option (Nat × Nat × Nat))) :
    Nat → Nat → Nat → StateM Grow (Nat × Nat × Nat)
  | 0, F, i => do
    let x := 2 * i + (F.testBit 0).toNat
    match (← get).nx.getD x none with
    | some r => return r
    | none =>
      modify (extend δ d f 12 i)
      return ((← get).nx.getD x none).getD (0, 0, 0)
  | k + 1, F, i => do
    if k == 2 && i < 500 then
      if let some r := b.getD (256 * i + F) none then return r
    let J := 2 ^ k
    let hi := F >>> J
    let (i1, T1, e1) ← recU δ d f b k (low J (F ^^^ hi)) i
    let G := ul (J + e1) J (J + e1) (hi ^^^ (T1 <<< J))
    let (i2, T2, e2) ← recU δ d f b k (G >>> e1) i1
    return (i2, (G >>> J) ^^^ (T2 <<< e1), e1 + e2)

/-- The run itself, to twice the length, to find the zones it needs; to begin with, all within `R` round trips of `z0`. -/
def build (δ : Q → Bool → Option (Bool × Dir × Q)) (d : Dat Q) (f R : Nat) (z0 : List Bool) (N u0 n0 : Nat) : Tab := Id.run do
  let mut g := extend δ d f R 0 ⟨#[z0], #[none, none], (∅ : Std.HashMap (List Bool) Nat).insert z0 0⟩
  let b := base ⟨g.zs, g.nx⟩
  let mut u := u0
  let mut n := n0
  let mut i := 0
  let mut acc := 0
  while acc < 2 * N do
    let J := 2 ^ (n.log2 - 3)
    let v := ul n J n u
    let ((j, T, e), g') := (recU δ d f b (n.log2 - 3) (v >>> (n - J)) i).run g
    g := g'
    acc := acc + J * cost d n
    u := v ^^^ (T <<< n)
    n := n + e
    i := j
  return ⟨g.zs, g.nx⟩

end TM.Parity
