import End
import Shift

/-!
# Right turns with step counts, on numbers

`up x n` is the word of the lowest `n` bits of `x`, lowest first.  This file gives the sweeps of `End.lean` as equations
between numbers, and counts the machine's steps from below: two for every letter that is read.
-/

namespace H75625

open TM Shift

/-- The lowest `n` bits of `x`, lowest first. -/
def up (x : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => x.testBit 0 :: up (x >>> 1) n

/-- The same, highest first. -/
def dn (x : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => x.testBit n :: dn x n

theorem tb1 (x k : Nat) : (x >>> 1).testBit k = x.testBit (k + 1) := by
  rw [Nat.testBit_shiftRight, Nat.add_comm]

theorem up_length (n : Nat) : ∀ x, (up x n).length = n := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp [up, ih]

theorem up_congr (n : Nat) : ∀ x y, (∀ k, k < n → x.testBit k = y.testBit k) → up x n = up y n := by
  induction n with
  | zero => intro x y _; rfl
  | succ n ih =>
    intro x y h
    simp only [up]
    rw [h 0 (by omega), ih (x >>> 1) (y >>> 1) (fun k hk => by rw [tb1, tb1]; exact h _ (by omega))]

theorem up_snoc (n : Nat) : ∀ x, up x (n + 1) = up x n ++ [x.testBit n] := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [show up x (n + 1 + 1) = x.testBit 0 :: up (x >>> 1) (n + 1) from rfl, ih, tb1]
    rfl

theorem dn_eq (x n : Nat) : (up x n).reverse = dn x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [up_snoc, List.reverse_append, ih]; rfl

theorem up_add (a : Nat) : ∀ x b, up x (a + b) = up x a ++ up (x >>> a) b := by
  induction a with
  | zero => intro x b; simp [up]
  | succ a ih =>
    intro x b
    rw [Nat.succ_add]
    simp only [up, ih, List.cons_append]
    rw [← Nat.shiftRight_add, Nat.add_comm 1 a]

theorem dn_front (n : Nat) : ∀ x, dn x (n + 1) = dn (x >>> 1) n ++ [x.testBit 0] := by
  intro x; rw [← dn_eq, ← dn_eq]; simp [up]

/-- The word of a sum of shifted numbers. -/
theorem up_glue (F c g n : Nat) (hg : g < 2 ^ c) : up ((F <<< c) ^^^ g) (c + n) = up g c ++ up F n := by
  rw [up_add]
  congr 1
  · apply up_congr; intro k hk
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    simp [show ¬ k ≥ c by omega]
  · congr 1
    rw [shr_xor, shl_shr]
    have : g >>> c = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hg
    rw [this, Nat.xor_zero]

/-! ## The left sweep: `A` with `A + zA = w + 1 + a zⁿ` -/

theorem sx_up (n : Nat) : ∀ (w A : Nat) (q : Bool), (∀ k, k < n → A.testBit k = bne (if k = 0 then q else A.testBit (k - 1)) (w.testBit k)) →
    sx q (up w n) = up A n ∧ par q (up w n) = (if n = 0 then q else A.testBit (n - 1)) := by
  induction n with
  | zero => intro w A q _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro w A q h
    have h0 : A.testBit 0 = bne q (w.testBit 0) := by have := h 0 (by omega); simpa using this
    have := ih (w >>> 1) (A >>> 1) (bne q (w.testBit 0)) (by
      intro k hk
      rw [tb1, tb1, tb1, h (k + 1) (by omega)]
      by_cases hk0 : k = 0
      · subst hk0; simp [h0]
      · simp [hk0, show k - 1 + 1 = k by omega])
    simp only [up, sx, par, this.1, this.2]
    refine ⟨by rw [h0], ?_⟩
    by_cases hn : n = 0
    · subst hn; simp [h0]
    · rw [ite_eq_right hn, ite_eq_right (by omega), tb1, show n - 1 + 1 = n + 1 - 1 by omega]

/-! ## The right sweep: `F` with `F + F/z = A` -/

theorem F_bits {A F : Nat} (h : F ^^^ (F >>> 1) = A) (k : Nat) : A.testBit k = bne (F.testBit (k + 1)) (F.testBit k) := by
  rw [← h, Nat.testBit_xor, tb1]; cases F.testBit k <;> cases F.testBit (k + 1) <;> rfl

/-- The sweep over the zone that stops at letter `i`. -/
theorem rswL_stop (A F i : Nat) (hF : ∀ k, A.testBit k = bne (F.testBit (k + 1)) (F.testBit k))
    (h0 : F.testBit i = true) (h1 : F.testBit (i + 1) = true) (t : List Bool) : ∀ (d : Nat) (W : List Bool),
    (∀ k, i < k → k < i + 1 + d → (F.testBit (k + 1) && F.testBit k) = false) →
    rswL (F.testBit (i + 1 + d)) W (dn A (i + 1 + d) ++ t) = (up (F >>> (i + 1)) d ++ W, true, some (dn A i ++ t)) := by
  intro d
  induction d with
  | zero =>
    intro W _
    have hx : A.testBit i = false := by rw [hF, h0, h1]; rfl
    simp [dn, rswL, up, h1, hx]
  | succ d ih =>
    intro W h
    have hk := h (i + 1 + d) (by omega) (by omega)
    have hx := hF (i + 1 + d)
    rw [show i + 1 + (d + 1) = i + 1 + d + 1 by omega]
    simp only [dn, List.cons_append, rswL]
    have e1 : (F.testBit (i + 1 + d + 1) && !A.testBit (i + 1 + d)) = false := by
      rw [hx]; revert hk; cases F.testBit (i + 1 + d + 1) <;> cases F.testBit (i + 1 + d) <;> simp
    have e2 : bne (F.testBit (i + 1 + d + 1)) (A.testBit (i + 1 + d)) = F.testBit (i + 1 + d) := by
      rw [hx]; cases F.testBit (i + 1 + d + 1) <;> cases F.testBit (i + 1 + d) <;> rfl
    simp only [e1, Bool.false_eq_true, ↓reduceIte, e2]
    rw [ih _ (fun k h2 h3 => h k h2 (by omega)), up_snoc, Nat.testBit_shiftRight]
    simp

/-- The sweep over a zone in which it does not stop. -/
theorem rswL_pass (A F : Nat) (hF : ∀ k, A.testBit k = bne (F.testBit (k + 1)) (F.testBit k)) (t : List Bool) :
    ∀ (d : Nat) (W : List Bool), (∀ k, k < d → (F.testBit (k + 1) && F.testBit k) = false) →
    rswL (F.testBit d) W (dn A d ++ t) = rswL (F.testBit 0) (up F d ++ W) t := by
  intro d
  induction d with
  | zero => intro W _; rfl
  | succ d ih =>
    intro W h
    have hk := h d (by omega)
    have hx := hF d
    simp only [dn, List.cons_append, rswL]
    have e1 : (F.testBit (d + 1) && !A.testBit d) = false := by
      rw [hx]; revert hk; cases F.testBit (d + 1) <;> cases F.testBit d <;> simp
    have e2 : bne (F.testBit (d + 1)) (A.testBit d) = F.testBit d := by
      rw [hx]; cases F.testBit (d + 1) <;> cases F.testBit d <;> rfl
    simp only [e1, Bool.false_eq_true, ↓reduceIte, e2]
    rw [ih _ (fun k h2 => h k (by omega)), up_snoc]
    simp

/-! ## The right sweep over the frozen word, letter by letter -/

/-- What `go` found: `c` letters written (`g`, newest lowest), state `e`, the rest `t` of the word and its length, `none` if the
word ran out. -/
structure Go where
  c : Nat
  g : Nat
  e : Bool
  t : Nat
  m : Option Nat

def go : Nat → Bool → Nat → Nat → Nat → Go
  | 0, e, g, c, t => ⟨c, g, e, t, none⟩
  | m + 1, e, g, c, t =>
    bif e && !(t.testBit 0) then ⟨c, g, e, t >>> 1, some m⟩
    else go m (bne e (t.testBit 0)) (2 * g + (bne e (t.testBit 0)).toNat) (c + 1) (t >>> 1)

theorem up_two (g c : Nat) (b : Bool) : up (2 * g + b.toNat) (c + 1) = b :: up g c := by
  simp only [up]
  congr 1
  · cases b <;> simp [Nat.testBit_zero, Nat.add_mod]
  · congr 1
    rw [Nat.shiftRight_eq_div_pow]; cases b <;> simp <;> omega

theorem go_ok : ∀ (m : Nat) (e : Bool) (g c t : Nat) (W ext : List Bool), g < 2 ^ c →
    (go m e g c t).g < 2 ^ (go m e g c t).c ∧ c ≤ (go m e g c t).c ∧
    match (go m e g c t).m with
    | none => rswL e (up g c ++ W) (up t m ++ ext) = rswL (go m e g c t).e (up (go m e g c t).g (go m e g c t).c ++ W) ext
    | some m' => rswL e (up g c ++ W) (up t m ++ ext) = (up (go m e g c t).g (go m e g c t).c ++ W, true, some (up (go m e g c t).t m' ++ ext)) := by
  intro m
  induction m with
  | zero => intro e g c t W ext hg; exact ⟨hg, Nat.le_refl _, rfl⟩
  | succ m ih =>
    intro e g c t W ext hg
    simp only [go, up, List.cons_append, rswL]
    cases h : (e && !(t.testBit 0)) with
    | true =>
      have he : e = true := by cases e <;> simp_all
      simp only [Bool.cond_true, ↓reduceIte]
      exact ⟨hg, Nat.le_refl _, by rw [he]⟩
    | false =>
      simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      have hg' : 2 * g + (bne e (t.testBit 0)).toNat < 2 ^ (c + 1) := by
        rw [Nat.pow_succ]; cases (bne e (t.testBit 0)) <;> simp <;> omega
      have := ih (bne e (t.testBit 0)) _ (c + 1) (t >>> 1) W ext hg'
      rw [up_two] at this
      exact ⟨this.1, by omega, this.2.2⟩

/-! ## Step counts -/

theorem rswL_len (xs : List Bool) : ∀ (e : Bool) (W : List Bool), W.length ≤ (rswL e W xs).1.length := by
  induction xs with
  | nil => intro e W; exact Nat.le_refl _
  | cons x xs ih =>
    intro e W
    simp only [rswL]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (by simp) (ih _ _)

/-- The right sweep takes two steps for every letter that it writes. -/
theorem rsweepC (xs : List Bool) : ∀ (e : Bool) (W : List Bool) (S R : Tape), ∃ n,
    2 * (rswL e W xs).1.length ≤ n + 2 * W.length ∧ steps n ⟨zl2 W S, zl2 xs R, fst e⟩ = some (rswC S R (rswL e W xs)) := by
  induction xs with
  | nil => intro e W S R; exact ⟨0, by simp [rswL], rfl⟩
  | cons x xs ih =>
    intro e W S R
    by_cases h : (e && !x) = true
    · refine ⟨0, by simp [rswL, h], ?_⟩
      simp only [rswL, h, ↓reduceIte]
      cases e <;> cases x <;> simp at h
      rfl
    · have h' : (e && !x) = false := by cases hh : (e && !x) <;> simp_all
      obtain ⟨n, hc, hn⟩ := ih (bne e x) (bne e x :: W) S R
      simp only [rswL, h', Bool.false_eq_true, ↓reduceIte]
      refine ⟨2 + n, by simp only [List.length_cons] at hc; omega, ?_⟩
      exact steps_seq trans (rsweep2_1 e x h' (zl2 W S) (zl2 xs R)) hn

/-- `b` is reached from `a` after at least `n` steps. -/
def Rch (n : Nat) (a b : AS) : Prop := ∃ k, n ≤ k ∧ steps k (cfg a) = some (cfg b)

theorem Rch.seq {n m : Nat} {a b c : AS} (h : Rch n a b) (h' : Rch m b c) : Rch (n + m) a c := by
  obtain ⟨k, hk, h⟩ := h; obtain ⟨l, hl, h'⟩ := h'
  exact ⟨k + l, by omega, steps_seq trans h h'⟩

/-! ## The bounces with step counts -/

theorem turnT {w W r' : List Bool} {p r : Bool} {s : List Bool}
    (h : rswL false [false] ((sx true w).reverse ++ true :: s) = (W, true, some r')) :
    Rch (2 * w.length + 2 * W.length - 2) (.T w p s r) (.T W (bne p (par true w)) r' r) := by
  have h0 : steps 1 (cfg (.T w p s r)) = some (onL (zl2 w (pre p)) (zl2 (true :: s) (rt r)) (pst true)) := rfl
  have h1 := sweep2 w (pre p) true (zl2 (true :: s) (rt r))
  have h2 := lend p (par true w) (zl2 (sx true w).reverse (zl2 (true :: s) (rt r)))
  obtain ⟨m, hm, h3⟩ := rsweepC ((sx true w).reverse ++ true :: s) false [false] (pre (bne p (par true w))) (rt r)
  rw [zl2_append] at h3
  rw [h] at h3 hm
  refine ⟨_, ?_, steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h3⟩
  simp only [List.length_cons, List.length_nil] at hm
  omega

theorem turn2_odd' {N O W r' : List Bool} {p r : Bool} {s : List Bool} (hq : par true N = true)
    (h : rswL false [] ((sx true N).reverse ++ true :: s) = (W, true, some r')) :
    Rch (2 * N.length) (.T2 N (true :: O) p s r) (.T2 W (false :: O) p r' r) := by
  have g0 : steps 1 (cfg (.T2 N (true :: O) p s r)) =
    some (onL (zl2 N (cons true (zl2 (true :: O) (pre p)))) (zl2 (true :: s) (rt r)) (pst true)) := rfl
  have g1 := sweep2 N (cons true (zl2 (true :: O) (pre p))) true (zl2 (true :: s) (rt r))
  rw [hq] at g1
  have g2 := o_odd (zl2 (true :: O) (pre p)) (zl2 (sx true N).reverse (zl2 (true :: s) (rt r)))
  have g3 := eturn (zl2 O (pre p)) (cons true (zl2 (sx true N).reverse (zl2 (true :: s) (rt r))))
  have g4 := f_lone (app [true, true] (zl2 O (pre p))) (zl2 (sx true N).reverse (zl2 (true :: s) (rt r)))
  obtain ⟨m, _, g5⟩ := rsweepC ((sx true N).reverse ++ true :: s) false [] (cons true (zl2 (false :: O) (pre p))) (rt r)
  rw [zl2_append, h] at g5
  exact ⟨_, by omega, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans
          (steps_seq trans g0 g1) g2) g3) g4) g5⟩

theorem turn2_even' {N O W W1 r' : List Bool} {p r : Bool} {s : List Bool} (hq : par true N = false)
    (h1 : rswL false [false] (sx false (true :: O)).reverse = (W1, false, none))
    (h : rswL false [] ((sx true N).reverse ++ true :: s) = (W, true, some r')) :
    Rch (2 * O.length + 2 * W1.length - 2) (.T2 N (true :: O) p s r) (.T2 W W1 (bne p (par false (true :: O))) r' r) := by
  have g0 : steps 1 (cfg (.T2 N (true :: O) p s r)) =
    some (onL (zl2 N (cons true (zl2 (true :: O) (pre p)))) (zl2 (true :: s) (rt r)) (pst true)) := rfl
  have g1 := sweep2 N (cons true (zl2 (true :: O) (pre p))) true (zl2 (true :: s) (rt r))
  rw [hq] at g1
  have g2 := o_even (zl2 (true :: O) (pre p)) (zl2 (sx true N).reverse (zl2 (true :: s) (rt r)))
  have g3 := sweep2 (true :: O) (pre p) false (cons true (zl2 (sx true N).reverse (zl2 (true :: s) (rt r))))
  have g4 := lend p (par false (true :: O))
    (zl2 (sx false (true :: O)).reverse (cons true (zl2 (sx true N).reverse (zl2 (true :: s) (rt r)))))
  obtain ⟨m, hm, g5⟩ := rsweepC (sx false (true :: O)).reverse false [false] (pre (bne p (par false (true :: O))))
    (cons true (zl2 (sx true N).reverse (zl2 (true :: s) (rt r))))
  rw [h1] at g5 hm
  have g6 := f_lone (zl2 W1 (pre (bne p (par false (true :: O))))) (zl2 (sx true N).reverse (zl2 (true :: s) (rt r)))
  obtain ⟨m2, _, g7⟩ := rsweepC ((sx true N).reverse ++ true :: s) false []
    (cons true (zl2 W1 (pre (bne p (par false (true :: O)))))) (rt r)
  rw [zl2_append, h] at g7
  refine ⟨_, ?_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans
    (steps_seq trans g0 g1) g2) g3) g4) g5) g6) g7⟩
  simp only [List.length_cons, List.length_nil] at hm ⊢
  omega

/-- The lone 1 commutes with an `a`. -/
theorem cfg_shift (N O : List Bool) (p : Bool) (s : List Bool) (r : Bool) :
    cfg (.T2 N (false :: O) p s r) = cfg (.T2 (N ++ [false]) O p s r) := shift_a N O p s (rt r)

end H75625
