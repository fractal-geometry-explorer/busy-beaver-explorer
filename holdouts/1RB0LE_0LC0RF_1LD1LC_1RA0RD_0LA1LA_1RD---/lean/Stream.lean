import Blocks
import Source

/-!
# 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---: the signal modulo 2, many levels at once

`Good n s L`: the left tape `L` answers the first `n` bits of the signal `s` as a settled level does.
`good_runs`: if `Good n` holds for the all-ones signal and the start tape `1`, the machine runs for at least `8 n²` steps.
`peel`: a settled block (`0001`, `1011` or `1001`) can be taken off; the tape behind it must then be good for the
signal `pre p s`, a running sum modulo 2 of `s`.  So `J = 2^k` levels turn a signal `s` into a signal `s'` with
`s'(i) = s(T + i) + s'(i - J)`, where `T` is the number of bits used up on the way (`Lag`).
`run`: a program that takes off `2^k` levels, with signals as binary numbers; `run_ok`: what it finds is so.  Kernel only.
-/

namespace H52729

open TM

/-! ## Good tapes -/

/-- `L` answers one bit of the signal as a settled level does and becomes `L'`. -/
def Tok (c : Bool) (L L' : Tape) : Prop :=
  match c with
  | true => ∃ L1 L2 L3, Ans .C .D L L1 ∧ Ans .D .A L1 L2 ∧ Ans .E .F L2 L3 ∧ Ans .E .A L3 L'
  | false => ∃ L3, Ans .E .F L L3 ∧ Ans .E .A L3 L'

def Good : Nat → (Nat → Bool) → Tape → Prop
  | 0, _, _ => True
  | n + 1, s, L => ∃ L', Tok (s 0) L L' ∧ Good n (fun i => s (i + 1)) L'

theorem good_run (n : Nat) : ∀ (s : Nat → Bool) (L : Tape) (m : Nat), (∀ i, i < n → s i = true) → Good n s L →
    ∃ k L', 8 * n * n + 16 * n * m ≤ k ∧ steps k (cfgR L m) = some (cfgR L' (m + n)) := by
  induction n with
  | zero => intro s L m _ _; exact ⟨0, L, by simp, rfl⟩
  | succ n ih =>
    intro s L m hs hg
    obtain ⟨L4, ht, hg⟩ := hg
    rw [hs 0 (by omega)] at ht
    obtain ⟨L1, L2, L3, a1, a2, a3, a4⟩ := ht
    obtain ⟨k, hk, r⟩ := round L L1 L2 L3 L4 m a1 a2 a3 a4
    obtain ⟨k', L', hk', r'⟩ := ih _ L4 (m + 1) (fun i hi => hs (i + 1) (by omega)) hg
    refine ⟨k + k', L', ?_, ?_⟩
    · have e1 : 8 * (n + 1) * (n + 1) = 8 * n * n + 16 * n + 8 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      have e2 : 16 * (n + 1) * m = 16 * n * m + 16 * m := by rw [Nat.mul_add, Nat.add_mul]
      have e3 : 16 * n * (m + 1) = 16 * n * m + 16 * n := by rw [Nat.mul_add]; omega
      omega
    · have e : m + (n + 1) = m + 1 + n := by omega
      rw [e]; exact steps_seq trans r r'

theorem good_runs {n : Nat} (h : Good n (fun _ => true) (tape [.b0001])) {N : Nat} (hN : N ≤ 8 * n * n) :
    ∃ c, steps N (blankCfg .A) = some c := by
  have e : tape [.b0001] = cons true blank := by simp only [tape, Blk.cells, app, cons_false_blank]
  rw [e] at h
  obtain ⟨k, L', hk, r⟩ := good_run n _ _ 0 (fun _ _ => rfl) h
  have hr := steps_seq trans start r
  obtain ⟨d, hd⟩ : ∃ d, 51 + k = N + d := ⟨51 + k - N, by omega⟩
  rw [hd] at hr
  exact steps_le trans hr

/-! ## One settled block -/

/-- The signal a settled block passes on; `p` is true for `1011`. -/
def pre (p : Bool) (s : Nat → Bool) : Nat → Bool
  | 0 => s 0 ^^ !p
  | i + 1 => s (i + 1) ^^ pre p s i

theorem pre_succ (p : Bool) (s : Nat → Bool) : (fun i => pre p s (i + 1)) = pre (p ^^ s 0) (fun i => s (i + 1)) := by
  funext i
  induction i with
  | zero => simp only [pre]; cases s 0 <;> cases s 1 <;> cases p <;> rfl
  | succ i ih => rw [pre, ih]; rfl

theorem peel (n : Nat) : ∀ s L,
    (Good n (pre false s) L → Good n s (app Blk.b0001.cells L)) ∧
    (Good n (pre true s) L → Good n s (app Blk.b1011.cells L)) ∧
    (∀ L', Ans .E .A L L' → Good n (pre false s) L' → Good n s (app Blk.b1001.cells L)) := by
  induction n with
  | zero => intro s L; exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial⟩
  | succ n ih =>
    intro s L
    have tl : ∀ p L4, Good n (fun i => pre p s (i + 1)) L4 → Good n (pre (p ^^ s 0) (fun i => s (i + 1))) L4 := by
      intro p L4 h; rwa [pre_succ] at h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨L4, ht, hg⟩
      have hg := tl _ _ hg
      cases hs : s 0 with
      | false =>
        simp only [pre, hs, Bool.false_xor, Bool.not_false] at ht hg
        obtain ⟨L1, L2, L3, a1, a2, a3, a4⟩ := ht
        refine ⟨app Blk.b1001.cells L3, ?_, (ih _ L3).2.2 L4 a4 hg⟩
        rw [hs]
        exact ⟨_, fun R => Z0_0 L R, fun R => Z0_1 L L1 L2 L3 R a1 a2 a3⟩
      | true =>
        simp only [pre, hs, Bool.not_false, Bool.xor_true, Bool.not_true] at ht hg
        obtain ⟨L3, a3, a4⟩ := ht
        refine ⟨app Blk.b1011.cells L4, ?_, (ih _ L4).2.1 hg⟩
        rw [hs]
        exact ⟨_, _, _, fun R => Z1_0 L R, fun R => Z1_1 L R, fun R => Z1_2 L L3 R a3, fun R => Z1_3 L3 L4 R a4⟩
    · rintro ⟨L4, ht, hg⟩
      have hg := tl _ _ hg
      cases hs : s 0 with
      | false =>
        simp only [pre, hs, Bool.xor_false, Bool.not_true] at ht hg
        obtain ⟨L3, a3, a4⟩ := ht
        refine ⟨app Blk.b1011.cells L4, ?_, (ih _ L4).2.1 hg⟩
        rw [hs]
        exact ⟨_, fun R => S0_0 L L3 R a3, fun R => S0_1 L3 L4 R a4⟩
      | true =>
        simp only [pre, hs, Bool.xor_true, Bool.not_true, Bool.xor_false] at ht hg
        obtain ⟨L1, L2, L3, a1, a2, a3, a4⟩ := ht
        refine ⟨app Blk.b1001.cells L3, ?_, (ih _ L3).2.2 L4 a4 hg⟩
        rw [hs]
        exact ⟨_, _, _, fun R => S1_0 L R, fun R => S1_1 L R, fun R => S1_2 L R, fun R => S1_3 L L1 L2 L3 R a1 a2 a3⟩
    · rintro L0 a0 ⟨L4, ht, hg⟩
      have hg := tl _ _ hg
      cases hs : s 0 with
      | false =>
        simp only [pre, hs, Bool.false_xor, Bool.not_false] at ht hg
        obtain ⟨L1, L2, L3, a1, a2, a3, a4⟩ := ht
        refine ⟨app Blk.b1001.cells L3, ?_, (ih _ L3).2.2 L4 a4 hg⟩
        rw [hs]
        exact ⟨_, fun R => P0_0 L R, fun R => P0_1 L L0 L1 L2 L3 R a0 a1 a2 a3⟩
      | true =>
        simp only [pre, hs, Bool.not_false, Bool.xor_true, Bool.not_true] at ht hg
        obtain ⟨L3, a3, a4⟩ := ht
        refine ⟨app Blk.b1011.cells L4, ?_, (ih _ L4).2.1 hg⟩
        rw [hs]
        exact ⟨_, _, _, fun R => P1_0 L L0 R a0, fun R => P1_1 L0 R, fun R => P1_2 L0 L3 R a3, fun R => P1_3 L3 L4 R a4⟩

/-! ## Signals as binary numbers -/

/-- `a <<< n`.  Compiled code is much faster at a product of small numbers than at a left shift. -/
def shl (a n : Nat) : Nat :=
  match n with
  | 1 => a * 2
  | 2 => a * 4
  | 4 => a * 16
  | 8 => a * 256
  | 16 => a * 65536
  | n => a <<< n

theorem shl_eq (a n : Nat) : shl a n = a <<< n := by
  unfold shl; split <;> simp only [Nat.shiftLeft_eq, Nat.reducePow]

/-- `2^m - 1` for small `m`. -/
def masks : Array Nat := #[
  0, 1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, 4095, 8191, 16383, 32767, 65535, 131071, 262143, 524287,
  1048575, 2097151, 4194303, 8388607, 16777215, 33554431, 67108863, 134217727, 268435455, 536870911, 1073741823,
  2147483647, 4294967295, 8589934591, 17179869183, 34359738367, 68719476735, 137438953471, 274877906943,
  549755813887, 1099511627775, 2199023255551, 4398046511103, 8796093022207, 17592186044415, 35184372088831,
  70368744177663, 140737488355327, 281474976710655, 562949953421311, 1125899906842623, 2251799813685247,
  4503599627370495, 9007199254740991, 18014398509481983, 36028797018963967, 72057594037927935, 144115188075855871,
  288230376151711743, 576460752303423487, 1152921504606846975, 2305843009213693951]

theorem masks_eq : ∀ m, (h : m < masks.size) → masks[m] = 2 ^ m - 1 := by decide +kernel

/-- The first `m` bits of `w`. -/
def cut (m w : Nat) : Nat :=
  if h : m < masks.size then w &&& masks[m] else w ^^^ ((w >>> m) <<< m)

theorem testBit_cut (m w i : Nat) : (cut m w).testBit i = (decide (i < m) && w.testBit i) := by
  unfold cut
  split
  · rename_i h
    have e : masks[m] = 2 ^ m - 1 := masks_eq m h
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_comm]
  · rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h : i < m
    · have : ¬ m ≤ i := by omega
      simp [h, this]
    · have h1 : m ≤ i := by omega
      have h2 : m + (i - m) = i := by omega
      simp [h, h1, h2]

/-- `f x`, with `x` evaluated first (for the kernel, which would otherwise carry it along as an expression). -/
@[inline] def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

/-- Division of `z` by `1 + x^J` modulo 2, good for the first `J * 2^r` bits. -/
def lag : Nat → Nat → Nat → Nat
  | 0, _, z => z
  | r + 1, J, z => force (lag r J z) fun y => y ^^^ shl y (J * 2 ^ r)

theorem shl_xor (a b n : Nat) : (a ^^^ b) <<< n = a <<< n ^^^ b <<< n := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
  cases decide (i ≥ n) <;> simp

theorem lag_eq (r J z : Nat) : lag r J z ^^^ (lag r J z <<< J) = z ^^^ (z <<< (J * 2 ^ r)) := by
  induction r with
  | zero => simp [lag]
  | succ r ih =>
    have e1 : ∀ y a : Nat, (y ^^^ y <<< a) ^^^ ((y ^^^ y <<< a) <<< J) = (y ^^^ y <<< J) ^^^ ((y ^^^ y <<< J) <<< a) := by
      intro y a
      rw [shl_xor, shl_xor, ← Nat.shiftLeft_add, ← Nat.shiftLeft_add, Nat.add_comm a J]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases y.testBit i <;> cases (y <<< a).testBit i <;> cases (y <<< J).testBit i <;> cases (y <<< (J + a)).testBit i <;> rfl
    have e0 : lag (r + 1) J z = lag r J z ^^^ (lag r J z) <<< (J * 2 ^ r) := by
      rw [← shl_eq, lag, force_eq]
    rw [e0]
    show (lag r J z ^^^ (lag r J z) <<< (J * 2 ^ r)) ^^^ ((lag r J z ^^^ (lag r J z) <<< (J * 2 ^ r)) <<< J) = _
    rw [e1, ih, shl_xor, ← Nat.shiftLeft_add]
    have e2 : J * 2 ^ r + J * 2 ^ r = J * 2 ^ (r + 1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
    rw [e2]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases z.testBit i <;> cases (z <<< (J * 2 ^ r)).testBit i <;> cases (z <<< (J * 2 ^ (r + 1))).testBit i <;> rfl

theorem lag_bit {r J z i : Nat} (hi : i < J * 2 ^ r) :
    (lag r J z).testBit i = (z.testBit i ^^ (decide (J ≤ i) && (lag r J z).testBit (i - J))) := by
  have h := congrArg (fun w => w.testBit i) (lag_eq r J z)
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, ge_iff_le] at h
  have h0 : decide (J * 2 ^ r ≤ i) = false := by simp; omega
  rw [h0] at h
  revert h
  cases (lag r J z).testBit i <;> cases z.testBit i <;> cases (decide (J ≤ i) && (lag r J z).testBit (i - J)) <;> simp

/-- The first `n` bits of the signal `s` are those of `w`. -/
def Agree (n w : Nat) (s : Nat → Bool) : Prop := ∀ i, i < n → s i = w.testBit i

/-- `J` levels turn `s` into `s'` and use up `T` bits. -/
def Lag (J T : Nat) (s s' : Nat → Bool) : Prop := ∀ i, J ≤ i → s' i = (s (T + i) ^^ s' (i - J))

/-- The bits of `s'` up to `len`: the first `J` are those of `ini`, the others follow from `z`, the bits of `s` from `T` on. -/
def ext (J len z ini : Nat) : Nat :=
  cut len (lag (Nat.log2 (len / J) + 1) J (z ^^^ cut J (z ^^^ ini)))

theorem ext_ok {J len z ini n T : Nat} {s s' : Nat → Bool} (hJ : 0 < J) (hl : Lag J T s s') (hi : Agree n ini s')
    (hn : J ≤ n) (hz : ∀ i, i < len → s (T + i) = z.testBit i) : Agree len (ext J len z ini) s' := by
  have hlen : len < J * 2 ^ (Nat.log2 (len / J) + 1) := by
    have h1 : len / J < 2 ^ (Nat.log2 (len / J) + 1) := Nat.lt_log2_self
    have h2 := (Nat.div_lt_iff_lt_mul hJ).1 h1
    rwa [Nat.mul_comm] at h2
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hil
    rw [ext, testBit_cut, lag_bit (by omega), Nat.testBit_xor, testBit_cut, Nat.testBit_xor]
    by_cases h : J ≤ i
    · have e : J + (i - J) = i := by omega
      have h' : ¬ i < J := by omega
      have hp := ih (i - J) (by omega) (by omega)
      rw [ext, testBit_cut] at hp
      have h2 : i - J < len := by omega
      simp only [h2, decide_true, Bool.true_and] at hp
      rw [hl i h, hz i hil, hp]
      simp [h, h', hil]
    · have h' : i < J := by omega
      rw [hi i (by omega)]
      simp [h, h', hil]

/-! ## The program -/

/-- Do the first `B` blocks look settled?  `h`: the block still waits for the last letter of its bit.  Nothing is proved
about this test; it only decides when the program takes a block off. -/
def ready : Nat → Bool → List Blk → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | B + 1, false, b :: F =>
    match b with
    | .b0001 | .b1011 => ready B false F
    | .b1001 => ready B true F
    | _ => false
  | B + 1, true, b :: F =>
    match b with
    | .b1110 | .b1010 => ready B true F
    | .b0010 => ready B false F
    | _ => false

def bind' {α β : Type} (x : Option α) (f : α → Option β) : Option β :=
  match x with
  | none => none
  | some a => f a

theorem bind'_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : bind' x f = some b) :
    ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- The blocks after one bit of the signal. -/
def token (c : Bool) (F : List Blk) : Option (List Blk) :=
  let e := fun F => bind' (answer .E .F F) (answer .E .A)
  if c then bind' (bind' (answer .C .D F) (answer .D .A)) e else e F

theorem token_ok {c : Bool} {F F' : List Blk} (h : token c F = some F') : Tok c (tape F) (tape F') := by
  cases c with
  | false =>
    obtain ⟨F3, h3, h4⟩ := bind'_some (by simpa [token] using h)
    exact ⟨_, answer_ok h3, answer_ok h4⟩
  | true =>
    obtain ⟨F2, h2, h⟩ := bind'_some (by simpa [token] using h)
    obtain ⟨F1, h1, h2⟩ := bind'_some h2
    obtain ⟨F3, h3, h4⟩ := bind'_some h
    exact ⟨_, _, _, answer_ok h1, answer_ok h2, answer_ok h3, answer_ok h4⟩

/-- Feed bits of `w` (at most `n`) until the first `B` blocks look settled: the blocks, the rest of `w`, and how many
bits are left of the `n`. -/
def feed : Nat → Nat → List Blk → Nat → Option (List Blk × Nat × Nat)
  | 0, _, _, _ => none
  | n + 1, B, F, w =>
    if ready B false F then some (F, w, n + 1)
    else bind' (token (w.testBit 0) F) fun F => force (w >>> 1) fun w => feed n B F w

theorem feed_ok (n : Nat) : ∀ {B : Nat} {F : List Blk} {w : Nat} {F' : List Blk} {w' n' : Nat} {s : Nat → Bool},
    feed n B F w = some (F', w', n') → Agree n w s →
    n' ≤ n ∧ Agree n' w' (fun i => s (n - n' + i)) ∧
      ∀ N, Good N (fun i => s (n - n' + i)) (tape F') → Good (n - n' + N) s (tape F) := by
  induction n with
  | zero => intro B F w F' w' n' s h; cases h
  | succ n ih =>
    intro B F w F' w' n' s h ha
    unfold feed at h
    split at h
    · cases h; simp only [Nat.sub_self, Nat.zero_add]; exact ⟨Nat.le_refl _, ha, fun N h => h⟩
    · obtain ⟨F1, h1, h2⟩ := bind'_some h
      rw [force_eq] at h2
      have ha' : Agree n (w >>> 1) (fun i => s (i + 1)) := by
        intro i hi; rw [Nat.testBit_shiftRight, Nat.add_comm 1 i]; exact ha (i + 1) (by omega)
      obtain ⟨hn, hb, hg⟩ := ih h2 ha'
      have e : ∀ i, n - n' + i + 1 = n + 1 - n' + i := by intro i; omega
      simp only [e] at hb hg
      refine ⟨by omega, hb, fun N h => ?_⟩
      have := hg N h
      have e2 : n + 1 - n' + N = (n - n' + N) + 1 := by omega
      rw [e2]
      refine ⟨tape F1, ?_, this⟩
      rw [ha 0 (by omega)]; exact token_ok h1

/-- Take the first block off. -/
def top (F : List Blk) : Option (Bool × List Blk) :=
  match F with
  | .b0001 :: F => some (false, F)
  | .b1011 :: F => some (true, F)
  | .b1001 :: F => bind' (answer .E .A F) fun F => some (false, F)
  | _ => none

theorem top_ok {F F' : List Blk} {p : Bool} (h : top F = some (p, F')) (N : Nat) (s : Nat → Bool)
    (hg : Good N (pre p s) (tape F')) : Good N s (tape F) := by
  unfold top at h
  split at h
  · cases h; exact (peel N s _).1 hg
  · cases h; exact (peel N s _).2.1 hg
  · obtain ⟨F1, h1, h2⟩ := bind'_some h
    cases h2; exact (peel N s _).2.2 _ (answer_ok h1) hg
  · cases h

/-- What a stretch of `J` levels gives: the blocks, the first `n` bits `w` of the new signal, and the bits used up. -/
structure Res where
  F : List Blk
  w : Nat
  n : Nat
  T : Nat

/-- One level. -/
def level (B : Nat) (F : List Blk) (w n : Nat) : Option Res :=
  bind' (feed n B F w) fun (F, w, m) =>
  bind' (top F) fun (p, F) =>
  some ⟨F, cut m (lag (Nat.log2 m + 1) 1 (if p then w else w ^^^ 1)), m, n - m⟩

/-- How many blocks must look settled before one is taken off: `B`, `D` or `3 D`. -/
def depth (D B c : Nat) : Nat :=
  match c with
  | 0 => B
  | 1 => D
  | _ => 3 * D

/-- The bits `J` levels are given at most; short stretches get few, so that their signals fit in a machine word. -/
def need (D B J c : Nat) : Nat :=
  3 * J + 4 * max (depth D B c) (if J < 32 then B else if J < 512 then D else 3 * D) + 8

/-- Two stretches of `J` levels. -/
def twice (r1 r2 : List Blk → Nat → Nat → Option Res) (D B J c : Nat) (F : List Blk) (w n : Nat) : Option Res :=
  force (min n (need D B J c)) fun m =>
  force (cut m w) fun v =>
  bind' (r1 F v m) fun a =>
  force a.T fun T =>
  force (n - T) fun n1 =>
  force (ext J n1 (w >>> T) a.w) fun y =>
  force (min n1 (need D B J c)) fun m1 =>
  force (cut m1 y) fun v1 =>
  bind' (r2 a.F v1 m1) fun b =>
  force b.T fun T' =>
  force (min (n1 - T') (2 * J)) fun n2 =>
  if J ≤ a.n ∧ J ≤ b.n then
    force (ext J n2 (y >>> T') b.w) fun y2 => force (T + T') fun T => some ⟨b.F, y2, n2, T⟩
  else none

/-- `x`, or `y` when `x` fails. -/
@[inline] def orTry {α : Type} (x : Option α) (y : Unit → Option α) : Option α :=
  match x with
  | some a => some a
  | none => y ()

/-- `2^k` levels with the depth of `c`.  With `e`, the last 64 of them get at least the depth `D`, so that a block taken off
too early is noticed before the end; the first halves of long stretches are done like this.  A stretch that fails is done
again with more depth. -/
def run (D B : Nat) : Nat → Nat → Bool → List Blk → Nat → Nat → Option Res
  | 0, c, _, F, w, n => level (depth D B c) F w n
  | k + 1, c, e, F, w, n =>
    let half := fun c => twice (run D B k c (decide (9 ≤ k))) (run D B k c e) D B (2 ^ k) c F w n
    let last := fun _ => if 9 ≤ k then half 2 else none
    match c with
    | 0 =>
      match e && decide (k ≤ 5) with
      | true => half 1
      | false => orTry (half 0) fun _ => if 5 ≤ k then orTry (half 1) last else none
    | 1 => orTry (half 1) last
    | _ => half 2

/-- The result `r` of `J` levels from the blocks `F` and the signal `w` is right. -/
def Right (J : Nat) (F : List Blk) (w n : Nat) (r : Res) : Prop :=
  ∀ s, Agree n w s → ∃ s', Agree r.n r.w s' ∧ Lag J r.T s s' ∧
    ∀ N, Good N s' (tape r.F) → Good (r.T + N) s (tape F)

theorem level_ok {B : Nat} {F : List Blk} {w n : Nat} {r : Res} (h : level B F w n = some r) : Right 1 F w n r := by
  intro s ha
  obtain ⟨⟨F1, w1, m⟩, h1, h⟩ := bind'_some h
  obtain ⟨⟨p, F2⟩, h2, h⟩ := bind'_some h
  cases h
  obtain ⟨_, hb, hg⟩ := feed_ok n h1 ha
  clear h1
  refine ⟨pre p (fun i => s (n - m + i)), ?_, ?_, fun N h => hg N (top_ok h2 N _ h)⟩
  · have hm : m < 1 * 2 ^ (Nat.log2 m + 1) := by rw [Nat.one_mul]; exact Nat.lt_log2_self
    intro i
    show i < m → _ = (cut m (lag (Nat.log2 m + 1) 1 (if p then w1 else w1 ^^^ 1))).testBit i
    induction i with
    | zero =>
      intro hi
      have b0 : s (n - m + 0) = w1.testBit 0 := hb 0 hi
      rw [testBit_cut, lag_bit (by omega), pre, b0]
      have o : (1 : Nat).testBit 0 = true := rfl
      cases p with
      | false =>
        show (w1.testBit 0 ^^ true) = (decide (0 < m) && ((w1 ^^^ 1).testBit 0 ^^ false))
        rw [Nat.testBit_xor, o]; simp only [hi, decide_true, Bool.true_and, Bool.xor_false]
      | true => simp [hi]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      rw [testBit_cut] at ih
      have hi' : i < m := by omega
      simp only [hi', decide_true, Bool.true_and] at ih
      have b1 : s (n - m + (i + 1)) = w1.testBit (i + 1) := hb (i + 1) hi
      rw [testBit_cut, lag_bit (by omega), pre, b1, ih]
      have o : (1 : Nat).testBit (i + 1) = false := by simp [Nat.testBit_succ]
      cases p <;> simp [hi, Nat.testBit_xor, o]
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rfl

theorem twice_ok {r1 r2 : List Blk → Nat → Nat → Option Res} {D B J c : Nat} (hJ : 0 < J)
    (hk : ∀ {F w n r}, r1 F w n = some r → Right J F w n r) (hk' : ∀ {F w n r}, r2 F w n = some r → Right J F w n r) {F : List Blk} {w n : Nat} {r : Res}
    (h : twice r1 r2 D B J c F w n = some r) : Right (2 * J) F w n r := by
  intro s ha
  simp only [twice, force_eq] at h
  obtain ⟨a, h1, h⟩ := bind'_some h
  obtain ⟨b, h2, h⟩ := bind'_some h
  split at h
  case isFalse => cases h
  rename_i hn
  cases h
  have ca : ∀ {m n w : Nat} {s : Nat → Bool}, Agree n w s → Agree (min n m) (cut (min n m) w) s := by
    intro m n w s h i hi
    rw [testBit_cut, h i (by omega)]; simp [hi]
  obtain ⟨s1, b1, l1, g1⟩ := hk h1 s (ca ha)
  have e1 := ext_ok (len := n - a.T) (z := w >>> a.T) hJ l1 b1 hn.1 (by
    intro i hi; rw [Nat.testBit_shiftRight]; exact ha _ (by omega))
  obtain ⟨s2, b2, l2, g2⟩ := hk' h2 s1 (ca e1)
  have e2 := ext_ok (len := min (n - a.T - b.T) (2 * J)) (z := ext J (n - a.T) (w >>> a.T) a.w >>> b.T) hJ l2 b2 hn.2 (by
    intro i hi; rw [Nat.testBit_shiftRight]; exact e1 _ (by omega))
  refine ⟨s2, e2, ?_, ?_⟩
  · intro i hi
    show s2 i = (s (a.T + b.T + i) ^^ s2 (i - 2 * J))
    have x1 := l2 i (by omega)
    have x2 := l2 (i - J) (by omega)
    have x3 := l1 (b.T + i) (by omega)
    have e3 : b.T + (i - J) = b.T + i - J := by omega
    have e4 : i - J - J = i - 2 * J := by omega
    have e5 : a.T + (b.T + i) = a.T + b.T + i := by omega
    rw [e3, e4] at x2
    rw [e5] at x3
    rw [x1, x2, x3]
    cases s (a.T + b.T + i) <;> cases s1 (b.T + i - J) <;> cases s2 (i - 2 * J) <;> rfl
  · intro N h
    show Good (a.T + b.T + N) s (tape F)
    rw [Nat.add_assoc]
    exact g1 _ (g2 N h)

theorem orTry_some {α : Type} {x : Option α} {y : Unit → Option α} {a : α} (h : orTry x y = some a) :
    x = some a ∨ y () = some a := by
  cases x with
  | none => exact Or.inr h
  | some b => exact Or.inl h

theorem run_ok {D B : Nat} (k : Nat) : ∀ {c e F w n r}, run D B k c e F w n = some r → Right (2 ^ k) F w n r := by
  induction k with
  | zero => intro c e F w n r h; exact level_ok h
  | succ k ih =>
    intro c e F w n r h
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have p : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [e2]
    have half : ∀ {c}, twice (run D B k c (decide (9 ≤ k))) (run D B k c e) D B (2 ^ k) c F w n = some r →
        Right (2 * 2 ^ k) F w n r := fun h => twice_ok p ih ih h
    have last : (if 9 ≤ k then twice (run D B k 2 (decide (9 ≤ k))) (run D B k 2 e) D B (2 ^ k) 2 F w n else none) = some r →
        Right (2 * 2 ^ k) F w n r := by
      intro h; split at h
      · exact half h
      · cases h
    unfold run at h
    simp only at h
    split at h
    · split at h
      · exact half h
      · rcases orTry_some h with h | h
        · exact half h
        · by_cases h5 : 5 ≤ k
          · rw [ite_eq_left h5] at h
            rcases orTry_some h with h | h
            · exact half h
            · exact last h
          · rw [ite_eq_right h5] at h; cases h
    · rcases orTry_some h with h | h
      · exact half h
      · exact last h
    · exact half h

/-- Follow `2^k` levels from the start: the number of bits used up. -/
def bits (D k B : Nat) : Nat :=
  let n := 3 * 2 ^ k + 12 * D + 8
  match run D B k 0 false [.b0001] ((1 <<< n) - 1) n with
  | some r => r.T
  | none => 0

theorem runs_of_bits {D k B N : Nat} (h : N ≤ 8 * bits D k B * bits D k B) :
    ∃ c, steps N (blankCfg .A) = some c := by
  unfold bits at h
  revert h
  simp only
  split
  · rename_i r hr
    intro h
    obtain ⟨s', _, _, hg⟩ := run_ok k hr (fun _ => true) (by
      intro i hi
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [hi])
    exact good_runs (hg 0 trivial) h
  · intro h
    have : N = 0 := by omega
    subst this; exact ⟨_, rfl⟩

theorem runs_of_le {D k B T N : Nat} (h : T ≤ bits D k B) (hN : N ≤ 8 * T * T) :
    ∃ c, steps N (blankCfg .A) = some c :=
  runs_of_bits (D := D) (k := k) (B := B) (Nat.le_trans hN (Nat.mul_le_mul (Nat.mul_le_mul_left 8 h) h))

end H52729
