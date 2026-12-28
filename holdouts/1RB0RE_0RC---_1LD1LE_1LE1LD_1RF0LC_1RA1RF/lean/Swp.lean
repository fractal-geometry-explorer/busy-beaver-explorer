import Turns

/-!
# One sweep over a zone, as numbers

The zone is a number `w < 2^n`, lowest bit nearest the head.  The row that the two sweeps write is a number `F` with
`F k + F (k+2) = w (k+1)`: the two classes of places are running XORs of their own.  `swp` finds `F`, the place where the
right sweep stops and what is left of the frozen word; `Row` is what a proof needs to know about `F`.
-/

namespace H75625

open TM Shift

/-- `F` is the row that the sweeps write for the zone `w` of `n` letters; `a` is its last letter. -/
structure Row (w n F : Nat) (a : Bool) : Prop where
  pos : 0 < n
  lt : F < 2 ^ n
  low : bne (F.testBit 0) (F.testBit 1) = !(w.testBit 0)
  rec' : ∀ k, k + 1 < n → bne (F.testBit k) (F.testBit (k + 2)) = w.testBit (k + 1)
  top : F.testBit (n - 1) = a

theorem Row.A {w n F : Nat} {a : Bool} (h : Row w n F a) :
    sx true (up w n) = up (F ^^^ (F >>> 1)) n ∧ par true (up w n) = a := by
  have hA := F_bits (A := F ^^^ (F >>> 1)) (F := F) rfl
  have h1 := sx_up n w (F ^^^ (F >>> 1)) true (by
    intro k hk
    rw [hA]
    cases k with
    | zero =>
      have := h.low
      revert this
      simp only [↓reduceIte, Nat.zero_add]
      cases F.testBit 0 <;> cases F.testBit 1 <;> cases w.testBit 0 <;> simp
    | succ k =>
      have := h.rec' k hk
      rw [ite_eq_right (by omega), show k + 1 - 1 = k by omega, hA, ← this]
      cases F.testBit k <;> cases F.testBit (k + 1) <;> cases F.testBit (k + 2) <;> rfl)
  refine ⟨h1.1, ?_⟩
  rw [h1.2, ite_eq_right (by have := h.pos; omega), hA, show n - 1 + 1 = n by have := h.pos; omega,
    Nat.testBit_lt_two_pow h.lt, h.top]
  cases a <;> rfl

/-- `dn A i` in front of the word `t`. -/
def rv : Nat → Nat → Nat → Nat
  | 0, _, t => t
  | i + 1, A, t => rv i (A >>> 1) (2 * t + (A.testBit 0).toNat)

theorem rv_ok (i : Nat) : ∀ (A t m : Nat) (ext : List Bool), up (rv i A t) (m + i) ++ ext = dn A i ++ (up t m ++ ext) := by
  induction i with
  | zero => intro A t m ext; rfl
  | succ i ih =>
    intro A t m ext
    rw [rv, show m + (i + 1) = (m + 1) + i by omega, ih, up_two, dn_front]
    simp

/-- The sweep that stops at letter `i` of the zone. -/
theorem Row.zone {w n F i : Nat} {a : Bool} (h : Row w n F a) (h0 : F.testBit i = true) (h1 : F.testBit (i + 1) = true)
    (hno : ∀ k, i < k → (F.testBit (k + 1) && F.testBit k) = false) (t m : Nat) (W0 ext : List Bool) :
    rswL false W0 ((sx true (up w n)).reverse ++ (up t m ++ ext)) =
      (up (F >>> (i + 1)) (n - i - 1) ++ W0, true, some (up (rv i (F ^^^ (F >>> 1)) t) (m + i) ++ ext)) := by
  have hi : i + 1 < n := by
    apply Classical.byContradiction; intro hc
    have : F.testBit (i + 1) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [this] at h1; exact absurd h1 (by decide)
  have := rswL_stop (F ^^^ (F >>> 1)) F i (F_bits rfl) h0 h1 (up t m ++ ext) (n - i - 1) W0 (fun k hk _ => hno k hk)
  rw [show i + 1 + (n - i - 1) = n by omega, Nat.testBit_lt_two_pow h.lt] at this
  rw [h.A.1, dn_eq, this, rv_ok]

/-- The sweep that passes the zone and stops in the frozen word. -/
theorem Row.word {w n F : Nat} {a : Bool} (h : Row w n F a) (hno : ∀ k, (F.testBit (k + 1) && F.testBit k) = false)
    {t m m' : Nat} (hm : (go m (F.testBit 0) 0 0 t).m = some m') (W0 ext : List Bool) :
    rswL false W0 ((sx true (up w n)).reverse ++ (up t m ++ ext)) =
      (up ((F <<< (go m (F.testBit 0) 0 0 t).c) ^^^ (go m (F.testBit 0) 0 0 t).g) ((go m (F.testBit 0) 0 0 t).c + n) ++ W0, true,
        some (up (go m (F.testBit 0) 0 0 t).t m' ++ ext)) := by
  have h1 := rswL_pass (F ^^^ (F >>> 1)) F (F_bits rfl) (up t m ++ ext) n W0 (fun k _ => hno k)
  rw [Nat.testBit_lt_two_pow h.lt] at h1
  have h2 := go_ok m (F.testBit 0) 0 0 t (up F n ++ W0) ext (by simp)
  rw [hm] at h2
  rw [h.A.1, dn_eq, h1, up_glue _ _ _ _ h2.1, List.append_assoc]
  exact h2.2.2

/-- The sweep that runs off the frozen word. -/
theorem Row.off {w n F : Nat} {a : Bool} (h : Row w n F a) (hno : ∀ k, (F.testBit (k + 1) && F.testBit k) = false)
    {t m : Nat} (hm : (go m (F.testBit 0) 0 0 t).m = none) (W0 : List Bool) :
    rswL false W0 ((sx true (up w n)).reverse ++ up t m) =
      (up ((F <<< (go m (F.testBit 0) 0 0 t).c) ^^^ (go m (F.testBit 0) 0 0 t).g) ((go m (F.testBit 0) 0 0 t).c + n) ++ W0,
        (go m (F.testBit 0) 0 0 t).e, none) := by
  have h1 := rswL_pass (F ^^^ (F >>> 1)) F (F_bits rfl) (up t m) n W0 (fun k _ => hno k)
  rw [Nat.testBit_lt_two_pow h.lt] at h1
  have h2 := go_ok m (F.testBit 0) 0 0 t (up F n ++ W0) [] (by simp)
  rw [hm] at h2
  rw [h.A.1, dn_eq, h1, up_glue _ _ _ _ h2.1, List.append_assoc]
  have h3 := h2.2.2
  simp only [List.append_nil] at h3
  exact h3

/-! ## Finding the row -/

/-- `x + x/z² + x/z⁴ + …` by doubling. -/
def sf : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, t, x => bif Nat.beq (x >>> t) 0 then x else sf f (t + t) (x ^^^ (x >>> t))

/-- Bits 1, 3, 5, … below `2^(f+1)`. -/
def mk : Nat → Nat
  | 0 => 2
  | f + 1 => mk f ^^^ (mk f <<< 2 ^ (f + 1))

def combC : Nat := mk 11

/-- Every second bit from `n - 1` down. -/
def comb (n : Nat) : Nat := bif Nat.ble n 4096 then combC >>> (4096 - n) else mk n.log2 >>> (2 ^ (n.log2 + 1) - n)

/-- The row of a zone. -/
def row (w n : Nat) : Nat × Bool :=
  let x := sf 64 2 (w >>> 1)
  let a := bne (bne (x.testBit 0) (x.testBit 1)) (!(w.testBit 0))
  (bif a then x ^^^ comb n else x, a)

/-- The equation of a row, checked. -/
def rowOk (w n F : Nat) (a : Bool) : Bool :=
  Nat.ble 1 n && (Nat.beq (F >>> n) 0 && (Nat.beq (w >>> n) 0 && ((bne (F.testBit 0) (F.testBit 1) == !(w.testBit 0)) &&
    Nat.beq (F ^^^ (F >>> 2)) ((w >>> 1) ^^^ (a.toNat <<< (n - 1))))))

theorem lt_of_shr {x n : Nat} (h : Nat.beq (x >>> n) 0 = true) : x < 2 ^ n := by
  have := Nat.eq_of_beq_eq_true h
  rw [Nat.shiftRight_eq_div_pow] at this
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)).1 this

theorem rowOk_ok {w n F : Nat} {a : Bool} (h : rowOk w n F a = true) : Row w n F a ∧ w < 2 ^ n := by
  simp only [rowOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hn : 1 ≤ n := Nat.le_of_ble_eq_true h1
  have hF := lt_of_shr h2
  have hw := lt_of_shr h3
  have he := Nat.eq_of_beq_eq_true h5
  have hb : ∀ k, bne (F.testBit k) (F.testBit (k + 2)) = bne (w.testBit (k + 1)) (decide (k ≥ n - 1) && a.toNat.testBit (k - (n - 1))) := by
    intro k
    have := congrArg (fun x => x.testBit k) he
    simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight] at this
    rw [Nat.add_comm 2 k, Nat.add_comm 1 k] at this
    exact this
  refine ⟨⟨hn, hF, eq_of_beq h4, ?_, ?_⟩, hw⟩
  · intro k hk
    rw [hb k]; simp [show ¬ k ≥ n - 1 by omega]
  · have := hb (n - 1)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hF (Nat.pow_le_pow_right (by omega) (by omega : n ≤ n - 1 + 2))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega : n ≤ n - 1 + 1)))] at this
    simp at this
    rw [this]; cases a <;> rfl

/-- What a sweep leaves: the zone `W` (without the letter that was there before), its length, the change `c` or `-i` of the
place of every old letter, the frozen word. -/
structure Sw where
  a : Bool
  W : Nat
  nW : Nat
  i : Nat
  c : Nat
  t : Nat
  m : Nat

/-- One sweep, if the frozen word is long enough. -/
def swp (w n t m : Nat) : Option Sw :=
  match row w n with
  | (F, a) =>
    bif rowOk w n F a then
      let D := F &&& (F >>> 1)
      bif Nat.beq D 0 then
        match go m (F.testBit 0) 0 0 t with
        | ⟨c, g, _, t', some m'⟩ => some ⟨a, (F <<< c) ^^^ g, c + n, 0, c + 1, t', m'⟩
        | _ => none
      else
        let i := D.log2
        bif Nat.beq (F >>> (i + 2) &&& (F >>> (i + 1))) 0 && (F.testBit i && F.testBit (i + 1)) then
          some ⟨a, F >>> (i + 1), n - i - 1, i, 0, rv i (F ^^^ (F >>> 1)) t, m + i⟩
        else none
    else none

theorem no11 {F : Nat} {i : Nat} (h : F >>> (i + 1) &&& (F >>> i) = 0) (k : Nat) (hk : i ≤ k) :
    (F.testBit (k + 1) && F.testBit k) = false := by
  have := congrArg (fun x => x.testBit (k - i)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at this
  rw [show i + 1 + (k - i) = k + 1 by omega, show i + (k - i) = k by omega] at this
  exact this

/-- The two ways a sweep ends. -/
inductive Swp (w n t m : Nat) (r : Sw) : Prop
  | zone (F : Nat) (row : Row w n F r.a) (h0 : F.testBit r.i = true) (h1 : F.testBit (r.i + 1) = true)
      (hno : ∀ k, r.i < k → (F.testBit (k + 1) && F.testBit k) = false) (hW : r.W = F >>> (r.i + 1))
      (hn : r.nW = n - r.i - 1) (hc : r.c = 0) (ht : r.t = rv r.i (F ^^^ (F >>> 1)) t) (hm : r.m = m + r.i)
  | word (F : Nat) (row : Row w n F r.a) (hno : ∀ k, (F.testBit (k + 1) && F.testBit k) = false)
      (hg : (go m (F.testBit 0) 0 0 t).m = some r.m) (hW : r.W = (F <<< (go m (F.testBit 0) 0 0 t).c) ^^^ (go m (F.testBit 0) 0 0 t).g)
      (hn : r.nW = (go m (F.testBit 0) 0 0 t).c + n) (hc : r.c = (go m (F.testBit 0) 0 0 t).c + 1) (hi : r.i = 0)
      (ht : r.t = (go m (F.testBit 0) 0 0 t).t)

theorem swp_ok {w n t m : Nat} {r : Sw} (h : swp w n t m = some r) : Swp w n t m r ∧ w < 2 ^ n := by
  unfold swp at h
  revert h
  generalize row w n = x
  obtain ⟨F, a⟩ := x
  intro h
  simp only at h
  cases hr : rowOk w n F a with
  | false => rw [hr] at h; simp at h
  | true =>
    rw [hr] at h
    simp only [Bool.cond_true] at h
    obtain ⟨hrow, hw⟩ := rowOk_ok hr
    refine ⟨?_, hw⟩
    cases hD : Nat.beq (F &&& (F >>> 1)) 0 with
    | true =>
      rw [hD] at h
      simp only [Bool.cond_true] at h
      have hno : ∀ k, (F.testBit (k + 1) && F.testBit k) = false := by
        intro k
        apply no11 (i := 0) _ k (by omega)
        rw [Nat.zero_add, Nat.shiftRight_zero, Nat.and_comm]
        exact Nat.eq_of_beq_eq_true hD
      cases hg : go m (F.testBit 0) 0 0 t with
      | mk c g e t' m' =>
        rw [hg] at h
        cases m' with
        | none => simp at h
        | some m' =>
          simp only [Option.some.injEq] at h
          subst h
          exact .word F hrow hno (by rw [hg]) (by rw [hg]) (by rw [hg]) (by rw [hg]) rfl (by rw [hg])
    | false =>
      rw [hD] at h
      simp only [Bool.cond_false] at h
      revert h
      generalize (F &&& (F >>> 1)).log2 = i
      cases hc : (Nat.beq (F >>> (i + 2) &&& (F >>> (i + 1))) 0 && (F.testBit i && F.testBit (i + 1))) with
      | false => simp
      | true =>
        simp only [Bool.cond_true, Option.some.injEq]
        intro h; subst h
        simp only [Bool.and_eq_true] at hc
        exact .zone F hrow hc.2.1 hc.2.2 (fun k hk => no11 (i := i + 1) (Nat.eq_of_beq_eq_true hc.1) k hk) rfl rfl rfl rfl rfl

/-- **A sweep on numbers is the sweep on words.** -/
theorem Swp.sound {w n t m : Nat} {r : Sw} (h : Swp w n t m r) (W0 ext : List Bool) :
    rswL false W0 ((sx true (up w n)).reverse ++ (up t m ++ ext)) = (up r.W r.nW ++ W0, true, some (up r.t r.m ++ ext)) ∧
    par true (up w n) = r.a := by
  cases h with
  | zone F row h0 h1 hno hW hn hc ht hm =>
    exact ⟨by rw [row.zone h0 h1 hno, hW, hn, ht, hm], row.A.2⟩
  | word F row hno hg hW hn hc hi ht =>
    exact ⟨by rw [row.word hno hg, hW, hn, ht], row.A.2⟩

theorem Swp.bound {w n t m : Nat} {r : Sw} (h : Swp w n t m r) : r.W < 2 ^ r.nW := by
  cases h with
  | zone F row h0 h1 hno hW hn hc ht hm =>
    rw [hW, hn]
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    rw [Nat.testBit_shiftRight]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le row.lt (Nat.pow_le_pow_right (by omega) (by omega)))
  | word F row hno hg hW hn hc hi ht =>
    have hgl : (go m (F.testBit 0) 0 0 t).g < 2 ^ (go m (F.testBit 0) 0 0 t).c := (go_ok m _ 0 0 t [] [] (by simp)).1
    rw [hW, hn]
    apply Nat.xor_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_left row.lt (Nat.two_pow_pos _)
    · exact Nat.lt_of_lt_of_le hgl (Nat.pow_le_pow_right (by omega) (by omega))

end H75625
