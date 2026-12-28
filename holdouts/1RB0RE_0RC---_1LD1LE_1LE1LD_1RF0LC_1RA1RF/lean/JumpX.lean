import FoldT

/-!
# Thousands of bounces at once, inside a crossing

In a crossing the far part `O` is read from the near end outwards: every even bounce divides it by `1 + z²`, every odd
bounce takes its first letter away.  What happens near the head depends only on the letters near the head, so the bounces
are run with a short piece of `O`, and the rest follows from one equation (`OkX`).  The prefix is one more letter of `O`.
-/

namespace H75625

open TM Shift

/-- The numbers agree below `L`. -/
def Cg (L x y : Nat) : Prop := ∀ i, i < L → x.testBit i = y.testBit i

theorem Cg.symm {L x y : Nat} (h : Cg L x y) : Cg L y x := fun i hi => (h i hi).symm
theorem Cg.trans {L x y z : Nat} (h : Cg L x y) (h' : Cg L y z) : Cg L x z := fun i hi => (h i hi).trans (h' i hi)
theorem Cg.xor {L x y u v : Nat} (h : Cg L x y) (h' : Cg L u v) : Cg L (x ^^^ u) (y ^^^ v) := by
  intro i hi; rw [Nat.testBit_xor, Nat.testBit_xor, h i hi, h' i hi]
theorem Cg.shl {L x y : Nat} (h : Cg L x y) (k : Nat) : Cg (L + k) (x <<< k) (y <<< k) := by
  intro i hi; rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h1 : i ≥ k
  · rw [h (i - k) (by omega)]
  · simp [h1]
theorem Cg.mono {L L' x y : Nat} (h : Cg L x y) (hl : L' ≤ L) : Cg L' x y := fun i hi => h i (by omega)
theorem Cg.U {L x y : Nat} (h : Cg L x y) (t : Nat) : Cg L (U t x) (U t y) := h.xor ((h.shl t).mono (by omega))
theorem Cg.Si {L x y : Nat} (h : Cg L x y) (j : Nat) : Cg L (Si j x) (Si j y) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.U 2

theorem Cg.of_U {L t x y : Nat} (ht : 0 < t) (h : Cg L (Shift.U t x) (Shift.U t y)) : Cg L x y := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have := h i hi
    simp only [Shift.U, Nat.testBit_xor, Nat.testBit_shiftLeft] at this
    by_cases h2 : i ≥ t
    · rw [ih (i - t) (by omega) (by omega)] at this
      revert this
      cases x.testBit i <;> cases y.testBit i <;> cases (decide (i ≥ t) && y.testBit (i - t)) <;> simp
    · simpa [h2] using this

theorem Cg.of_Si {L x y : Nat} (j : Nat) (h : Cg L (Shift.Si j x) (Shift.Si j y)) : Cg L x y := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (Cg.of_U (by omega) h)

/-- Dividing by `1 + z²` below `L` is always possible. -/
theorem ex_div (L x : Nat) : ∃ y, Cg L (Shift.U 2 y) x := by
  refine ⟨Shift.Si (2 ^ L - 1) x, ?_⟩
  have h : Shift.U 2 (Shift.Si (2 ^ L - 1) x) = Shift.Si (2 ^ L) x := by
    show Shift.Si (2 ^ L - 1 + 1) x = _
    rw [Nat.sub_add_cancel (Nat.two_pow_pos L)]
  rw [h, Si_pow]
  intro i hi
  have : i < 2 ^ (L + 1) := Nat.lt_of_lt_of_le (Nat.lt_trans hi Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
  simp [Shift.U, Nat.testBit_xor, Nat.testBit_shiftLeft, show ¬ 2 ^ (L + 1) ≤ i by omega]

/-! ## The far part in 4-cell letters -/

theorem par_dbl' (v : List Bool) : ∀ q, par q (dbl v) = par q v := by
  induction v with
  | nil => intro q; rfl
  | cons x v ih => intro q; cases x <;> cases q <;> simp [dbl, two, par, ih]

theorem tb2 (x k : Nat) : (x >>> 2).testBit k = x.testBit (k + 2) := by
  rw [Nat.testBit_shiftRight, Nat.add_comm]

theorem up_dbl : ∀ (h x y : Nat) (q : Bool), (∀ i, i ≤ 2 * h → i % 2 = 1 → x.testBit i = false) →
    (∀ i, i ≤ 2 * h → i % 2 = 1 → y.testBit i = false) →
    (∀ i, i ≤ 2 * h → i % 2 = 0 → y.testBit i = bne (if i = 0 then q else y.testBit (i - 2)) (x.testBit i)) →
    ∃ v, up x (2 * h) = dbl v ∧ up y (2 * h) = dbl (sx q v) ∧ y.testBit (2 * h) = bne (par q v) (x.testBit (2 * h)) := by
  intro h
  induction h with
  | zero => intro x y q _ _ h3; exact ⟨[], rfl, rfl, by have := h3 0 (by omega) rfl; rw [ite_eq_left rfl] at this; exact this⟩
  | succ h ih =>
    intro x y q h1 h2 h3
    have h0 : y.testBit 0 = bne q (x.testBit 0) := by simpa using h3 0 (by omega) rfl
    obtain ⟨v, e1, e2, e3⟩ := ih (x >>> 2) (y >>> 2) (bne q (x.testBit 0)) (fun i hi ho => by rw [tb2]; exact h1 _ (by omega) (by omega))
      (fun i hi ho => by rw [tb2]; exact h2 _ (by omega) (by omega)) (by
        intro i hi ho
        rw [tb2, tb2, tb2, h3 (i + 2) (by omega) (by omega), ite_eq_right (by omega)]
        by_cases hi0 : i = 0
        · subst hi0; simp [h0]
        · rw [ite_eq_right hi0, show i + 2 - 2 = i - 2 + 2 by omega])
    refine ⟨x.testBit 0 :: v, ?_, ?_, ?_⟩
    · have hx1 := h1 1 (by omega) rfl
      rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega]
      simp only [up, tb1, hx1, dbl]
      rw [← Nat.shiftRight_add, e1]
      cases x.testBit 0 <;> rfl
    · have hy1 := h2 1 (by omega) rfl
      rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega]
      simp only [up, tb1, hy1, sx, dbl]
      rw [← Nat.shiftRight_add, e2, h0]
      cases (bne q (x.testBit 0)) <;> rfl
    · rw [show 2 * (h + 1) = 2 * h + 2 by omega, ← tb2, ← tb2, e3]; rfl

theorem dbl_length (v : List Bool) : (dbl v).length = 2 * v.length := by
  induction v with
  | nil => rfl
  | cons x v ih => cases x <;> simp [dbl, two, ih] <;> omega

/-! ## States and runs -/

/-- A crossing: near part `N` of `n` letters, far part `O` of `m` letters with the prefix as letter `m`, frozen word. -/
structure X where
  N : Nat
  n : Nat
  O : Nat
  m : Nat
  s : Nat
  l : Nat

/-- All bits up to place `m` lie at even places. -/
def Ev (O m : Nat) : Prop := m % 2 = 0 ∧ ∀ i, i ≤ m → i % 2 = 1 → O.testBit i = false

def st2 (N n O m : Nat) (s : List Bool) (r : Bool) : AS := .T2 (up N n) (up O m) (O.testBit m) s r

def GoodX (x : X) : Prop := x.N < 2 ^ x.n ∧ Ev x.O x.m

/-- What a run of `j` bounces did: `O = C + (1 + z²)^e z^k O'`, and `acc` steps. -/
structure Jx where
  j : Nat
  x : X
  C : Nat
  e : Nat
  k : Nat
  acc : Nat

def OkX (x : X) (o : Jx) : Prop :=
  GoodX x → GoodX o.x ∧ o.x.m + o.k = x.m ∧ o.e ≤ o.j ∧ ∀ O' m', x.m ≤ m' → Ev O' m' → Cg (x.m + 1) O' x.O →
    ∃ P, Ev P (m' - o.k) ∧ Cg (o.x.m + 1) P o.x.O ∧ Cg (m' + 1) O' (o.C ^^^ (Si o.e P) <<< o.k) ∧
      ∀ (ext : List Bool) (r : Bool), Rch (4 * (m' - x.m) * o.e + o.acc) (st2 x.N x.n O' m' (up x.s x.l ++ ext) r)
        (st2 o.x.N o.x.n P (m' - o.k) (up o.x.s o.x.l ++ ext) r)

def idX (x : X) : Jx := ⟨0, x, 0, 0, 0, 0⟩

theorem idX_ok (x : X) : OkX x (idX x) := by
  intro h
  refine ⟨h, rfl, Nat.le_refl 0, fun O' m' h1 h2 h3 => ⟨O', h2, h3, ?_, fun ext r => ⟨0, by simp [idX], rfl⟩⟩⟩
  intro i _; simp [idX, Si]

/-- The first 1 of `O`, looked for at even places. -/
def tz : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | f + 1, i, O => bif O.testBit i then i else tz f (i + 2) O

/-- Dividing by `1 + z²` below `L` by doubling. -/
def ul : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, x => x
  | f + 1, t, L, x => bif Nat.ble L t then x else ul f (t + t) L (low L (x ^^^ (x <<< t)))

/-- One bounce. -/
def stepX (x : X) : Option Jx :=
  let z := tz x.m 0 x.O
  bif Nat.ble (z + 1) x.m && (Nat.beq (low z x.O) 0 && (x.O.testBit z && Nat.beq (z % 2) 0)) then
    match swp x.N (x.n + z) (2 * x.s + 1) (x.l + 1) with
    | none => none
    | some r =>
      let O1 := x.O >>> z
      let m1 := x.m - z
      bif r.a then some ⟨1, ⟨r.W, r.nW, O1 ^^^ 1, m1, r.t, r.m⟩, 1 <<< z, 0, z, 0⟩
      else
        let P := ul 64 2 (m1 + 1) O1
        bif Nat.beq (low (m1 + 1) (U 2 P ^^^ O1)) 0 then
          some ⟨1, ⟨r.W, r.nW + 1, P, m1, r.t, r.m⟩, 0, 1, z, 4 * m1 - 2⟩
        else none
  else none

theorem low_zero {L x : Nat} (h : Nat.beq (low L x) 0 = true) (i : Nat) (hi : i < L) : x.testBit i = false := by
  have := congrArg (fun y => y.testBit i) (Nat.eq_of_beq_eq_true h)
  simpa [low_bit, hi] using this

theorem up_rep {N n : Nat} (h : N < 2 ^ n) (z : Nat) : up N (n + z) = up N n ++ List.replicate z false := by
  rw [up_add]
  congr 1
  have : N >>> n = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h
  rw [this]
  clear this
  induction z with
  | zero => rfl
  | succ z ih => simp [up, List.replicate_succ, ih]

theorem up_rep0 {O z m : Nat} (h : ∀ i, i < z → O.testBit i = false) (hz : z ≤ m) :
    up O m = List.replicate z false ++ up (O >>> z) (m - z) := by
  obtain ⟨b, hb⟩ : ∃ b, m = z + b := ⟨m - z, by omega⟩
  subst hb
  rw [up_add, Nat.add_sub_cancel_left]
  congr 1
  rw [up_congr z O 0 (fun k hk => by rw [h k hk]; simp)]
  clear h
  induction z with
  | zero => rfl
  | succ z ih => simp [up, List.replicate_succ, ih]

theorem cfg_shifts (z : Nat) : ∀ (N O : List Bool) (p : Bool) (s : List Bool) (r : Bool),
    cfg (.T2 N (List.replicate z false ++ O) p s r) = cfg (.T2 (N ++ List.replicate z false) O p s r) := by
  induction z with
  | zero => intro N O p s r; simp
  | succ z ih =>
    intro N O p s r
    rw [List.replicate_succ, List.cons_append, cfg_shift, ih]
    simp

/-- A far part whose first letter is 1, and the same divided by `1 + z²`, as words. -/
theorem even_words {O P m : Nat} (hm : 0 < m) (hO : Ev O m) (h1 : O.testBit 0 = true) (hP : Cg (m + 1) (U 2 P) O) :
    Ev P m ∧ ∃ ws, up O m = true :: false :: dbl ws ∧ up P m = dbl (true :: sx true ws) ∧ 2 * ws.length + 2 = m ∧
      bne (O.testBit m) (par false (true :: false :: dbl ws)) = P.testBit m := by
  have hb : ∀ i, i ≤ m → P.testBit i = bne (if i < 2 then false else P.testBit (i - 2)) (O.testBit i) := by
    intro i hi
    have := hP i (by omega)
    simp only [U, Nat.testBit_xor, Nat.testBit_shiftLeft] at this
    rw [← this]
    by_cases h2 : i < 2
    · simp [h2, show ¬ 2 ≤ i by omega]
    · simp [h2, show 2 ≤ i by omega]
      cases P.testBit i <;> cases P.testBit (i - 2) <;> rfl
  have hodd : ∀ i, i ≤ m → i % 2 = 1 → P.testBit i = false := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi ho
      rw [hb i hi, hO.2 i hi ho]
      by_cases h2 : i < 2
      · simp [h2]
      · simp [h2, ih (i - 2) (by omega) (by omega) (by omega)]
  refine ⟨⟨hO.1, hodd⟩, ?_⟩
  obtain ⟨h', hh⟩ : ∃ h', m = 2 * (h' + 1) := ⟨m / 2 - 1, by have := hO.1; omega⟩
  subst hh
  obtain ⟨v, e1, e2, e3⟩ := up_dbl (h' + 1) O P false hO.2 hodd (by
    intro i hi he
    rw [hb i hi]
    by_cases h2 : i = 0
    · simp [h2]
    · rw [ite_eq_right h2, ite_eq_right (by omega)])
  have hv : ∃ ws, v = true :: ws := by
    cases v with
    | nil => have := congrArg List.length e1; simp [up_length, dbl] at this
    | cons y ws =>
      refine ⟨ws, ?_⟩
      have : (up O (2 * (h' + 1))).head? = (dbl (y :: ws)).head? := by rw [e1]
      rw [show 2 * (h' + 1) = 2 * h' + 1 + 1 by omega] at this
      cases y <;> simp [up, dbl, two, h1] at this ⊢
  obtain ⟨ws, hv⟩ := hv
  subst hv
  have hl : ws.length = h' := by
    have := congrArg List.length e1
    rw [up_length, dbl_length, List.length_cons] at this; omega
  refine ⟨ws, e1, e2, by omega, ?_⟩
  rw [e3]
  have : par false (true :: false :: dbl ws) = par false (true :: ws) := par_dbl' (true :: ws) false
  rw [this]; cases O.testBit (2 * (h' + 1)) <;> cases par false (true :: ws) <;> rfl

/-- An even bounce on such a far part: it is divided by `1 + z²`, the prefix with it. -/
theorem even_far {N n O P m : Nat} {W r' : List Bool} {s : List Bool} {r : Bool} (hm : 0 < m) (hO : Ev O m) (h1 : O.testBit 0 = true)
    (hP : Cg (m + 1) (U 2 P) O) (hq : par true (up N n) = false)
    (h : rswL false [] ((sx true (up N n)).reverse ++ true :: s) = (W, true, some r')) :
    Ev P m ∧ Rch (4 * m - 2) (st2 N n O m s r) (.T2 (W ++ [false]) (up P m) (P.testBit m) r' r) := by
  obtain ⟨hE, ws, e4, e5, hl, e6⟩ := even_words hm hO h1 hP
  refine ⟨hE, ?_⟩
  have key := turn2_even' (N := up N n) (O := false :: dbl ws) (p := O.testBit m) (r := r) hq (far_even ws) h
  rw [e6, ← e4, ← e5] at key
  obtain ⟨k, hk, hs⟩ := key
  refine ⟨k, ?_, ?_⟩
  · simp only [List.length_cons, dbl_length, up_length] at hk
    omega
  · unfold st2; rw [hs, cfg_shift]

theorem stepX_ok {x : X} {o : Jx} (h : stepX x = some o) : OkX x o := by
  intro hg
  obtain ⟨hN, hm2, hE⟩ := hg
  simp only [stepX] at h
  generalize tz x.m 0 x.O = z at h
  cases c1 : (Nat.ble (z + 1) x.m && (Nat.beq (low z x.O) 0 && (x.O.testBit z && Nat.beq (z % 2) 0))) with
  | false => rw [c1] at h; simp at h
  | true =>
  rw [c1, Bool.cond_true] at h
  simp only [Bool.and_eq_true] at c1
  have hz := Nat.le_of_ble_eq_true c1.1
  have hz0 := low_zero c1.2.1
  have hz1 := c1.2.2.1
  have hz2 : z % 2 = 0 := Nat.eq_of_beq_eq_true c1.2.2.2
  cases hs : swp x.N (x.n + z) (2 * x.s + 1) (x.l + 1) with
  | none => rw [hs] at h; simp at h
  | some r =>
  rw [hs] at h
  simp only at h
  obtain ⟨hS, _⟩ := swp_ok hs
  have hW := hS.bound
  -- for every longer far part
  have start : ∀ O' m', x.m ≤ m' → Ev O' m' → Cg (x.m + 1) O' x.O → ∀ (s : List Bool) (b : Bool),
      cfg (st2 x.N x.n O' m' s b) = cfg (st2 x.N (x.n + z) (O' >>> z) (m' - z) s b) ∧ Ev (O' >>> z) (m' - z) ∧
      (O' >>> z).testBit 0 = true ∧ Cg (x.m - z + 1) (O' >>> z) (x.O >>> z) := by
    intro O' m' h1 h2 h3 s b
    refine ⟨?_, ⟨by have := h2.1; omega, ?_⟩, ?_, ?_⟩
    · unfold st2
      rw [up_rep0 (O := O') (z := z) (fun i hi => by rw [h3 i (by omega)]; exact hz0 i hi) (by omega), cfg_shifts, ← up_rep hN,
        Nat.testBit_shiftRight, show z + (m' - z) = m' by omega]
    · intro i hi ho; rw [Nat.testBit_shiftRight]; exact h2.2 _ (by omega) (by omega)
    · rw [Nat.testBit_shiftRight, Nat.add_zero, h3 _ (by omega)]; exact hz1
    · intro i hi; rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]; exact h3 _ (by omega)
  cases ha : r.a with
  | true =>
    rw [ha, Bool.cond_true] at h
    simp only [Option.some.injEq] at h
    subst h
    have flip : ∀ (Q i : Nat), Q.testBit 0 = true → (Q ^^^ 1).testBit i = (decide (i ≠ 0) && Q.testBit i) := by
      intro Q i hQ
      rw [Nat.testBit_xor]
      cases i with
      | zero => rw [hQ]; rfl
      | succ i => rw [Nat.testBit_succ (x := 1)]; simp
    have evf : ∀ (Q m : Nat), Q.testBit 0 = true → Ev Q m → Ev (Q ^^^ 1) m := by
      intro Q m hQ h1
      refine ⟨h1.1, fun i hi ho => ?_⟩
      rw [flip Q i hQ, h1.2 i hi ho]; simp
    obtain ⟨_, g1, g2, _⟩ := start x.O x.m (Nat.le_refl _) ⟨hm2, hE⟩ (fun _ _ => rfl) [] false
    refine ⟨⟨hW, evf _ _ g2 g1⟩, by show x.m - z + z = x.m; omega, Nat.zero_le _, ?_⟩
    intro O' m' h1 h2 h3
    obtain ⟨_, f1, f2, f3⟩ := start O' m' h1 h2 h3 [] false
    refine ⟨(O' >>> z) ^^^ 1, evf _ _ f2 f1, f3.xor (fun _ _ => rfl), ?_, ?_⟩
    · intro i hi
      show O'.testBit i = ((1 <<< z) ^^^ (((O' >>> z) ^^^ 1) <<< z)).testBit i
      rw [shl_xor, shr_shl (fun k hk => by rw [h3 k (by omega)]; exact hz0 k hk), Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro ext b
      obtain ⟨g, _, _, _⟩ := start O' m' h1 h2 h3 (up x.s x.l ++ ext) b
      have hsw := hS.sound [] ext
      rw [up_cons, List.cons_append, List.append_nil] at hsw
      obtain ⟨u, hu⟩ : ∃ u, m' - z = u + 1 := ⟨m' - z - 1, by omega⟩
      have key := turn2_odd' (N := up x.N (x.n + z)) (O := up (O' >>> z >>> 1) u) (p := (O' >>> z).testBit (m' - z)) (r := b)
        (by rw [hsw.2, ha]) hsw.1
      have e1 : true :: up (O' >>> z >>> 1) u = up (O' >>> z) (m' - z) := by rw [hu]; simp only [up, f2]
      have e2 : false :: up (O' >>> z >>> 1) u = up ((O' >>> z) ^^^ 1) (m' - z) := by
        rw [hu]; simp only [up]
        congr 1
        · rw [flip _ _ f2]; rfl
        · apply up_congr; intro k _
          rw [tb1, tb1, flip _ _ f2]; simp
      have e3 : (O' >>> z).testBit (m' - z) = ((O' >>> z) ^^^ 1).testBit (m' - z) := by
        rw [flip _ _ f2]; simp [show m' - z ≠ 0 by omega]
      rw [e1, e2] at key
      obtain ⟨k, _, hk⟩ := key
      refine ⟨k, by simp, ?_⟩
      rw [g]
      unfold st2
      rw [hk, e3]
  | false =>
    rw [ha, Bool.cond_false] at h
    revert h
    generalize ul 64 2 (x.m - z + 1) (x.O >>> z) = P
    cases c2 : Nat.beq (low (x.m - z + 1) (U 2 P ^^^ (x.O >>> z))) 0 with
    | false => simp
    | true =>
    simp only [Bool.cond_true, Option.some.injEq]
    intro h; subst h
    have hP : Cg (x.m - z + 1) (U 2 P) (x.O >>> z) := by
      intro i hi
      have := low_zero c2 i hi
      rw [Nat.testBit_xor] at this
      revert this; cases (U 2 P).testBit i <;> cases (x.O >>> z).testBit i <;> simp
    have hsw0 := hS.sound [] []
    rw [up_cons, List.cons_append, List.append_nil] at hsw0
    obtain ⟨_, g1, g2, _⟩ := start x.O x.m (Nat.le_refl _) ⟨hm2, hE⟩ (fun _ _ => rfl) [] false
    refine ⟨⟨Nat.lt_of_lt_of_le hW (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)),
      (even_far (N := x.N) (n := x.n + z) (r := false) (by omega) g1 g2 hP (by rw [hsw0.2, ha]) hsw0.1).1⟩, by show x.m - z + z = x.m; omega, Nat.le_refl _, ?_⟩
    intro O' m' h1 h2 h3
    obtain ⟨_, f1, f2, f3⟩ := start O' m' h1 h2 h3 [] false
    obtain ⟨Q, hQ⟩ := ex_div (m' - z + 1) (O' >>> z)
    have ef := fun (ext : List Bool) (b : Bool) => even_far (N := x.N) (n := x.n + z) (s := up x.s x.l ++ ext) (r := b) (W := up r.W r.nW)
      (r' := up r.t r.m ++ ext) (show 0 < m' - z by omega) f1 f2 hQ (by rw [hsw0.2, ha]) (by
        have hsw := hS.sound [] ext
        rw [up_cons, List.cons_append, List.append_nil] at hsw
        exact hsw.1)
    refine ⟨Q, (ef [] false).1, ?_, ?_, ?_⟩
    · exact Cg.of_U (t := 2) (by omega) ((hQ.mono (show x.m - z + 1 ≤ m' - z + 1 by omega)).trans (f3.trans hP.symm))
    · intro i hi
      show O'.testBit i = (0 ^^^ ((U 2 Q) <<< z)).testBit i
      rw [Nat.zero_xor, Nat.testBit_shiftLeft]
      by_cases hiz : i ≥ z
      · rw [hQ (i - z) (by omega), Nat.testBit_shiftRight, show z + (i - z) = i by omega]; simp [hiz]
      · rw [h3 i (by omega), hz0 i (by omega)]; simp [hiz]
    · intro ext b
      obtain ⟨g, _, _, _⟩ := start O' m' h1 h2 h3 (up x.s x.l ++ ext) b
      obtain ⟨k, hk, hs'⟩ := (ef ext b).2
      refine ⟨k, ?_, ?_⟩
      · show 4 * (m' - x.m) * 1 + (4 * (x.m - z) - 2) ≤ k
        omega
      · rw [g, hs']
        show _ = some (cfg (st2 r.W (r.nW + 1) Q (m' - z) _ b))
        unfold st2
        rw [up_top hW]

def compX (o1 o2 : Jx) : Jx :=
  ⟨o1.j + o2.j, o2.x, o1.C ^^^ (Sk o1.e o2.C) <<< o1.k, o1.e + o2.e, o1.k + o2.k, o1.acc + o2.acc⟩

theorem compX_ok {x : X} {o1 o2 : Jx} (h1 : OkX x o1) (h2 : OkX o1.x o2) (hj : o1.j < 2 ^ 64) : OkX x (compX o1 o2) := by
  intro hg
  obtain ⟨g1, a1, a2, a3⟩ := h1 hg
  obtain ⟨g2, b1, b2, b3⟩ := h2 g1
  refine ⟨g2, by show o2.x.m + (o1.k + o2.k) = x.m; omega, by show o1.e + o2.e ≤ o1.j + o2.j; omega, ?_⟩
  intro O' m' c1 c2 c3
  obtain ⟨P, d1, d2, d3, d4⟩ := a3 O' m' c1 c2 c3
  obtain ⟨Q, e1, e2, e3, e4⟩ := b3 P (m' - o1.k) (by omega) d1 d2
  have hk : m' - (o1.k + o2.k) = m' - o1.k - o2.k := by omega
  refine ⟨Q, ?_, e2, ?_, ?_⟩
  · show Ev Q (m' - (o1.k + o2.k)); rw [hk]; exact e1
  · show Cg (m' + 1) O' ((o1.C ^^^ (Sk o1.e o2.C) <<< o1.k) ^^^ (Si (o1.e + o2.e) Q) <<< (o1.k + o2.k))
    have f1 := (e3.Si o1.e).shl o1.k
    rw [Si_xor, Si_shl, ← Si_add, shl_xor, shl_shl, Nat.add_comm o2.k] at f1
    rw [Sk_eq (by omega), Nat.xor_assoc]
    exact d3.trans (Cg.xor (fun _ _ => rfl) (f1.mono (by omega)))
  · intro ext r
    obtain ⟨n, hn, hs⟩ := (d4 ext r).seq (e4 ext r)
    refine ⟨n, ?_, ?_⟩
    · show 4 * (m' - x.m) * (o1.e + o2.e) + (o1.acc + o2.acc) ≤ n
      rw [show m' - o1.k - o1.x.m = m' - x.m by omega] at hn
      rw [Nat.mul_add]; omega
    · show _ = some (cfg (st2 o2.x.N o2.x.n Q (m' - (o1.k + o2.k)) _ r)); rw [hk]; exact hs

/-- Up to `2^k` bounces at once. -/
def blkX (k : Nat) (run : X → Jx) (x : X) : Option Jx :=
  let J := 2 ^ k
  let w := 6 * J
  bif Nat.ble (2 * w) x.m && (Nat.ble 1 k && Nat.ble k 60) then
    let cs := bif Nat.ble x.l (8 * J) then x.l else 8 * J
    let o := run ⟨x.N, x.n, low (w + 1) x.O, w, low cs x.s, cs⟩
    bif Nat.ble 1 o.j && Nat.ble o.e J then
      let m' := x.m - o.k
      let Y := Sk (J - o.e) ((x.O ^^^ o.C) >>> o.k)
      let P := low (m' + 1) (ul 64 (2 * J) (m' + 1) (low (m' + 1) Y))
      bif Nat.beq (low (m' + 1) (U (2 * J) P ^^^ Y)) 0 then
        some ⟨o.j, ⟨o.x.N, o.x.n, P, m', low o.x.l o.x.s ^^^ (x.s >>> cs) <<< o.x.l, o.x.l + (x.l - cs)⟩, o.C, o.e, o.k,
          4 * (x.m - w) * o.e + o.acc⟩
      else none
    else none
  else none

theorem low_cg {L L' x : Nat} (h : L ≤ L') : Cg L (low L' x) x := by
  intro i hi; rw [low_bit]; simp [show i < L' by omega]

theorem cg_low {L x y : Nat} (h : Nat.beq (low L (x ^^^ y)) 0 = true) : Cg L x y := by
  intro i hi
  have := low_zero h i hi
  rw [Nat.testBit_xor] at this
  revert this; cases x.testBit i <;> cases y.testBit i <;> simp

theorem blkX_ok {k : Nat} {run : X → Jx} {x : X} {o : Jx} (hrun : ∀ x', OkX x' (run x')) (h : blkX k run x = some o) :
    OkX x o := by
    intro hg
    obtain ⟨hN, hm2, hE⟩ := hg
    simp only [blkX] at h
    cases c1 : (Nat.ble (2 * (6 * 2 ^ k)) x.m && (Nat.ble 1 k && Nat.ble k 60)) with
    | false => rw [c1] at h; simp at h
    | true =>
    rw [c1, Bool.cond_true] at h
    simp only [Bool.and_eq_true] at c1
    have hw := Nat.le_of_ble_eq_true c1.1
    have hk60 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by have := Nat.le_of_ble_eq_true c1.2.2; omega)
    have hP2 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    rw [hP2] at h
    have hcs : (bif Nat.ble x.l (8 * 2 ^ k) then x.l else 8 * 2 ^ k) ≤ x.l := by
      cases hh : Nat.ble x.l (8 * 2 ^ k) with
      | true => exact Nat.le_refl _
      | false =>
        have : ¬ x.l ≤ 8 * 2 ^ k := fun h' => by rw [Nat.ble_eq_true_of_le h'] at hh; exact absurd hh (by decide)
        simp only [Bool.cond_false]; omega
    generalize (bif Nat.ble x.l (8 * 2 ^ k) then x.l else 8 * 2 ^ k) = cs at h hcs
    have hE0 : Ev (low (6 * 2 ^ k + 1) x.O) (6 * 2 ^ k) := by
      refine ⟨by omega, fun i hi ho => ?_⟩
      rw [low_bit, hE i (by omega) ho]; simp
    have hr := hrun ⟨x.N, x.n, low (6 * 2 ^ k + 1) x.O, 6 * 2 ^ k, low cs x.s, cs⟩ ⟨hN, hE0⟩
    generalize run ⟨x.N, x.n, low (6 * 2 ^ k + 1) x.O, 6 * 2 ^ k, low cs x.s, cs⟩ = o' at h hr
    obtain ⟨⟨gN, gE⟩, r1, r2, r3⟩ := hr
    simp only at r1 r3
    cases c3 : (Nat.ble 1 o'.j && Nat.ble o'.e (2 ^ k)) with
    | false => rw [c3] at h; simp at h
    | true =>
    rw [c3, Bool.cond_true] at h
    simp only [Bool.and_eq_true] at c3
    have he := Nat.le_of_ble_eq_true c3.2
    revert h
    generalize ul 64 (2 ^ (k + 1)) (x.m - o'.k + 1) _ = P0
    cases c4 : Nat.beq (low (x.m - o'.k + 1) (U (2 ^ (k + 1)) (low (x.m - o'.k + 1) P0) ^^^ Sk (2 ^ k - o'.e) ((x.O ^^^ o'.C) >>> o'.k))) 0 with
    | false => simp
    | true =>
    simp only [Bool.cond_true, Option.some.injEq]
    intro h; subst h
    have hP := cg_low c4
    generalize low (x.m - o'.k + 1) P0 = P at hP ⊢
    -- the far part of any longer word is fixed by the equation
    have uniq : ∀ {O' m' Q : Nat}, x.m ≤ m' → Cg (x.m + 1) O' x.O → Cg (m' + 1) O' (o'.C ^^^ (Si o'.e Q) <<< o'.k) →
        Cg (x.m - o'.k + 1) Q P := by
      intro O' m' Q h1 h2 h3
      apply Cg.of_U (t := 2 ^ (k + 1)) (Nat.two_pow_pos _)
      refine Cg.trans ?_ hP.symm
      have h4 : Cg (x.m - o'.k + 1) (Si o'.e Q) ((x.O ^^^ o'.C) >>> o'.k) := by
        intro i hi
        have h5 := h3 (o'.k + i) (by omega)
        rw [h2 _ (by omega), Nat.testBit_xor, Nat.testBit_shiftLeft, show o'.k + i - o'.k = i by omega] at h5
        rw [Nat.testBit_shiftRight, Nat.testBit_xor, h5]
        simp [show o'.k + i ≥ o'.k by omega]
        cases o'.C.testBit (o'.k + i) <;> cases (Si o'.e Q).testBit i <;> rfl
      have h6 := h4.Si (2 ^ k - o'.e)
      rw [← Si_add, show 2 ^ k - o'.e + o'.e = 2 ^ k by omega, Si_pow] at h6
      rw [Sk_eq (by omega)]; exact h6
    have hsub : ∀ {O' m'}, x.m ≤ m' → Cg (x.m + 1) O' x.O → Cg (6 * 2 ^ k + 1) O' (low (6 * 2 ^ k + 1) x.O) :=
      fun h1 h2 => (h2.mono (by omega)).trans (low_cg (Nat.le_refl _)).symm
    obtain ⟨Q0, q1, _, q3, _⟩ := r3 x.O x.m (by omega) ⟨hm2, hE⟩ (hsub (Nat.le_refl _) (fun _ _ => rfl))
    have u0 := uniq (Nat.le_refl _) (fun _ _ => rfl) q3
    refine ⟨⟨gN, q1.1, fun i hi ho => by rw [← u0 i (Nat.lt_succ_of_le hi)]; exact q1.2 i hi ho⟩, by show x.m - o'.k + o'.k = x.m; omega, r2, ?_⟩
    intro O' m' h1 h2 h3
    obtain ⟨Q, s1, s2, s3, s4⟩ := r3 O' m' (by omega) h2 (hsub h1 h3)
    refine ⟨Q, s1, uniq h1 h3 s3, s3, ?_⟩
    intro ext r
    have := s4 (up (x.s >>> cs) (x.l - cs) ++ ext) r
    rw [← up_split _ _ _ _ hcs, ← up_low o'.x.s, up_join (low_lt _ _)] at this
    obtain ⟨n, hn, hs⟩ := this
    refine ⟨n, ?_, hs⟩
    show 4 * (m' - x.m) * o'.e + (4 * (x.m - 6 * 2 ^ k) * o'.e + o'.acc) ≤ n
    have e1 : 4 * (m' - 6 * 2 ^ k) * o'.e = 4 * (m' - x.m) * o'.e + 4 * (x.m - 6 * 2 ^ k) * o'.e := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

def lpX (blk : Nat → X → Option Jx) : Nat → Nat → Jx → Jx
  | 0, _, a => a
  | f + 1, rem, a =>
    match blk rem a.x with
    | some o => bif Nat.ble o.j rem && (Nat.ble 1 o.j && Nat.ble (a.j + o.j) (2 ^ 63)) then lpX blk f (rem - o.j) (compX a o) else a
    | none => a

theorem lpX_ok {blk : Nat → X → Option Jx} (hb : ∀ rem x o, blk rem x = some o → OkX x o) (x : X) :
    ∀ (f rem : Nat) (a : Jx), OkX x a → a.j ≤ 2 ^ 63 → OkX x (lpX blk f rem a) := by
  intro f
  induction f with
  | zero => intro rem a h _; exact h
  | succ f ih =>
    intro rem a h hj
    unfold lpX
    cases h1 : blk rem a.x with
    | none => exact h
    | some o =>
      simp only
      cases h2 : (Nat.ble o.j rem && (Nat.ble 1 o.j && Nat.ble (a.j + o.j) (2 ^ 63))) with
      | false => exact h
      | true =>
        simp only [Bool.and_eq_true] at h2
        exact ih _ _ (compX_ok h (hb _ _ _ h1) (by omega)) (Nat.le_of_ble_eq_true h2.2.2)

def runX : List Nat → Nat → X → Option Jx
  | [], rem, x => bif Nat.beq rem 0 then none else stepX x
  | k :: ks, rem, x =>
    bif Nat.ble (2 ^ k) rem && Nat.ble (12 * 2 ^ k) x.m then
      match blkX k (fun x' => lpX (runX ks) (2 ^ k) (2 ^ k) (idX x')) x with
      | some o => some o
      | none => runX ks rem x
    else runX ks rem x

theorem runX_ok : ∀ (ks : List Nat) (rem : Nat) (x : X) (o : Jx), runX ks rem x = some o → OkX x o := by
  intro ks
  induction ks with
  | nil =>
    intro rem x o h
    unfold runX at h
    cases h1 : Nat.beq rem 0 with
    | true => rw [h1] at h; simp at h
    | false => rw [h1] at h; exact stepX_ok h
  | cons k ks ih =>
    intro rem x o h
    unfold runX at h
    cases h1 : (Nat.ble (2 ^ k) rem && Nat.ble (12 * 2 ^ k) x.m) with
    | false => rw [h1] at h; exact ih _ _ _ h
    | true =>
      rw [h1, Bool.cond_true] at h
      cases h2 : blkX k (fun x' => lpX (runX ks) (2 ^ k) (2 ^ k) (idX x')) x with
      | none => rw [h2] at h; exact ih _ _ _ h
      | some o' =>
        rw [h2] at h
        simp only [Option.some.injEq] at h
        subst h
        exact blkX_ok (fun x' => lpX_ok ih x' _ _ _ (idX_ok x') (Nat.zero_le _)) h2

end H75625
