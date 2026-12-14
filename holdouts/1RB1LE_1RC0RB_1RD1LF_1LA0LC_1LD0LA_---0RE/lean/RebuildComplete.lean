import ReadWalk

/-!
# The rebuild map, proved for every rebuild whose walk stays below the top of the counter

A macro state is the clean configuration `mcfg a b N n` at a moment V = 0: the up-counter `N` (bit list, least
significant first, no sentinel), the gap `0`, the header `0110101 a 1 b 1`, `n` digits `11` of the down-counter and
the end mark `1`.  From it the machine reaches the next such moment:

* `a = 0` (copy): the header `0110101 1 1 b 1`, `n + 1` digits, the up-counter `N + 2^(n+1)`
  (st_copy0/1: `N + 1` in the junction form and V = 2^(n+1) - 1; then the ticks, JunctionPhase.lean);
* `a = 1` (eat): st_eat1/0 write the K1-configuration, the walk `rd` reads the low digits of N (ReadWalk.lean) and
  ends in the junction form; the ticks then run V down to 0.

`mac` computes the result (header, digits of V, and the value of the new up-counter as `X - M`), and
`rebuild_complete` proves that the machine reaches it, whenever `N` has at most `n + 1` digits and (eat) the walk
leaves at least three digits of N unread.  py/rd14.py runs the same definitions and compares them with the closed
form of py/closed.py.
-/

namespace H14216

open TM

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

local notation "rf" => List.replicate

/-- `1^k 0 T ↦ (k, T)`. -/
def p0 : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: T => some (0, T)
  | true :: T => (p0 T).map (fun p => (p.1 + 1, p.2))

theorem p0_spec : ∀ (N : List Bool) (k : Nat) (T : List Bool), p0 N = some (k, T) → N = rf k true ++ false :: T
  | [], k, T, h => by simp [p0] at h
  | false :: N, k, T, h => by
    simp only [p0, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | true :: N, k, T, h => by
    cases h1 : p0 N with
    | none => simp [p0, h1] at h
    | some p =>
      obtain ⟨k', T'⟩ := p
      simp only [p0, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [p0_spec N k' T' h1]
      rfl

/-- The header `0110101 a 1 b 1`. -/
def hdrAB : Bool → Bool → List Bool
  | false, false => hdr0
  | false, true => hdr1
  | true, false => hdr2
  | true, true => hdr3

/-- The clean configuration of the macro state `(a, b, n, N)`. -/
def mcfg (a b : Bool) (N : List Bool) (n : Nat) : Config := tcfg (hdrAB a b) N (rf n false) blank (cons true blank)

/-- The result of an eat rebuild whose walk ends in `r`, from `n` digits of V. -/
def eatRes (n : Nat) (r : RdRes) : Option (List Bool × Nat × Nat × Nat) :=
  if 3 ≤ r.T.length then some (r.H, n + r.P, val (r.A ++ true :: r.T) + 2 ^ r.P * (2 ^ n - 1) + r.C, r.M) else none

/-- One rebuild: `(H', n', X, M)`, the next macro state having the header `H'`, `n'` digits of V and the up-counter
`X - M`; `none` where this file does not prove the rebuild (copy of an all-ones counter, a walk reaching the top). -/
def mac : Bool → Bool → Nat → List Bool → Option (List Bool × Nat × Nat × Nat)
  | false, false, n, N => (p0 N).map fun _ => (hdr2, n + 1, val N + 2 ^ (n + 1), 0)
  | false, true, n, N => (pj N).map fun _ => (hdr3, n + 1, val N + 2 ^ (n + 1), 0)
  | true, true, n, N => (rd (N.length + 1) false [] N).bind (eatRes n)
  | true, false, n, N => (p0 N).bind fun p => (rd (N.length + 1) false (rf (p.1 + 1) false) p.2).bind (eatRes n)

theorem val_cons_true_of (A T : List Bool) : val (A ++ true :: T) < 2 ^ (A.length + 1 + T.length) := by
  have := val_lt (A ++ true :: T)
  simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- From the junction form at the end of a reading or a copy start, the ticks run V down to 0. -/
theorem finish (H : List Bool) (hH : IsHdr H) (A T v : List Bool) (m : Nat)
    (h1 : A.length + 1 + T.length ≤ m) (hv : 2 ^ m ≤ val v + 1) (hl : m ≤ v.length) :
    ∃ u, Reach (tcfg H A v (Jt T) (cons true blank)) (tcfg H u (rf v.length false) blank (cons true blank)) ∧
      u.length = v.length + 1 ∧ val u = val (A ++ true :: T) + val v := by
  have hX := val_cons_true_of A T
  have hvl := val_lt v
  have e1 : 2 ^ (A.length + 1 + T.length) ≤ 2 ^ m := pow_mono_le h1
  have e2 : 2 ^ m ≤ 2 ^ v.length := pow_mono_le hl
  have e3 : 2 ^ (v.length + 1) = 2 * 2 ^ v.length := by rw [Nat.pow_succ]; omega
  have hpos : 1 ≤ val (A ++ true :: T) := by
    rw [val_append]; simp [val]
    have := Nat.two_pow_pos A.length
    have : 2 ^ A.length ≤ 2 ^ A.length * (1 + 2 * val T) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact jphase H hH (cons true blank) (v.length + 1) T.length A T v (Nat.le_refl _) (by omega) (by omega) (by omega)

theorem val_rf_true' (n : Nat) : val (rf n true) = 2 ^ n - 1 := by
  have := val_rf_true n
  omega

theorem val_flip (k : Nat) (T : List Bool) : val (rf k false ++ true :: T) = val (rf k true ++ false :: T) + 1 := by
  rw [val_append, val_append, val_rf_false, val_rf_true']
  simp only [val, ite_true, ite_false, Bool.false_eq_true, List.length_replicate, Nat.zero_add]
  have := Nat.two_pow_pos k
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The eat rebuild after its start: the walk, then the ticks. -/
theorem eat_finish (A T : List Bool) (n m : Nat) (r : RdRes) (hr : rd m false A T = some r)
    (hn : A.length + T.length ≤ n + 1) (hT : 3 ≤ r.T.length) :
    ∃ u, Reach (tcfg hdr0 A (rf n true) (cons true (encU T blank)) (cons true blank))
        (tcfg r.H u (rf (n + r.P) false) blank (cons true blank)) ∧
      u.length = n + r.P + 1 ∧ val u + r.M = val (r.A ++ true :: r.T) + 2 ^ r.P * (2 ^ n - 1) + r.C := by
  have hl := rd_len _ _ _ _ _ hr
  obtain ⟨hs1, hH⟩ := rd_shape _ _ _ _ _ hr
  have hvn := val_rf_true' n
  have hn1 : 1 ≤ n := by omega
  have hp1 : 2 ^ (n - 1) * 2 = 2 ^ n := by rw [← Nat.pow_succ]; congr 1; omega
  have hb : 2 ^ (A.length + (T.length - r.T.length) + 1) ≤ val (rf n true) := by
    have := pow_mono_le (show A.length + (T.length - r.T.length) + 1 ≤ n - 1 by omega)
    omega
  obtain ⟨v', e1, hl', hv', hg'⟩ := rd_reach m false A T (rf n true) (cons true blank) r hr hb
  have hP : 2 ^ n ≤ val v' + 1 := by omega
  obtain ⟨u, e2, hu1, hu2⟩ := finish r.H hH r.A r.T v' n (by omega) hP (by simp at hl'; omega)
  refine ⟨u, e1.trans ?_, ?_, ?_⟩
  · rw [hl'] at e2; simpa using e2
  · simp at hl'; omega
  · rw [hvn] at hv'; omega

/-- **The rebuild map.** From the macro state `(a, b, n, N)` with `N.length ≤ n + 1`, wherever `mac` is defined,
the machine reaches the next clean configuration at V = 0, with the header, digits and up-counter that `mac`
gives. -/
theorem rebuild_complete (a b : Bool) (n : Nat) (N : List Bool) (H' : List Bool) (n' X M : Nat)
    (hm : mac a b n N = some (H', n', X, M)) (hN : N.length ≤ n + 1) :
    ∃ u, Reach (mcfg a b N n) (tcfg H' u (rf n' false) blank (cons true blank)) ∧
      u.length = n' + 1 ∧ val u + M = X := by
  cases a <;> cases b
  · -- copy, b = 0
    cases h0 : p0 N with
    | none => simp [mac, h0] at hm
    | some p =>
      obtain ⟨k, T⟩ := p
      simp only [mac, h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      have hN' := p0_spec N k T h0
      subst hN'
      have e1 := st_copy0_w k T n
      have hv : val (rf n true ++ [true]) = 2 ^ (n + 1) - 1 := by
        rw [val_append, val_rf_true']; simp [val]; rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
      obtain ⟨u, e2, hu1, hu2⟩ := finish hdr2 (Or.inr (Or.inr (Or.inl rfl))) (rf k false) T (rf n true ++ [true])
        (n + 1) (by simp at hN ⊢; omega) (by omega) (by simp)
      refine ⟨u, e1.trans ?_, by simp at hu1; omega, ?_⟩
      · simpa using e2
      · rw [hu2, hv]
        have hX := val_flip k T
        have := Nat.two_pow_pos (n + 1)
        omega
  · -- copy, b = 1
    cases h0 : pj N with
    | none => simp [mac, h0] at hm
    | some p =>
      obtain ⟨k, z, T⟩ := p
      simp only [mac, h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      have hN' := pj_spec N k z T h0
      subst hN'
      have e1 := st_copy1_w k z T n
      have hv : val (rf n true ++ [true]) = 2 ^ (n + 1) - 1 := by
        rw [val_append, val_rf_true']; simp [val]; rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
      obtain ⟨u, e2, hu1, hu2⟩ := finish hdr3 (Or.inr (Or.inr (Or.inr rfl))) (rf k false ++ true :: rf z false) T
        (rf n true ++ [true]) (n + 1) (by simp at hN ⊢; omega) (by omega) (by simp)
      refine ⟨u, e1.trans ?_, by simp at hu1; omega, ?_⟩
      · simpa using e2
      · rw [hu2, hv]
        have hX : val ((rf k false ++ true :: rf z false) ++ true :: T) =
            val (rf k true ++ false :: rf z false ++ true :: T) + 1 := by
          simp only [List.append_assoc, List.cons_append]
          exact val_flip k (rf z false ++ true :: T)
        have := Nat.two_pow_pos (n + 1)
        omega
  · -- eat, b = 0
    cases h0 : p0 N with
    | none => simp [mac, h0] at hm
    | some p =>
      obtain ⟨k, T⟩ := p
      have hN' := p0_spec N k T h0
      cases hr : rd (N.length + 1) false (rf (k + 1) false) T with
      | none => simp [mac, h0, hr] at hm
      | some r =>
        simp only [mac, h0, hr, Option.bind_some, eatRes] at hm
        split at hm
        · rename_i hT
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
          subst hN'
          obtain ⟨u, e2, hu1, hu2⟩ := eat_finish (rf (k + 1) false) T n _ r hr (by simp at hN ⊢; omega) hT
          exact ⟨u, (st_eat0_w k T n).trans e2, hu1, hu2⟩
        · simp at hm
  · -- eat, b = 1
    cases hr : rd (N.length + 1) false [] N with
    | none => simp [mac, hr] at hm
    | some r =>
      simp only [mac, hr, Option.bind_some, eatRes] at hm
      split at hm
      · rename_i hT
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        obtain ⟨u, e2, hu1, hu2⟩ := eat_finish [] N n _ r hr (by simp; omega) hT
        exact ⟨u, (st_eat1_w N n).trans e2, hu1, hu2⟩
      · simp at hm

end H14216
