import Arrive
import Sched

/-!
# The block through one epoch (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

At the E→A flip of width `w` the tape right of the window is a base-3 number `v` with `n` digits, `K` more zero
digits, and the end: blank (`k = 0`) or a `k`-word counter at phase `i` with `m` row words (`EdT`).  `blockStep`
computes the same data at the flip of width `w + 1`: the A-mode's `aA w` A-sends, then all `eA w + eE w` E-sends
(the clean-up, if it stops at the pair `2 1` its travel and arrival at the end, then visits to the end), then the
E-mode's `aE w` A-sends, which write the next number into the zero digits.  **`blockStep_sound`**: whenever
`blockStep` gives an answer, the machine goes from the one flip to the next.  Kernel only.
-/

namespace H154101

open TM

/-- The end of the tape: blank, or a k-word counter at phase i with m row words. -/
def EdT (k i m : Nat) : Tape := if k = 0 then blank else app (pk k i) (Rt m)

/-- The data at a flip. -/
structure FS where
  w : Nat
  n : Nat
  v : Nat
  K : Nat
  k : Nat
  i : Nat
  m : Nat
deriving DecidableEq, Repr

def blkOf (s : FS) : Tape := blk (num s.n s.v) (rep s.K zw (EdT s.k s.i s.m))

/-- The E→A flip of width `w` with the block `s`. -/
def Flip (s : FS) : Config := ⟨Lf s.w, app (wins ((oA s.w).at 0)) (blkOf s), .A⟩

abbrev okK (k i : Nat) : Prop := k = 0 ∨ ((k = 3 ∨ k = 4 ∨ k = 5) ∧ i < Lk k)

/-- `r` E-sends at the end behind `Z` zero digits: (zero digits, k, i, m) after. -/
def visE (Z k i m r : Nat) : Nat × Nat × Nat × Nat :=
  if k = 0 then (Z + r, k, i, m) else (Z, k, (i + r % Lk k) % Lk k, m + 2 * (r / Lk k) + sumd k i (r % Lk k))

theorem visE_ok (Z k i m r : Nat) (hk : okK k i) :
    Sends (List.replicate r .E) (rep Z zw (EdT k i m))
      (rep (visE Z k i m r).1 zw (EdT (visE Z k i m r).2.1 (visE Z k i m r).2.2.1 (visE Z k i m r).2.2.2)) := by
  unfold visE
  by_cases h0 : k = 0
  · subst h0; simp only [↓reduceIte, EdT]; exact visits_plain Z r
  · simp only [h0, ↓reduceIte, EdT]
    have hk' : (k = 3 ∨ k = 4 ∨ k = 5) ∧ i < Lk k := hk.resolve_left h0
    have h := visits k hk'.1 Z (r / Lk k) (r % Lk k) i m hk'.2
    rw [Nat.div_add_mod'] at h
    have e : (i + r % Lk k) % Lk k = (i + r % Lk k) % Lk k := rfl
    exact h

theorem visE_okK (Z k i m r : Nat) (hk : okK k i) : okK (visE Z k i m r).2.1 (visE Z k i m r).2.2.1 := by
  unfold visE
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte]; exact Or.inl rfl
  · simp only [h0, ↓reduceIte]
    have hk' := hk.resolve_left h0
    exact Or.inr ⟨hk'.1, Nat.mod_lt _ (Lk_pos k)⟩

/-- The arrival of the pair `2 1` at the end: (E-sends, k, i, m) after. -/
def arrv (k i m : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if k = 0 then some (43, 5, 6, 0) else
    match arrD k i with
    | some (S, c0, k', i', cf) => if c0 ≤ m then some (S, k', i', m - c0 + cf) else none
    | none => none

theorem arrv_ok (k i m S k' i' m' a : Nat) (h : arrv k i m = some (S, k', i', m')) (hk' : k' ≠ 0) :
    Sends (List.replicate S .E) (P a 0 (EdT k i m)) (rep (a + 2) zw (EdT k' i' m')) := by
  unfold arrv at h
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [EdT, h0, ↓reduceIte, show (5 : Nat) ≠ 0 by decide]; exact arr_plain a
  · simp only [h0, ↓reduceIte] at h
    split at h
    · rename_i S0 c0 k0 i0 cf hd
      by_cases hc : c0 ≤ m
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have hA := arr_ok k i S0 c0 k0 i0 cf hd a (m - c0)
        rw [Nat.sub_add_cancel hc] at hA
        simp only [EdT, h0, hk', ↓reduceIte]; exact hA
      · simp only [hc, ↓reduceIte] at h; exact absurd h (by simp)
    · exact absurd h (by simp)

/-! ## The clean-up, with the number shrinking

`cleanupN` keeps all `n` digits of the number while the clean-up shifts it up one word per step, so it needs
`stp` zero digits above it.  But the number only shrinks (`T3 u ≤ u / 3 + 4`): whenever it is below `3^(n-1)` its
top digit is a zero digit and can be counted as one of the zeros above (`blk_num_split`).  `gok` follows the
clean-up dropping a top digit whenever it can (and `n ≥ 3`), taking a zero from above only otherwise. -/

/-- The clean-up of `u` with `n` digits and `K` zero digits above never runs out of zero digits (greedy drops). -/
def gok : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | f + 1, u, n, K =>
    if u = 0 ∨ u = 5 then true
    else if 3 ≤ n ∧ u < 3 ^ (n - 1) then gok f (T3 u) (n - 1) K
    else decide (1 ≤ K) && gok f (T3 u) n (K - 1)

theorem B_drop (a n u K : Nat) (R : Tape) (hu : u < 3 ^ (n - 1)) (hn : 1 ≤ n) :
    B a n u K R = B a (n - 1) u (K + 1) R := by
  unfold B
  have h := blk_num_split u (rep K zw R) (n - 1) 1 hu
  rw [Nat.sub_add_cancel hn] at h
  rw [h]; rfl

/-- **The clean-up, counted, with the number shrinking.** As `cleanupN`, but needing only `gok` instead of
`stp ≤ K`. -/
theorem cleanupG : ∀ (f u a n K : Nat) (R : Tape), 2 ≤ n → u < 3 ^ n → gok f u n K = true →
    (fate f u = 0 ∨ fate f u = 5) →
    (fate f u = 0 ∧ Sends (List.replicate (ccnt f u) .E) (B a n u K R) (rep (a + n + K) zw R)) ∨
    (fate f u = 5 ∧ stp f u + 2 ≤ n + K ∧
      Sends (List.replicate (ccnt f u) .E) (B a n u K R) (P (a + stp f u) (n + K - 2 - stp f u) R))
  | 0, u, a, n, K, R, hn, _, _, hf => by
    simp only [fate] at hf
    rcases hf with rfl | rfl
    · left; refine ⟨rfl, ?_⟩; rw [B_zero]; exact .nil _
    · right; refine ⟨rfl, by simp only [stp]; omega, ?_⟩
      simp only [stp, ccnt, Nat.add_zero, Nat.sub_zero]
      rw [B_five a n K R hn, show n + K - 2 = n - 2 + K by omega]; exact .nil _
  | f + 1, u, a, n, K, R, hn, hu, hg, hf => by
    by_cases h0 : u = 0
    · subst h0; left
      refine ⟨by simp [fate], ?_⟩
      have e1 : ccnt (f + 1) 0 = 0 := by simp [ccnt]
      rw [e1, B_zero]; exact .nil _
    by_cases h5 : u = 5
    · subst h5; right
      refine ⟨by simp [fate], by simp only [stp]; simp; omega, ?_⟩
      have e1 : ccnt (f + 1) 5 = 0 := by simp [ccnt]
      have e2 : stp (f + 1) 5 = 0 := by simp [stp]
      rw [e1, e2, Nat.add_zero, Nat.sub_zero, B_five a n K R hn, show n + K - 2 = n - 2 + K by omega]; exact .nil _
    have ec : ccnt (f + 1) u = dc u + ccnt f (T3 u) := by simp [ccnt, h0, h5]
    have es : stp (f + 1) u = 1 + stp f (T3 u) := by simp [stp, h0, h5]
    have ef : fate (f + 1) u = fate f (T3 u) := by simp [fate, h0, h5]
    rw [ef] at hf
    rw [ec, es, ef]
    unfold gok at hg
    simp only [h0, h5, or_self, ↓reduceIte] at hg
    by_cases hd : 3 ≤ n ∧ u < 3 ^ (n - 1)
    · -- drop the top digit, then one step
      rw [eite_pos hd] at hg
      have eB := B_drop a n u K R hd.2 (by omega)
      have hs := one_stepN a (n - 1) u K R (by omega) hd.2
      have hT : T3 u < 3 ^ (n - 1) := (one_step a (n - 1) u K R (by omega) hd.2).2
      rw [eB]
      rcases cleanupG f (T3 u) (a + 1) (n - 1) K R (by omega) hT hg hf with ⟨hf0, h⟩ | ⟨hf5, hb, h⟩
      · left
        refine ⟨hf0, ?_⟩
        rw [show a + n + K = a + 1 + (n - 1) + K by omega]; exact hs.rep_E h
      · right
        refine ⟨hf5, by omega, ?_⟩
        rw [show a + (1 + stp f (T3 u)) = a + 1 + stp f (T3 u) by omega,
          show n + K - 2 - (1 + stp f (T3 u)) = n - 1 + K - 2 - stp f (T3 u) by omega]
        exact hs.rep_E h
    · rw [eite_neg hd] at hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨hK1, hg⟩ := hg
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      have hs := one_stepN a n u K' R hn hu
      have hT : T3 u < 3 ^ n := (one_step a n u K' R hn hu).2
      rw [Nat.add_sub_cancel] at hg
      rcases cleanupG f (T3 u) (a + 1) n K' R hn hT hg hf with ⟨hf0, h⟩ | ⟨hf5, hb, h⟩
      · left
        refine ⟨hf0, ?_⟩
        rw [show a + n + (K' + 1) = a + 1 + n + K' by omega]; exact hs.rep_E h
      · right
        refine ⟨hf5, by omega, ?_⟩
        rw [show a + (1 + stp f (T3 u)) = a + 1 + stp f (T3 u) by omega,
          show n + (K' + 1) - 2 - (1 + stp f (T3 u)) = n + K' - 2 - stp f (T3 u) by omega]
        exact hs.rep_E h

/-- Smallest `n ≥ 2` (searching `f` more) with `x < 3 ^ n`. -/
def ndig (x : Nat) : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n => if x < 3 ^ n then n else ndig x f (n + 1)

/-- After the A-sends: the clean-up (and the pair's travel and arrival): (E-sends used, k, i, m). -/
def clean (n K k i m u f : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if fate f u = 0 then some (ccnt f u, k, i, m)
  else if fate f u = 5 then
    match arrv k i m with
    | some (S, k', i', m') => if k' ≠ 0 ∧ okK k' i' then some (ccnt f u + (n + K - 2 - stp f u) + S, k', i', m') else none
    | none => none
  else none

theorem clean_ok (n K k i m u f used k1 i1 m1 : Nat) (hn : 2 ≤ n) (hu : u < 3 ^ n) (hK : gok f u n K = true)
    (h : clean n K k i m u f = some (used, k1, i1, m1)) (hk : okK k i) :
    okK k1 i1 ∧ Sends (List.replicate used .E) (blk (num n u) (rep K zw (EdT k i m))) (rep (n + K) zw (EdT k1 i1 m1)) := by
  have eB : blk (num n u) (rep K zw (EdT k i m)) = B 0 n u K (EdT k i m) := by simp [B, rep]
  unfold clean at h
  by_cases h0 : fate f u = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨hk, ?_⟩
    rcases cleanupG f u 0 n K (EdT k i m) hn hu hK (Or.inl h0) with ⟨_, hc⟩ | ⟨h5, _⟩
    · rw [eB]; simpa using hc
    · omega
  · simp only [h0, ↓reduceIte] at h
    by_cases h5 : fate f u = 5
    · simp only [h5, ↓reduceIte] at h
      split at h
      · rename_i S k' i' m' ha
        by_cases hg : k' ≠ 0 ∧ okK k' i'
        · rw [if_pos hg] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨hg.2, ?_⟩
          rcases cleanupG f u 0 n K (EdT k i m) hn hu hK (Or.inr h5) with ⟨h0', _⟩ | ⟨_, hb, hc⟩
          · omega
          · rw [eB]
            have ht := travelN (EdT k i m) (n + K - 2 - stp f u) (0 + stp f u)
            have hr := arrv_ok k i m S k' i' m' (0 + stp f u + (n + K - 2 - stp f u)) ha hg.1
            have e : 0 + stp f u + (n + K - 2 - stp f u) + 2 = n + K := by omega
            rw [e] at hr
            exact (hc.rep_E ht).rep_E hr
        · rw [if_neg hg] at h; exact absurd h (by simp)
      · exact absurd h (by simp)
    · simp only [h5, ↓reduceIte] at h; exact absurd h (by simp)

/-! ## The four counts in closed form

Per residue `r = (w - 13) % 54`: (pre-period sum, sum over a cycle, sum over the part cycle, pre-period length).
The count of width `w` is `P + ((3·2^w - pre) / c) · C + Q`, with c = 81 (A-mode) or 243 (E-mode). -/

def preS (o : Orbit) (s : St) : Nat := sumTo (fun j => (bounceSends (o.pre.getD j 0)).count s) o.pre.length
def cycS (o : Orbit) (s : St) (j : Nat) : Nat := sumTo (fun j => (bounceSends (o.cyc.getD j 0)).count s) j
def rowF (o : Orbit) (s : St) (c r : Nat) : Nat × Nat × Nat × Nat :=
  (preS o s, cycS o s c, cycS o s ((3 * 2 ^ (13 + r) - o.pre.length) % c), o.pre.length)

def tAA : List (Nat × Nat × Nat × Nat) :=
  [(32, 0, 0, 123), (32, 0, 0, 243), (40, 0, 0, 162), (0, 0, 0, 162), (32, 0, 0, 81), (8, 0, 0, 123), (8, 0, 0, 204), (32, 0, 0, 42), (0, 0, 0, 243), (8, 0, 0, 123), (0, 0, 0, 162), (0, 0, 0, 162), (32, 0, 0, 243), (8, 0, 0, 162), (16, 0, 0, 123), (8, 0, 0, 42), (16, 0, 0, 162), (16, 0, 0, 204), (8, 0, 0, 81), (0, 0, 0, 285), (16, 0, 0, 123), (32, 0, 0, 204), (8, 0, 0, 42), (32, 0, 0, 162), (40, 0, 0, 162), (0, 0, 0, 81), (32, 0, 0, 204), (8, 0, 0, 42), (0, 0, 0, 243), (32, 0, 0, 204), (8, 0, 0, 204), (8, 0, 0, 81), (8, 0, 0, 204), (32, 0, 0, 81), (8, 0, 0, 243), (16, 0, 0, 123), (8, 0, 0, 162), (8, 0, 0, 204), (16, 0, 0, 204), (0, 0, 0, 243), (8, 0, 0, 123), (8, 0, 0, 204), (16, 0, 0, 123), (0, 0, 0, 0), (0, 0, 0, 162), (32, 0, 0, 81), (32, 0, 0, 204), (0, 0, 0, 243), (0, 0, 0, 285), (32, 0, 0, 123), (40, 0, 0, 162), (0, 0, 0, 123), (40, 0, 0, 204), (40, 0, 0, 162)]
def tAE : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 8, 123), (0, 16, 8, 243), (0, 16, 8, 162), (0, 16, 0, 162), (0, 16, 8, 81), (0, 16, 8, 123), (0, 16, 8, 204), (0, 16, 8, 42), (0, 16, 0, 243), (0, 16, 0, 123), (0, 16, 0, 162), (0, 16, 0, 162), (0, 16, 8, 243), (0, 16, 0, 162), (0, 16, 0, 123), (0, 16, 0, 42), (0, 16, 8, 162), (0, 16, 0, 204), (0, 16, 0, 81), (0, 16, 0, 285), (0, 16, 0, 123), (0, 16, 8, 204), (0, 16, 0, 42), (0, 16, 0, 162), (0, 16, 0, 162), (0, 16, 0, 81), (0, 16, 8, 204), (0, 16, 0, 42), (0, 16, 0, 243), (0, 16, 8, 204), (0, 16, 0, 204), (0, 16, 0, 81), (0, 16, 0, 204), (0, 16, 8, 81), (0, 16, 8, 243), (0, 16, 0, 123), (0, 16, 0, 162), (0, 16, 0, 204), (0, 16, 0, 204), (0, 16, 0, 243), (0, 16, 0, 123), (0, 16, 8, 204), (0, 16, 8, 123), (0, 16, 0, 0), (0, 16, 0, 162), (0, 16, 8, 81), (0, 16, 8, 204), (0, 16, 0, 243), (0, 16, 0, 285), (0, 16, 8, 123), (0, 16, 8, 162), (0, 16, 0, 123), (0, 16, 0, 204), (0, 16, 8, 162)]
def tEE : List (Nat × Nat × Nat × Nat) :=
  [(32, 0, 0, 8), (8, 0, 0, 2), (8, 0, 0, 8), (16, 0, 0, 3), (0, 0, 0, 3), (0, 0, 0, 8), (0, 0, 0, 6), (32, 0, 0, 3), (40, 0, 0, 6), (40, 0, 0, 5), (0, 0, 0, 6), (8, 0, 0, 5), (0, 0, 0, 9), (8, 0, 0, 5), (16, 0, 0, 5), (16, 0, 0, 6), (32, 0, 0, 5), (32, 0, 0, 6), (32, 0, 0, 8), (8, 0, 0, 2), (8, 0, 0, 8), (16, 0, 0, 3), (0, 0, 0, 3), (0, 0, 0, 8), (0, 0, 0, 6), (32, 0, 0, 3), (40, 0, 0, 6), (40, 0, 0, 5), (0, 0, 0, 6), (8, 0, 0, 5), (0, 0, 0, 9), (8, 0, 0, 5), (16, 0, 0, 5), (16, 0, 0, 6), (32, 0, 0, 5), (32, 0, 0, 6), (32, 0, 0, 8), (8, 0, 0, 2), (8, 0, 0, 8), (16, 0, 0, 3), (0, 0, 0, 3), (0, 0, 0, 8), (0, 0, 0, 6), (32, 0, 0, 3), (40, 0, 0, 6), (40, 0, 0, 5), (0, 0, 0, 6), (8, 0, 0, 5), (0, 0, 0, 9), (8, 0, 0, 5), (16, 0, 0, 5), (16, 0, 0, 6), (32, 0, 0, 5), (32, 0, 0, 6)]
def tEA : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 8), (0, 32, 8, 2), (0, 32, 16, 8), (0, 32, 0, 3), (0, 32, 0, 3), (0, 32, 8, 8), (0, 32, 16, 6), (0, 32, 8, 3), (0, 32, 16, 6), (0, 32, 16, 5), (0, 32, 0, 6), (0, 32, 0, 5), (0, 32, 0, 9), (0, 32, 8, 5), (0, 32, 24, 5), (0, 32, 24, 6), (0, 32, 24, 5), (0, 32, 24, 6), (0, 32, 24, 8), (0, 32, 16, 2), (0, 32, 0, 8), (0, 32, 8, 3), (0, 32, 24, 3), (0, 32, 16, 8), (0, 32, 8, 6), (0, 32, 16, 3), (0, 32, 8, 6), (0, 32, 24, 5), (0, 32, 16, 6), (0, 32, 8, 5), (0, 32, 24, 9), (0, 32, 24, 5), (0, 32, 16, 5), (0, 32, 8, 6), (0, 32, 16, 5), (0, 32, 0, 6), (0, 32, 8, 8), (0, 32, 24, 2), (0, 32, 24, 8), (0, 32, 16, 3), (0, 32, 8, 3), (0, 32, 24, 8), (0, 32, 0, 6), (0, 32, 0, 3), (0, 32, 0, 6), (0, 32, 0, 5), (0, 32, 8, 6), (0, 32, 24, 5), (0, 32, 16, 9), (0, 32, 0, 5), (0, 32, 8, 5), (0, 32, 16, 6), (0, 32, 8, 5), (0, 32, 16, 6)]

set_option maxRecDepth 100000 in
theorem tabs_ok : ∀ r, r < 54 → rowF (oA (13 + r)) .A 81 r = tAA.getD r (0, 0, 0, 0) ∧
    rowF (oA (13 + r)) .E 81 r = tAE.getD r (0, 0, 0, 0) ∧ rowF (oE (13 + r)) .E 243 r = tEE.getD r (0, 0, 0, 0) ∧
    rowF (oE (13 + r)) .A 243 r = tEA.getD r (0, 0, 0, 0) := by decide +kernel

/-- The closed form. -/
def cF (t : Nat × Nat × Nat × Nat) (c N : Nat) : Nat := t.1 + ((N - t.2.2.2) / c) * t.2.1 + t.2.2.1

theorem cntF_tab (o : Orbit) (s : St) (c w r : Nat) (hw : 13 ≤ w) (hc : o.cyc.length = c) (hc' : c = 81 ∨ c = 243) (hpl : o.pre.length ≤ 300)
    (hm : 3 * 2 ^ w % c = 3 * 2 ^ (13 + r) % c) (hr : 3 * 2 ^ 13 ≤ 3 * 2 ^ (13 + r)) :
    cntF o s (3 * 2 ^ w) = cF (rowF o s c r) c (3 * 2 ^ w) := by
  have hb := big w hw
  have e : (3 * 2 ^ w - o.pre.length) % c = (3 * 2 ^ (13 + r) - o.pre.length) % c := by
    have h13 : (3 : Nat) * 2 ^ 13 = 24576 := by decide
    rw [h13] at hr
    rcases hc' with rfl | rfl <;> omega
  unfold cntF cF rowF preS cycS; rw [hc, e]

def aAf (w : Nat) : Nat := cF (tAA.getD ((w - 13) % 54) (0, 0, 0, 0)) 81 (3 * 2 ^ w)
def eAf (w : Nat) : Nat := cF (tAE.getD ((w - 13) % 54) (0, 0, 0, 0)) 81 (3 * 2 ^ w)
def eEf (w : Nat) : Nat := cF (tEE.getD ((w - 13) % 54) (0, 0, 0, 0)) 243 (3 * 2 ^ w)
def aEf (w : Nat) : Nat := cF (tEA.getD ((w - 13) % 54) (0, 0, 0, 0)) 243 (3 * 2 ^ w)

theorem pow13 (w : Nat) : 3 * 2 ^ 13 ≤ 3 * 2 ^ (13 + (w - 13) % 54) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem aA_f (w : Nat) (hw : 13 ≤ w) : aA w = aAf w := by
  have h := cntF_tab (oA w) .A 81 w ((w - 13) % 54) hw (oA_facts w).2.1 (Or.inl rfl) (oA_pre w) (mod81 w hw) (pow13 w)
  unfold aA aAf; rw [h, oA_res w, (tabs_ok _ (Nat.mod_lt _ (by decide))).1]
theorem eA_f (w : Nat) (hw : 13 ≤ w) : eA w = eAf w := by
  have h := cntF_tab (oA w) .E 81 w ((w - 13) % 54) hw (oA_facts w).2.1 (Or.inl rfl) (oA_pre w) (mod81 w hw) (pow13 w)
  unfold eA eAf; rw [h, oA_res w, (tabs_ok _ (Nat.mod_lt _ (by decide))).2.1]
theorem eE_f (w : Nat) (hw : 13 ≤ w) : eE w = eEf w := by
  have h := cntF_tab (oE w) .E 243 w ((w - 13) % 54) hw (oE_facts w).2.1 (Or.inr rfl) (oE_pre w) (mod243 w hw) (pow13 w)
  unfold eE eEf; rw [h, oE_res w, (tabs_ok _ (Nat.mod_lt _ (by decide))).2.2.1]
theorem aE_f (w : Nat) (hw : 13 ≤ w) : aE w = aEf w := by
  have h := cntF_tab (oE w) .A 243 w ((w - 13) % 54) hw (oE_facts w).2.1 (Or.inr rfl) (oE_pre w) (mod243 w hw) (pow13 w)
  unfold aE aEf; rw [h, oE_res w, (tabs_ok _ (Nat.mod_lt _ (by decide))).2.2.2]

/-- **One epoch of the block.** -/
def blockStep (s : FS) : Option FS :=
  let u := s.v + aAf s.w
  let f := s.n + 10
  if 13 ≤ s.w ∧ 2 ≤ s.n ∧ u < 3 ^ s.n ∧ gok f u s.n s.K = true ∧ okK s.k s.i then
    match clean s.n s.K s.k s.i s.m u f with
    | some (used, k1, i1, m1) =>
      if used ≤ eAf s.w + eEf s.w then
        let r := visE (s.n + s.K) k1 i1 m1 (eAf s.w + eEf s.w - used)
        let n' := ndig (aEf s.w + 40) (aEf s.w + 40) 2
        if 2 ≤ n' ∧ aEf s.w < 3 ^ n' ∧ n' ≤ r.1 then some ⟨s.w + 1, n', aEf s.w, r.1 - n', r.2.1, r.2.2.1, r.2.2.2⟩
        else none
      else none
    | none => none
  else none

theorem rep_zero_tape (R : Tape) : rep 0 zw R = R := rfl

theorem blockStep_sends (s s' : FS) (h : blockStep s = some s') :
    13 ≤ s.w ∧ s'.w = s.w + 1 ∧ okK s'.k s'.i ∧
    Sends (List.replicate (aAf s.w) .A ++ List.replicate (eAf s.w + eEf s.w) .E ++ List.replicate (aEf s.w) .A)
      (blkOf s) (blkOf s') := by
  unfold blockStep at h
  simp only at h
  by_cases hg : 13 ≤ s.w ∧ 2 ≤ s.n ∧ s.v + aAf s.w < 3 ^ s.n ∧ gok (s.n + 10) (s.v + aAf s.w) s.n s.K = true ∧ okK s.k s.i
  · rw [if_pos hg] at h
    obtain ⟨hw, hn, hu, hK, hk⟩ := hg
    split at h
    · rename_i used k1 i1 m1 hc
      obtain ⟨hk1, hs1⟩ := clean_ok _ _ _ _ _ _ _ _ _ _ _ hn hu hK hc hk
      by_cases hU : used ≤ eAf s.w + eEf s.w
      · rw [if_pos hU] at h
        split at h
        · rename_i hD
          obtain ⟨hn2, hx, hZ⟩ := hD
          have hA := asends s.n (rep s.K zw (EdT s.k s.i s.m)) (aAf s.w) s.v hu
          have hV := visE_ok (s.n + s.K) k1 i1 m1 (eAf s.w + eEf s.w - used) hk1
          have hO := visE_okK (s.n + s.K) k1 i1 m1 (eAf s.w + eEf s.w - used) hk1
          have hE := hs1.rep_E hV
          rw [Nat.add_sub_cancel' hU] at hE
          generalize visE (s.n + s.K) k1 i1 m1 (eAf s.w + eEf s.w - used) = r at h hZ hE hO
          generalize ndig (aEf s.w + 40) (aEf s.w + 40) 2 = n' at h hZ hx hn2
          obtain ⟨Z2, k2, i2, m2⟩ := r
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨hw, rfl, hO, ?_⟩
          simp only at hZ hE ⊢
          have e1 : rep Z2 zw (EdT k2 i2 m2) = blk (num Z2 0) (EdT k2 i2 m2) := (blk_num_zero _ _).symm
          have e2 : blk (num Z2 (aEf s.w)) (EdT k2 i2 m2) = blk (num n' (aEf s.w)) (rep (Z2 - n') zw (EdT k2 i2 m2)) := by
            have := blk_num_split (aEf s.w) (EdT k2 i2 m2) n' (Z2 - n') hx
            rwa [Nat.add_sub_cancel' hZ] at this
          have hx' : 0 + aEf s.w < 3 ^ Z2 :=
            Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hZ)
          have hA2 := asends Z2 (EdT k2 i2 m2) (aEf s.w) 0 hx'
          rw [Nat.zero_add, e2, ← e1] at hA2
          exact (hA.append hE).append hA2
        · exact absurd h (by simp)
      · rw [if_neg hU] at h; exact absurd h (by simp)
    · exact absurd h (by simp)
  · rw [if_neg hg] at h; exact absurd h (by simp)

/-- **The block step is sound**: the machine goes from the flip `s` to the flip `s'`. -/
theorem blockStep_sound (s s' : FS) (h : blockStep s = some s') : Reaches (Flip s) (Flip s') := by
  obtain ⟨hw, hw', _, hs⟩ := blockStep_sends s s' h
  rw [← aA_f _ hw, ← eA_f _ hw, ← eE_f _ hw, ← aE_f _ hw] at hs
  have hs' : Sends ((List.replicate (aA s.w) .A ++ List.replicate (eA s.w) .E) ++
      (List.replicate (eE s.w) .E ++ List.replicate (aE s.w) .A)) (blkOf s) (blkOf s') := by
    rw [← List.replicate_append_replicate] at hs; simpa only [List.append_assoc] using hs
  obtain ⟨b1, h1, h2⟩ := Sends.split hs'
  have H := epoch s.w (oA s.w) (oE s.w) (oA_facts s.w) (oE_facts s.w) (join1 s.w hw) (blkOf s) (blkOf s')
    ⟨b1, by rw [aA_eq _ hw, eA_eq _ hw]; exact h1, by rw [eE_eq _ hw, aE_eq _ hw]; exact h2⟩
  rw [join2 s.w hw] at H
  unfold Flip; rw [hw']; exact H

/-- `j` block steps. -/
def runB : Nat → FS → Option FS
  | 0, s => some s
  | j + 1, s => match blockStep s with
    | some s' => runB j s'
    | none => none

theorem runB_sound : ∀ j (s s' : FS), runB j s = some s' → Reaches (Flip s) (Flip s')
  | 0, s, s', h => by simp only [runB, Option.some.injEq] at h; subst h; exact Reaches.refl _
  | j + 1, s, s', h => by
    unfold runB at h
    split at h
    · rename_i s1 h1; exact (blockStep_sound s s1 h1).trans (runB_sound j s1 s' h)
    · exact absurd h (by simp)

/-- The flip of width 13 (`Base.lean`). -/
def s13 : FS := ⟨13, 7, 1616, 2668, 0, 0, 0⟩

theorem base13 : Reaches init (Flip s13) := by
  have h := base
  unfold Flip blkOf s13; simp only [EdT, ↓reduceIte, oA_13]; exact h

end H154101
