import Machines.H119593
import Machines.H121010
import Machines.H92948
import Machines.H82614
import Machines.H134470

/-!
# Machines on one orbit: the maps of the three variants agree up to a shift of n

The E-pass of each variant sends `c E> 1^n` to `Cq P q m` with q = `qOf n` and m = `mOf n`, and the rest of the
pass (the context rewrite, `Core.look`) depends only on c and q mod 2.  The three variants differ only in q and m:

    F0 = 1RB (VRB):  m = 6 + 3q,   q = n/2 - 1 (n even), (n-1)/2 (n odd)
    F0 = 1LA (VLA):  m = 4 + 3q,   same q
    F0 = 1LC (VLC):  m = 2 + 3q (n even, q = n/2), 8 + 3q (n odd, q = (n-3)/2)

So VLA at n + 4 and VLC at n + 2 have the parity of q of VRB at n, and their next n is VRB's plus 4 (plus 2):
the shift is preserved (`la_rb`, `lc_rb`), for every context, the halting entries and the contexts outside the table
included.  The orbits of the E-event map then agree pass for pass (`orbit_la_rb`, `orbit_lc_rb`): the same contexts,
the same halting entries, the same pass where the orbit leaves the table.

Orbit O2 of the family: `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` (H92948, VRB) at pass k + 1 is
`1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` (H119593, VLA) at pass k + 2 with n + 4, and
`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` (H121010, VLC) at pass k + 1 with n + 2.
Orbit O4: `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` (H82614, VRB) at pass k is
`1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` (H134470, VLC) at pass k + 1 with n + 2.

For each orbit: the halting criterion `check` holds for one machine iff it holds for the other, and the orbit stays in
the table forever for one iff for the other.  So the machines halt together as soon as the orbit is *settled*: it
either stays in the table forever or meets a halting entry (`O2.halts_iff`, `O4.halts_iff`).  The orbit can fail to
be settled only by reaching, without a halt, a context missing from the table; for O2 the 87 contexts the orbit
visits up to the halt reported at pass 731,899,010,930 are all in the table (trusted computation, README).
-/

namespace VOrbit

open TM

/-! ## The maps -/

theorem rb_out_ge {c : List Bool} {n : Nat} {y : List Bool × Nat} (h : VRB.nextE c n = some y) : 6 ≤ y.2 := by
  unfold VRB.nextE at h
  cases hl : Core.look c with
  | none => rw [hl] at h; cases h
  | some x =>
    rw [hl] at h
    by_cases h6 : n < 6
    · simp only [h6, ↓reduceIte] at h; cases h
    · simp only [h6, ↓reduceIte] at h
      cases hp : VRB.pick x n with
      | none => rw [hp] at h; cases h
      | some z =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp only [VRB.mOf]
        split <;> omega

theorem la_q (n : Nat) (h6 : 6 ≤ n) : VLA.qOf (n + 4) % 2 = VRB.qOf n % 2 := by
  simp only [VLA.qOf, VRB.qOf]
  split <;> split <;> omega

theorem la_m (n : Nat) (h6 : 6 ≤ n) : VLA.mOf (n + 4) = VRB.mOf n + 4 := by
  simp only [VLA.mOf, VRB.mOf, VLA.qOf, VRB.qOf]
  split <;> split <;> omega

theorem lc_q (n : Nat) (h6 : 6 ≤ n) : VLC.qOf (n + 2) % 2 = VRB.qOf n % 2 := by
  simp only [VLC.qOf, VRB.qOf]
  split <;> split <;> omega

theorem lc_m (n : Nat) (h6 : 6 ≤ n) : VLC.mOf (n + 2) = VRB.mOf n + 2 := by
  simp only [VLC.mOf, VRB.mOf, VLC.qOf, VRB.qOf]
  split <;> split <;> omega

/-- VLA at n + 4 is VRB at n, shifted by 4. -/
theorem la_rb (c : List Bool) (n : Nat) (h6 : 6 ≤ n) :
    VLA.nextE c (n + 4) = (VRB.nextE c n).map (fun y => (y.1, y.2 + 4)) ∧
    VLA.haltE c (n + 4) = VRB.haltE c n := by
  have hp : ∀ x, VLA.pick x (n + 4) = VRB.pick x n := by
    intro x; simp only [VLA.pick, VRB.pick, la_q n h6]
  have a1 : ¬ (n + 4 < 6) := by omega
  have a2 : ¬ (n < 6) := by omega
  unfold VLA.nextE VRB.nextE VLA.haltE VRB.haltE
  cases Core.look c with
  | none => exact ⟨rfl, rfl⟩
  | some x =>
    simp only [a1, a2, ↓reduceIte, hp, la_m n h6]
    refine ⟨?_, by first | rfl | trivial⟩
    cases VRB.pick x n with
    | none => rfl
    | some z => simp only [Option.map, Option.some.injEq, Prod.mk.injEq, true_and]; omega

/-- VLC at n + 2 is VRB at n, shifted by 2. -/
theorem lc_rb (c : List Bool) (n : Nat) (h6 : 6 ≤ n) :
    VLC.nextE c (n + 2) = (VRB.nextE c n).map (fun y => (y.1, y.2 + 2)) ∧
    VLC.haltE c (n + 2) = VRB.haltE c n := by
  have hp : ∀ x, VLC.pick x (n + 2) = VRB.pick x n := by
    intro x; simp only [VLC.pick, VRB.pick, lc_q n h6]
  have a1 : ¬ (n + 2 < 6) := by omega
  have a2 : ¬ (n < 6) := by omega
  unfold VLC.nextE VRB.nextE VLC.haltE VRB.haltE
  cases Core.look c with
  | none => exact ⟨rfl, rfl⟩
  | some x =>
    simp only [a1, a2, ↓reduceIte, hp, lc_m n h6]
    refine ⟨?_, by first | rfl | trivial⟩
    cases VRB.pick x n with
    | none => rfl
    | some z => simp only [Option.map, Option.some.injEq, Prod.mk.injEq, true_and]; omega

/-! ## The orbits -/

/-- The orbits agree pass for pass (the step counts, the third component, are not compared). -/
theorem orbit_la_rb : ∀ (K : Nat) (c : List Bool) (n t t' : Nat), 6 ≤ n →
    (VLA.oiter K (c, n + 4, t')).isSome = (VRB.oiter K (c, n, t)).isSome ∧
    VLA.check K (c, n + 4, t') = VRB.check K (c, n, t) := by
  intro K
  induction K with
  | zero => intro c n t t' h6; exact ⟨rfl, (la_rb c n h6).2⟩
  | succ K ih =>
    intro c n t t' h6
    obtain ⟨hn, hh⟩ := la_rb c n h6
    simp only [VLA.oiter, VRB.oiter, VLA.check, VRB.check, hn, hh]
    cases e : VRB.nextE c n with
    | none => exact ⟨rfl, rfl⟩
    | some y =>
      have := ih y.1 y.2 (t + n) (t' + (n + 4)) (rb_out_ge e)
      simp only [Option.map_some]
      exact ⟨this.1, by rw [this.2]⟩

theorem orbit_lc_rb : ∀ (K : Nat) (c : List Bool) (n t t' : Nat), 6 ≤ n →
    (VLC.oiter K (c, n + 2, t')).isSome = (VRB.oiter K (c, n, t)).isSome ∧
    VLC.check K (c, n + 2, t') = VRB.check K (c, n, t) := by
  intro K
  induction K with
  | zero => intro c n t t' h6; exact ⟨rfl, (lc_rb c n h6).2⟩
  | succ K ih =>
    intro c n t t' h6
    obtain ⟨hn, hh⟩ := lc_rb c n h6
    simp only [VLC.oiter, VRB.oiter, VLC.check, VRB.check, hn, hh]
    cases e : VRB.nextE c n with
    | none => exact ⟨rfl, rfl⟩
    | some y =>
      have := ih y.1 y.2 (t + n) (t' + (n + 2)) (rb_out_ge e)
      simp only [Option.map_some]
      exact ⟨this.1, by rw [this.2]⟩

/-! ## One pass at a time -/

theorem rb_oiter_succ {x y : List Bool × Nat × Nat} (h : VRB.nextE x.1 x.2.1 = some (y.1, y.2.1))
    (ht : y.2.2 = x.2.2 + x.2.1) (K : Nat) : VRB.oiter (K + 1) x = VRB.oiter K y := by
  simp only [VRB.oiter, h, ← ht]

theorem rb_check_succ {x y : List Bool × Nat × Nat} (h : VRB.nextE x.1 x.2.1 = some (y.1, y.2.1))
    (ht : y.2.2 = x.2.2 + x.2.1) (h0 : VRB.haltE x.1 x.2.1 = false) (K : Nat) :
    VRB.check (K + 1) x = VRB.check K y := by
  simp only [VRB.check, h, h0, ← ht, Bool.false_or]

theorem la_oiter_succ {x y : List Bool × Nat × Nat} (h : VLA.nextE x.1 x.2.1 = some (y.1, y.2.1))
    (ht : y.2.2 = x.2.2 + x.2.1) (K : Nat) : VLA.oiter (K + 1) x = VLA.oiter K y := by
  simp only [VLA.oiter, h, ← ht]

theorem la_check_succ {x y : List Bool × Nat × Nat} (h : VLA.nextE x.1 x.2.1 = some (y.1, y.2.1))
    (ht : y.2.2 = x.2.2 + x.2.1) (h0 : VLA.haltE x.1 x.2.1 = false) (K : Nat) :
    VLA.check (K + 1) x = VLA.check K y := by
  simp only [VLA.check, h, h0, ← ht, Bool.false_or]

theorem lc_oiter_succ {x y : List Bool × Nat × Nat} (h : VLC.nextE x.1 x.2.1 = some (y.1, y.2.1))
    (ht : y.2.2 = x.2.2 + x.2.1) (K : Nat) : VLC.oiter (K + 1) x = VLC.oiter K y := by
  simp only [VLC.oiter, h, ← ht]

theorem lc_check_succ {x y : List Bool × Nat × Nat} (h : VLC.nextE x.1 x.2.1 = some (y.1, y.2.1))
    (ht : y.2.2 = x.2.2 + x.2.1) (h0 : VLC.haltE x.1 x.2.1 = false) (K : Nat) :
    VLC.check (K + 1) x = VLC.check K y := by
  simp only [VLC.check, h, h0, ← ht, Bool.false_or]

end VOrbit

/-! ## Orbit O2 -/

namespace O2

open TM VOrbit

/-- H92948 after one pass: `11 E> 1^35`. -/
def xR : List Bool × Nat × Nat := ([true, true], 35, 131)
/-- H119593 after one and two passes: `1011 E> 1^21`, `11 E> 1^39`. -/
def yA1 : List Bool × Nat × Nat := ([true, false, true, true], 21, 89)
def yA : List Bool × Nat × Nat := ([true, true], 39, 110)
/-- H121010 after one pass: `11 E> 1^37`. -/
def zC : List Bool × Nat × Nat := ([true, true], 37, 172)

theorem r1 : VRB.nextE H92948.x0.1 H92948.x0.2.1 = some (xR.1, xR.2.1) := by decide +kernel
theorem r0 : VRB.haltE H92948.x0.1 H92948.x0.2.1 = false := by decide +kernel
theorem a1 : VLA.nextE H119593.x0.1 H119593.x0.2.1 = some (yA1.1, yA1.2.1) := by decide +kernel
theorem a0 : VLA.haltE H119593.x0.1 H119593.x0.2.1 = false := by decide +kernel
theorem a2 : VLA.nextE yA1.1 yA1.2.1 = some (yA.1, yA.2.1) := by decide +kernel
theorem a10 : VLA.haltE yA1.1 yA1.2.1 = false := by decide +kernel
theorem c1 : VLC.nextE H121010.x0.1 H121010.x0.2.1 = some (zC.1, zC.2.1) := by decide +kernel
theorem c0 : VLC.haltE H121010.x0.1 H121010.x0.2.1 = false := by decide +kernel

theorem oX (K : Nat) : VRB.oiter (K + 1) H92948.x0 = VRB.oiter K xR := rb_oiter_succ r1 rfl K
theorem kX (K : Nat) : VRB.check (K + 1) H92948.x0 = VRB.check K xR := rb_check_succ r1 rfl r0 K
theorem oY (K : Nat) : VLA.oiter (K + 2) H119593.x0 = VLA.oiter K yA := by
  rw [la_oiter_succ a1 rfl (K + 1), la_oiter_succ a2 rfl K]
theorem kY (K : Nat) : VLA.check (K + 2) H119593.x0 = VLA.check K yA := by
  rw [la_check_succ a1 rfl a0 (K + 1), la_check_succ a2 rfl a10 K]
theorem oZ (K : Nat) : VLC.oiter (K + 1) H121010.x0 = VLC.oiter K zC := lc_oiter_succ c1 rfl K
theorem kZ (K : Nat) : VLC.check (K + 1) H121010.x0 = VLC.check K zC := lc_check_succ c1 rfl c0 K

/-- The common orbit, pass for pass. -/
theorem orbitY (K : Nat) : (VLA.oiter (K + 2) H119593.x0).isSome = (VRB.oiter (K + 1) H92948.x0).isSome ∧
    VLA.check (K + 2) H119593.x0 = VRB.check (K + 1) H92948.x0 := by
  rw [oY, kY, oX, kX]; exact orbit_la_rb K [true, true] 35 131 110 (by omega)

theorem orbitZ (K : Nat) : (VLC.oiter (K + 1) H121010.x0).isSome = (VRB.oiter (K + 1) H92948.x0).isSome ∧
    VLC.check (K + 1) H121010.x0 = VRB.check (K + 1) H92948.x0 := by
  rw [oZ, kZ, oX, kX]; exact orbit_lc_rb K [true, true] 35 131 172 (by omega)

theorem y1some : (VLA.oiter 1 H119593.x0).isSome = true := by rw [la_oiter_succ a1 rfl 0]; rfl
theorem y1check : VLA.check 1 H119593.x0 = false := by
  rw [la_check_succ a1 rfl a0 0]; exact a10

/-- The halting criterion holds for all three or for none. -/
theorem check_XY : (∃ K, VRB.check K H92948.x0 = true) ↔ (∃ K, VLA.check K H119593.x0 = true) := by
  constructor
  · rintro ⟨K, h⟩
    cases K with
    | zero => rw [show VRB.check 0 H92948.x0 = false from r0] at h; cases h
    | succ K => exact ⟨K + 2, by rw [(orbitY K).2]; exact h⟩
  · rintro ⟨K, h⟩
    match K, h with
    | 0, h => rw [show VLA.check 0 H119593.x0 = false from a0] at h; cases h
    | 1, h => rw [y1check] at h; cases h
    | K + 2, h => exact ⟨K + 1, by rw [← (orbitY K).2]; exact h⟩

theorem check_XZ : (∃ K, VRB.check K H92948.x0 = true) ↔ (∃ K, VLC.check K H121010.x0 = true) := by
  constructor
  · rintro ⟨K, h⟩
    cases K with
    | zero => rw [show VRB.check 0 H92948.x0 = false from r0] at h; cases h
    | succ K => exact ⟨K + 1, by rw [(orbitZ K).2]; exact h⟩
  · rintro ⟨K, h⟩
    cases K with
    | zero => rw [show VLC.check 0 H121010.x0 = false from c0] at h; cases h
    | succ K => exact ⟨K + 1, by rw [← (orbitZ K).2]; exact h⟩

/-- The orbit stays in the table forever for all three or for none. -/
theorem all_XY : (∀ K, (VRB.oiter K H92948.x0).isSome = true) ↔ (∀ K, (VLA.oiter K H119593.x0).isSome = true) := by
  constructor
  · intro h K
    match K with
    | 0 => rfl
    | 1 => exact y1some
    | K + 2 => rw [(orbitY K).1]; exact h _
  · intro h K
    cases K with
    | zero => rfl
    | succ K => rw [← (orbitY K).1]; exact h _

theorem all_XZ : (∀ K, (VRB.oiter K H92948.x0).isSome = true) ↔ (∀ K, (VLC.oiter K H121010.x0).isSome = true) := by
  constructor
  · intro h K
    cases K with
    | zero => rfl
    | succ K => rw [(orbitZ K).1]; exact h _
  · intro h K
    cases K with
    | zero => rfl
    | succ K => rw [← (orbitZ K).1]; exact h _

/-- The orbit is settled: it stays in the table forever, or meets a halting entry. -/
def Settled : Prop := (∀ K, (VRB.oiter K H92948.x0).isSome = true) ∨ ∃ K, VRB.check K H92948.x0 = true

/-- **The three machines of orbit O2 halt together** once the orbit is settled (for example by a run of `check` to
the halting pass). -/
theorem halts_iff (hs : Settled) :
    (H92948.HaltsFromBlank ↔ H119593.HaltsFromBlank) ∧ (H92948.HaltsFromBlank ↔ H121010.HaltsFromBlank) := by
  rcases hs with h | ⟨K, h⟩
  · have hX := H92948.not_halts_of_forall h
    have hY := H119593.not_halts_of_forall (all_XY.1 h)
    have hZ := H121010.not_halts_of_forall (all_XZ.1 h)
    exact ⟨⟨fun a => absurd a hX, fun a => absurd a hY⟩, ⟨fun a => absurd a hX, fun a => absurd a hZ⟩⟩
  · obtain ⟨K', hY⟩ := check_XY.1 ⟨K, h⟩
    obtain ⟨K'', hZ⟩ := check_XZ.1 ⟨K, h⟩
    have hX := H92948.halts_of_check K h
    exact ⟨⟨fun _ => H119593.halts_of_check K' hY, fun _ => hX⟩, ⟨fun _ => H121010.halts_of_check K'' hZ, fun _ => hX⟩⟩

/-- A halting proof of any one of the three by its criterion is a halting proof of the other two. -/
theorem halts_of_check_Z (K : Nat) (h : VLC.check K H121010.x0 = true) :
    H92948.HaltsFromBlank ∧ H119593.HaltsFromBlank ∧ H121010.HaltsFromBlank := by
  obtain ⟨K1, h1⟩ := check_XZ.2 ⟨K, h⟩
  obtain ⟨K2, h2⟩ := check_XY.1 ⟨K1, h1⟩
  exact ⟨H92948.halts_of_check K1 h1, H119593.halts_of_check K2 h2, H121010.halts_of_check K h⟩

end O2

/-! ## Orbit O4 -/

namespace O4

open TM VOrbit

/-- H134470 after one pass: `11 E> 1^19`. -/
def zC : List Bool × Nat × Nat := ([true, true], 19, 34)

theorem c1 : VLC.nextE H134470.x0.1 H134470.x0.2.1 = some (zC.1, zC.2.1) := by decide +kernel
theorem c0 : VLC.haltE H134470.x0.1 H134470.x0.2.1 = false := by decide +kernel

theorem orbitZ (K : Nat) : (VLC.oiter (K + 1) H134470.x0).isSome = (VRB.oiter K H82614.x0).isSome ∧
    VLC.check (K + 1) H134470.x0 = VRB.check K H82614.x0 := by
  rw [lc_oiter_succ c1 rfl K, lc_check_succ c1 rfl c0 K]
  exact orbit_lc_rb K [true, true] 17 139 34 (by omega)

theorem check_XZ : (∃ K, VRB.check K H82614.x0 = true) ↔ (∃ K, VLC.check K H134470.x0 = true) := by
  constructor
  · rintro ⟨K, h⟩; exact ⟨K + 1, by rw [(orbitZ K).2]; exact h⟩
  · rintro ⟨K, h⟩
    cases K with
    | zero => rw [show VLC.check 0 H134470.x0 = false from c0] at h; cases h
    | succ K => exact ⟨K, by rw [← (orbitZ K).2]; exact h⟩

theorem all_XZ : (∀ K, (VRB.oiter K H82614.x0).isSome = true) ↔ (∀ K, (VLC.oiter K H134470.x0).isSome = true) := by
  constructor
  · intro h K
    cases K with
    | zero => rfl
    | succ K => rw [(orbitZ K).1]; exact h _
  · intro h K; rw [← (orbitZ K).1]; exact h _

def Settled : Prop := (∀ K, (VRB.oiter K H82614.x0).isSome = true) ∨ ∃ K, VRB.check K H82614.x0 = true

/-- **The two machines of orbit O4 halt together** once the orbit is settled. -/
theorem halts_iff (hs : Settled) : H82614.HaltsFromBlank ↔ H134470.HaltsFromBlank := by
  rcases hs with h | ⟨K, h⟩
  · exact ⟨fun a => absurd a (H82614.not_halts_of_forall h), fun a => absurd a (H134470.not_halts_of_forall (all_XZ.1 h))⟩
  · obtain ⟨K', h'⟩ := check_XZ.1 ⟨K, h⟩
    exact ⟨fun _ => H134470.halts_of_check K' h', fun _ => H82614.halts_of_check K h⟩

end O4
