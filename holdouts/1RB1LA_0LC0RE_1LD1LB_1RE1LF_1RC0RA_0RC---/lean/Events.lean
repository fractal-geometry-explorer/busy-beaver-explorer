/-! # 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---: how births and mergers set K and the drift Δ

Abstract digit model, as in `lean/Invariant.lean` and `lean/Drift.lean`: a digit is a phase S0..S3 = 0..3 and its
left run.  For neighbours `l r` (l left of r, r nearer the head)

    K l r = phase l + run r + [phase r ≥ 2]   mod 4
    Δ l r = life r - 4 · life l + phase r,     life (p, a) = 4 (a + [p ≥ 2]) + 2 - p

are unchanged while both digits live (`carry_K`, `carry_drift`).  This file says what the new neighbour pairs get
when a digit is born or dies.  The states after each event are read off the sweep theorems of `lean/Sweeps.lean`
(`overflow`; `merge_s3_s1`, `sweep_s0`, `merge_s_s1`; `merge_s2_s1`, `sweep_x6`; `sweep_x5`) and off exact
digit-model runs (`py/drift_events.py`: the X5 resolution and the U/V walls have no Lean sweep theorem); the link
from the tape to these states is not one Lean statement.

Notation for a death: `w y x z v`, x = S1 with left run 0 takes a carry from z (S3 with left run rz, which steps to
S0).  K(y, x) = phase y at that moment (`merge_phase`), so the kind of merger is fixed in advance:

| phase y | wall made | standard again after   | new digits                                          |
|---------|-----------|------------------------|-----------------------------------------------------|
| S3      | `[a]S [0]S0` | 2 more carries at y | y' = [a]S0; z' = [rz-2]S0                            |
| S2      | X6        | 2 more carries at y    | y' = [a]S1; z' = [rz-2]S0; a birth at the bottom    |
| S0      | X5, `[a+1]S` | 2 more carries at y | z swallows y: y' = [a+rz-1]S0; w takes a carry; a birth |
| S1      | U, V      | 2 more carries at y    | z swallows y: y' = [a+rz-1]S0 (only if rz ≥ 3, else the machine halts) |

The theorems below compute K and Δ of every new pair from those of the old pairs. -/

namespace H159355E

structure Dig where
  p : Nat   -- phase 0..3
  r : Nat   -- left run

def ind (p : Nat) : Int := if p ≥ 2 then 1 else 0

def life (d : Dig) : Int := 4 * ((d.r : Int) + ind d.p) + 2 - (d.p : Int)

/-- the drift of neighbours l r -/
def D (l r : Dig) : Int := life r - 4 * life l + (r.p : Int)

/-- the neighbour invariant of l r -/
def K (l r : Dig) : Nat := (l.p + r.r + (if r.p ≥ 2 then 1 else 0)) % 4

/-- One carry into a digit that does not die (an S1 with run 0 dies instead). -/
def carry (d : Dig) : Dig :=
  match d.p with
  | 0 => ⟨1, d.r⟩
  | 1 => ⟨2, d.r - 1⟩
  | 2 => ⟨3, d.r⟩
  | _ => ⟨0, d.r⟩

theorem life_carry (d : Dig) (hp : d.p < 4) (h : d.p = 1 → d.r ≥ 1) : life (carry d) = life d - 1 := by
  rcases d with ⟨p, r⟩
  simp only at hp h
  unfold carry
  match p, hp with
  | 0, _ => simp [life, ind] <;> omega
  | 1, _ => have := h rfl; simp [life, ind] <;> omega
  | 2, _ => simp [life, ind] <;> omega
  | 3, _ => simp [life, ind] <;> omega

/-! ## Births -/

/-- The bottom of the tape: the lowest digit (phase p, run r) and the last run L.  Each sweep carries into the
lowest digit and lengthens L by one; a birth sets p = 1 (the newborn S1) and L = 1. -/
structure Bot where
  p : Nat
  r : Nat
  L : Nat

def bstep (b : Bot) : Bot :=
  match b.p with
  | 0 => ⟨1, b.r, b.L + 1⟩
  | 1 => ⟨2, b.r - 1, b.L + 1⟩
  | 2 => ⟨3, b.r, b.L + 1⟩
  | _ => ⟨0, b.r, b.L + 1⟩

def bok (b : Bot) : Prop := b.p < 4 ∧ (b.L + 3 * b.p) % 4 = 0

theorem bstep_ok (b : Bot) (h : bok b) : bok (bstep b) := by
  rcases b with ⟨p, r, L⟩
  rcases h with ⟨hp, hL⟩
  simp only at hp hL
  unfold bstep
  match p, hp with
  | 0, _ => simp [bok] <;> omega
  | 1, _ => simp [bok] <;> omega
  | 2, _ => simp [bok] <;> omega
  | 3, _ => simp [bok] <;> omega

/-- Right after a birth the bottom is ok (newborn S1, last run 1). -/
theorem born_ok (r : Nat) : bok ⟨1, r, 1⟩ := by simp [bok]

/-- So at the next overflow (lowest digit S3) the last run is 3 mod 4. -/
theorem overflow_L (b : Bot) (h : bok b) (h3 : b.p = 3) : b.L % 4 = 3 := by
  rcases h with ⟨_, hL⟩; rw [h3] at hL; omega

/-- A birth: the old lowest digit x is S0 with run r after the overflow, the newborn is S1 with run L (the old last
run).  K = 3 (the safe kind of merger: after S3) and Δ = 4 L - 16 r - 6. -/
theorem birth (r L : Nat) (hL : L % 4 = 3) :
    K ⟨0, r⟩ ⟨1, L⟩ = 3 ∧ D ⟨0, r⟩ ⟨1, L⟩ = 4 * (L : Int) - 16 * (r : Int) - 6 := by
  constructor
  · simp [K] <;> omega
  · simp [D, life, ind] <;> omega

/-! ## Deaths

`a` is y's left run, `rz` z's left run at x's death (before the carry, z in S3), so Δ(x, z) = 4 rz + 2
(`drift_at_merge` in `lean/Drift.lean`).  z' = [rz-2]S0 is z after the 8 further carries the merger takes; Δ(z', v)
= Δ(z, v) and K(z', v) = K(z, v) for z's right neighbour v, by `carry_drift` and `carry_K`. -/

def x0 : Dig := ⟨1, 0⟩

theorem dxz (rz : Nat) : D x0 ⟨3, rz⟩ = 4 * (rz : Int) + 2 := by simp [D, x0, life, ind] <;> omega

/-- y in S3 (K(y, x) = 3): y' = [a]S0, w unchanged. -/
theorem death_s3 (w : Dig) (a rz : Nat) (hz : rz ≥ 2) :
    K w ⟨0, a⟩ = (K w ⟨3, a⟩ + 3) % 4 ∧ D w ⟨0, a⟩ = D w ⟨3, a⟩ - 4 ∧
    K ⟨0, a⟩ ⟨0, rz - 2⟩ = K x0 ⟨3, rz⟩ ∧
    D ⟨0, a⟩ ⟨0, rz - 2⟩ = D ⟨3, a⟩ x0 + D x0 ⟨3, rz⟩ - 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [K, D, x0, life, ind] <;> omega

/-- y in S2 (K = 2): X6, then y' = [a]S1, w unchanged; a digit is born at the bottom. -/
theorem death_s2 (w : Dig) (a rz : Nat) (hz : rz ≥ 2) :
    K w ⟨1, a⟩ = (K w ⟨2, a⟩ + 3) % 4 ∧ D w ⟨1, a⟩ = D w ⟨2, a⟩ - 4 ∧
    K ⟨1, a⟩ ⟨0, rz - 2⟩ = (K x0 ⟨3, rz⟩ + 1) % 4 ∧
    D ⟨1, a⟩ ⟨0, rz - 2⟩ = D ⟨2, a⟩ x0 + D x0 ⟨3, rz⟩ + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [K, D, x0, life, ind] <;> omega

/-- When z swallows y (X5 and U), y' = [a + rz - 1]S0 is z' with a longer left run, so towards z's right
neighbour v it has the same K and a drift smaller by 16 (a + 1). -/
theorem swallow_right (v : Dig) (a rz : Nat) (hz : rz ≥ 2) :
    K ⟨0, a + rz - 1⟩ v = K ⟨0, rz - 2⟩ v ∧
    D ⟨0, a + rz - 1⟩ v = D ⟨0, rz - 2⟩ v - 16 * ((a : Int) + 1) := by
  constructor
  · simp [K]
  · simp [D, life, ind] <;> omega

/-- y in S0 (K = 0): X5, `[a+1]S`, then z swallows y and w takes one carry; a digit is born at the bottom. -/
theorem death_s0 (w v : Dig) (a rz : Nat) (hz : rz ≥ 2) (hw : w.p < 4) (hw1 : w.p = 1 → w.r ≥ 1) :
    K (carry w) ⟨0, a + rz - 1⟩ = (K w ⟨0, a⟩ + rz) % 4 ∧
    D (carry w) ⟨0, a + rz - 1⟩ = D w ⟨0, a⟩ + D x0 ⟨3, rz⟩ - 2 ∧
    D ⟨0, a + rz - 1⟩ v = D ⟨0, a⟩ x0 + D ⟨0, rz - 2⟩ v - 10 := by
  have hl := life_carry w hw hw1
  rcases w with ⟨pw, rw⟩
  simp only at hw hw1 hl
  refine ⟨?_, ?_, ?_⟩
  · unfold carry; simp only [K]
    match pw, hw with
    | 0, _ => simp <;> omega
    | 1, _ => simp <;> omega
    | 2, _ => simp <;> omega
    | 3, _ => simp <;> omega
  · simp only [D] at *; rw [hl]; simp [x0, life, ind] <;> omega
  · simp [D, x0, life, ind] <;> omega

/-- y in S1 (K = 1): U, then V; if z still has a run (rz ≥ 3) z swallows y and w is unchanged.  This is the only
merger that can halt (merger table: when rz ≤ 2, i.e. Δ(x, z) ∈ {2, 6, 10}). -/
theorem death_s1 (w v : Dig) (a rz : Nat) (hz : rz ≥ 2) :
    K w ⟨0, a + rz - 1⟩ = (K w ⟨1, a⟩ + rz - 1) % 4 ∧
    D w ⟨0, a + rz - 1⟩ = D w ⟨1, a⟩ + D x0 ⟨3, rz⟩ - 6 ∧
    D ⟨0, a + rz - 1⟩ v = D ⟨1, a⟩ x0 + D ⟨0, rz - 2⟩ v - 14 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [K] <;> omega
  · simp [D, x0, life, ind] <;> omega
  · simp [D, x0, life, ind] <;> omega

end H159355E
