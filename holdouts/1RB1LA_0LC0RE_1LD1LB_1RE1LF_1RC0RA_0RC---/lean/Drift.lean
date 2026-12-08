/-! # 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---: the drift Δ of two neighbouring digits

Abstract digit model (no tape), as in `lean/Invariant.lean`: two neighbouring digits `x z` (x left of z, so z is
nearer the head and counts faster), with phases S0..S3 = 0..3 and their left runs `rx`, `rz`.  A carry arrives at z
from below; z steps S0 → S1 → S2 → S3 → S0, losing one from its left run at S1 → S2, and at S3 → S0 it passes a carry
to x, which steps the same way.  These are the rules of `sweep_s0`, `sweep_s1`, `sweep_s2` and the chain part of
every sweep in `lean/Sweeps.lean`.  The two merge cases (z, or x when the carry reaches it, in S1 with left run 0)
are left out: there the pair ends.

`life p r = 4 (r + [p ≥ 2]) + 2 - p` is the number of carries a digit takes until its own merge.  The drift

    Δ = life z - 4 · life x + phase z

does not change while both digits live (`carry_drift`, `iter_drift`).  It is the number of carries z still has
to live at the moment x merges: when x merges (z was S3 and passes the carry to x in S1 with run 0), z is left as
S0 with left run rz and Δ = 4 rz + 2 (`drift_at_merge`).

Why this matters (merger table, `wc4-merger` notes): every halt of the machine seen in 15,960 symbolic merger runs
goes through the wall U = `11000`, made when x merges after an S1 (K = 1 in `lean/Invariant.lean`), and the U can
only lead to a halt when z's left run at that moment is 0, 1 or 2, i.e. Δ ∈ {2, 6, 10}.  Both K and Δ are fixed when
the three digits become neighbours. -/

namespace H159355D

structure Tri where
  px : Nat
  rx : Nat
  pz : Nat
  rz : Nat

def ind (p : Nat) : Int := if p ≥ 2 then 1 else 0

def life (p r : Nat) : Int := 4 * ((r : Int) + ind p) + 2 - (p : Int)

def drift (s : Tri) : Int := life s.pz s.rz - 4 * life s.px s.rx + (s.pz : Int)

/-- A carry arrives at z; `none` when z or x merges. -/
def carry (s : Tri) : Option Tri :=
  match s.pz with
  | 0 => some { s with pz := 1 }
  | 1 => if s.rz = 0 then none else some { s with pz := 2, rz := s.rz - 1 }
  | 2 => some { s with pz := 3 }
  | _ =>
    match s.px with
    | 0 => some { s with pz := 0, px := 1 }
    | 1 => if s.rx = 0 then none else some { s with pz := 0, px := 2, rx := s.rx - 1 }
    | 2 => some { s with pz := 0, px := 3 }
    | _ => some { s with pz := 0, px := 0 }

def ok (s : Tri) : Prop := s.px < 4 ∧ s.pz < 4

theorem carry_ok (s t : Tri) (hs : ok s) (h : carry s = some t) : ok t := by
  rcases s with ⟨px, rx, pz, rz⟩
  rcases hs with ⟨hx, hz⟩
  simp only at hx hz
  unfold carry at h
  simp only at h
  match pz, hz with
  | 0, _ => simp at h; subst h; simp [ok]; omega
  | 1, _ =>
    by_cases hr : rz = 0
    · simp [hr] at h
    · simp [hr] at h; subst h; simp [ok]; omega
  | 2, _ => simp at h; subst h; simp [ok]; omega
  | 3, _ =>
    match px, hx with
    | 0, _ => simp at h; subst h; simp [ok]
    | 1, _ =>
      by_cases hr : rx = 0
      · simp [hr] at h
      · simp [hr] at h; subst h; simp [ok]
    | 2, _ => simp at h; subst h; simp [ok]
    | 3, _ => simp at h; subst h; simp [ok]

theorem carry_drift (s t : Tri) (hs : ok s) (h : carry s = some t) : drift t = drift s := by
  rcases s with ⟨px, rx, pz, rz⟩
  rcases hs with ⟨hx, hz⟩
  simp only at hx hz
  unfold carry at h
  simp only at h
  match pz, hz with
  | 0, _ => simp at h; subst h; simp [drift, life, ind]; omega
  | 1, _ =>
    by_cases hr : rz = 0
    · simp [hr] at h
    · simp [hr] at h; subst h; simp [drift, life, ind]; omega
  | 2, _ => simp at h; subst h; simp [drift, life, ind]; omega
  | 3, _ =>
    match px, hx with
    | 0, _ => simp at h; subst h; simp [drift, life, ind]; omega
    | 1, _ =>
      by_cases hr : rx = 0
      · simp [hr] at h
      · simp [hr] at h; subst h; simp [drift, life, ind]; omega
    | 2, _ => simp at h; subst h; simp [drift, life, ind]; omega
    | 3, _ => simp at h; subst h; simp [drift, life, ind]; omega

/-- Δ is the same along any number of carries without a merge. -/
theorem iter_drift (n : Nat) : ∀ (s t : Tri), ok s →
    Nat.repeat (fun o => o.bind carry) n (some s) = some t → drift t = drift s ∧ ok t := by
  induction n with
  | zero => intro s t hs h; simp [Nat.repeat] at h; subst h; exact ⟨rfl, hs⟩
  | succ n ih =>
    intro s t hs h
    simp only [Nat.repeat] at h
    cases hm : Nat.repeat (fun o => o.bind carry) n (some s) with
    | none => simp [hm] at h
    | some u =>
      simp [hm] at h
      have ⟨hu, hok⟩ := ih s u hs hm
      exact ⟨by rw [carry_drift u t hok h, hu], carry_ok u t hok h⟩

/-- x merges (z in S3 passes the carry to x in S1 with left run 0): z is left as S0 with its run rz, and
Δ = 4 rz + 2.  So z's run at x's merge is 0, 1 or 2 exactly when Δ is 2, 6 or 10. -/
theorem drift_at_merge (rz : Nat) : drift ⟨1, 0, 3, rz⟩ = 4 * (rz : Int) + 2 := by
  simp [drift, life, ind]; omega

end H159355D
