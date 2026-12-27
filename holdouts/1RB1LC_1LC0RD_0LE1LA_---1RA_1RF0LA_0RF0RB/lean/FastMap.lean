import BlockMap

/-!
# The block map with its two repeated moves done at once

* `sweeps`: a block `1^(4q+y)` with `y` odd, met by E over a 00 gap, loses four 1s a sweep, one to the left and three
  to the next block;
* `drain`: at the left end of the tape an even first block empties into the second one, three 1s for two.

`fnext` uses them where it can and `next` elsewhere (`fnext_sound`).  With each move comes a number of steps it takes at
least, so a run of `fnext` gives a bound on the time without a halt (`runs_of_frun`).  Hand-written.
-/

namespace H96840

open TM

theorem next2 {f g h : Fr} (h1 : next f = some g) (h2 : next g = some h) : Rch 2 f.cfg h.cfg :=
  (next_sound h1).seq (next_sound h2)

/-- One sweep. -/
theorem sweep1 (x y z : Nat) (L R : List Nat) (hy : y % 2 = 1) :
    Rch 1 (Fr.e (x :: L) (0 :: (y + 4) :: 0 :: z :: R)).cfg (Fr.e ((x + 1) :: L) (0 :: y :: 0 :: (z + 3) :: R)).cfg := by
  have a1 : next (.e (x :: L) (0 :: (y + 4) :: 0 :: z :: R)) = some (.f ((x + 1) :: L) (0 :: (y + 4) :: 0 :: z :: R)) := rfl
  have a2 : next (.f ((x + 1) :: L) (0 :: (y + 4) :: 0 :: z :: R)) = some (.f (0 :: (x + 1) :: L) ((y + 4) :: 0 :: z :: R)) := rfl
  have a3 : next (.f (0 :: (x + 1) :: L) ((y + 4) :: 0 :: z :: R)) = some (.a (0 :: 0 :: (x + 1) :: L) ((y + 2) :: 0 :: z :: R)) := rfl
  have a4 : next (.a (0 :: 0 :: (x + 1) :: L) ((y + 2) :: 0 :: z :: R)) = some (.c ((0 + y + 1) :: 0 :: (x + 1) :: L) ((z + 3) :: R)) := rfl
  have a5 : next (.c ((0 + y + 1) :: 0 :: (x + 1) :: L) ((z + 3) :: R)) = some (.c (0 :: (x + 1) :: L) (y :: 0 :: (z + 3) :: R)) := by
    show some (land (0 + y) (0 :: (x + 1) :: L) ((0 + y) :: 0 :: (z + 3) :: R)) = _
    rw [Nat.zero_add, land, ite_eq_right (by omega)]
  have a6 : next (.c (0 :: (x + 1) :: L) (y :: 0 :: (z + 3) :: R)) = some (.e ((x + 1) :: L) (0 :: y :: 0 :: (z + 3) :: R)) := rfl
  exact ((next2 a1 a2).seq ((next2 a3 a4).seq (next2 a5 a6))).le (by omega)

theorem sweeps (y : Nat) (L R : List Nat) (hy : y % 2 = 1) : ∀ (q x z : Nat),
    Rch q (Fr.e (x :: L) (0 :: (y + 4 * q) :: 0 :: z :: R)).cfg (Fr.e ((x + q) :: L) (0 :: y :: 0 :: (z + 3 * q) :: R)).cfg
  | 0, _, _ => Rch.of (m := 0) rfl
  | q + 1, x, z => by
    have h1 := sweep1 x (y + 4 * q) z L R (by omega)
    have h2 := sweeps y L R hy q (x + 1) (z + 3)
    rw [show x + 1 + q = x + (q + 1) by omega, show z + 3 + 3 * q = z + 3 * (q + 1) by omega] at h2
    exact (h1.seq h2).le (by omega)

/-- Two 1s of the first block become three of the second. -/
theorem drain1 (v z : Nat) (R : List Nat) (hv : v % 2 = 0) :
    Rch 1 (Fr.a [] ((v + 2) :: 0 :: z :: R)).cfg (Fr.a [] (v :: 0 :: (z + 3) :: R)).cfg := by
  have a1 : next (.a [] ((v + 2) :: 0 :: z :: R)) = some (.c [0 + v + 1] ((z + 3) :: R)) := rfl
  have a2 : next (.c [0 + v + 1] ((z + 3) :: R)) = some (.a [] (v :: 0 :: (z + 3) :: R)) := by
    show some (land (0 + v) [] ((0 + v) :: 0 :: (z + 3) :: R)) = _
    rw [Nat.zero_add, land, ite_eq_left hv]
  exact (next2 a1 a2).le (by omega)

theorem drain (R : List Nat) : ∀ (q z : Nat),
    Rch q (Fr.a [] ((2 * q) :: 0 :: z :: R)).cfg (Fr.a [] (0 :: 0 :: (z + 3 * q) :: R)).cfg
  | 0, _ => Rch.of (m := 0) rfl
  | q + 1, z => by
    have h1 := drain1 (2 * q) z R (by omega)
    have h2 := drain R q (z + 3)
    rw [show z + 3 + 3 * q = z + 3 * (q + 1) by omega] at h2
    exact (h1.seq h2).le (by omega)

theorem e_pad (L R : List Nat) :
    (Fr.e L (0 :: R)).cfg = (Fr.e (hd L :: L.tail) (0 :: hd R :: hd R.tail :: hd R.tail.tail :: R.tail.tail.tail)).cfg := by
  simp only [Fr.cfg, blk_cons, ← blk_ht]

theorem a_pad (R : List Nat) :
    (Fr.a [] R).cfg = (Fr.a [] (hd R :: hd R.tail :: hd R.tail.tail :: R.tail.tail.tail)).cfg := by
  simp only [Fr.cfg, blk_cons, ← blk_ht]

/-- The accelerated map, with a lower bound for the number of machine steps. -/
def fnext : Fr → Option (Fr × Nat)
  | .e L (0 :: R) =>
    if hd R % 2 = 1 ∧ 5 ≤ hd R ∧ hd R.tail = 0 then
      let q := (hd R - 1) / 4
      some (.e ((hd L + q) :: L.tail) (0 :: (hd R - 4 * q) :: 0 :: (hd R.tail.tail + 3 * q) :: R.tail.tail.tail), q)
    else some (.f ((hd L + 1) :: L.tail) (0 :: R), 1)
  | .a [] R =>
    if hd R % 2 = 0 ∧ 2 ≤ hd R ∧ hd R.tail = 0 then
      let q := hd R / 2
      some (.a [] (0 :: 0 :: (hd R.tail.tail + 3 * q) :: R.tail.tail.tail), q)
    else (next (.a [] R)).map fun g => (g, 1)
  | f => (next f).map fun g => (g, 1)

theorem fnext_of_next {f g : Fr} {n : Nat} (h : ((next f).map fun g => (g, 1)) = some (g, n)) : Rch n f.cfg g.cfg := by
  cases e : next f with
  | none => rw [e] at h; cases h
  | some g' => rw [e] at h; cases h; exact next_sound e

theorem fnext_sound {f g : Fr} {n : Nat} (h : fnext f = some (g, n)) : Rch n f.cfg g.cfg := by
  unfold fnext at h
  split at h
  · rename_i L R
    split at h
    · rename_i hc
      cases h
      rw [e_pad L R, hc.2.2]
      have := sweeps (hd R - 4 * ((hd R - 1) / 4)) L.tail R.tail.tail.tail (by omega) ((hd R - 1) / 4) (hd L) (hd R.tail.tail)
      rwa [show hd R - 4 * ((hd R - 1) / 4) + 4 * ((hd R - 1) / 4) = hd R by omega] at this
    · exact fnext_of_next (f := .e L (0 :: R)) h
  · rename_i R
    split at h
    · rename_i hc
      cases h
      rw [a_pad R, hc.2.2]
      have := drain R.tail.tail.tail (hd R / 2) (hd R.tail.tail)
      rwa [show 2 * (hd R / 2) = hd R by omega] at this
    · exact fnext_of_next h
  · exact fnext_of_next h

/-- `k` accelerated moves; `t` adds up the steps. -/
def frun : Nat → Fr → Nat → Option (Fr × Nat)
  | 0, f, t => some (f, t)
  | k + 1, f, t =>
    match fnext f with
    | none => none
    | some (g, n) => frun k g (t + n)

theorem frun_sound : ∀ (k : Nat) {f g : Fr} {t t' : Nat}, frun k f t = some (g, t') → ∃ n, t' = t + n ∧ Rch n f.cfg g.cfg
  | 0, f, g, t, t', h => by cases h; exact ⟨0, rfl, Rch.of (m := 0) rfl⟩
  | k + 1, f, g, t, t', h => by
    unfold frun at h
    split at h
    · cases h
    · rename_i g' n h1
      obtain ⟨m, h2, h3⟩ := frun_sound k h
      exact ⟨n + m, by omega, (fnext_sound h1).seq h3⟩

/-- `k` moves are defined and take at least `T` steps. -/
def reaches (k T : Nat) : Bool :=
  match frun k (.a [] []) 0 with
  | none => false
  | some (_, t) => decide (T ≤ t)

theorem runs_of_reaches {k T : Nat} (h : reaches k T = true) : ∃ c, steps T init = some c := by
  unfold reaches at h
  split at h
  · cases h
  · rename_i g t e
    obtain ⟨n, h1, m, hm, h2⟩ := frun_sound k e
    rw [init_cfg] at h2
    have h3 : T ≤ t := of_decide_eq_true h
    have h4 : T + (m - T) = m := by omega
    rw [← h4] at h2
    exact steps_le trans h2

/-- No halt in the first `2^124` steps, by the kernel. -/
theorem runs_kernel : ∃ c, steps (2 ^ 124) init = some c := runs_of_reaches (k := 20000) (by decide +kernel)

end H96840
