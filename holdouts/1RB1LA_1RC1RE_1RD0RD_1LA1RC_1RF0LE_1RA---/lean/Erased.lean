import LongString
import Pattern

/-!
# A packet that erases a long run: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written, for runs of any length.  Some packets reach the run 1^(6 n + 7) of a block of n words in state E, and then the head sweeps the whole run away.  The run is now a gap of its own.
The head turns behind it and makes ordinary trips on the string there, 4 cells for each trip, until this gap is full.  Then it goes back to where it came from.

* `erase_run`: one packet that erases a run does what about a quarter as many ordinary packets as the run has cells do to the string behind the run.
* `ErC`, `erase_life`: a certificate for a string in front of such a run, for all n, and any tape behind it that answers these packets.
* `erase_two`: the same for a packet that erases two runs with a digit between them.
* `ErN`, `erase_next`: the same with the next long run behind it, and nothing is asked: the packet comes back, and a part of the next run is still there.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

def isE (o : Option (LR St)) (r : List Bool) : Bool := match o with
  | some (.exL _ r' .E) => r' == r
  | _ => false

theorem z1_rep (n : Nat) (R : Tape) : rep n [false] R = z1 n R := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

theorem ones_erase (n : Nat) (L R : Tape) : ∃ s, steps s (lcfg (rep n [true] L) R .E) = some (lcfg L (z1 n R) .E) := by
  have h := cross_ml (δ := trans) (s := 1) (q := .E) (u := []) (w := [true]) (v := [false]) (fun _ _ => rfl) n L R
  rw [← z1_rep]; exact ⟨_, h⟩

/-- **The packet that erases a run.**  S0: the string in front of the run.  c :: G: the string behind it, where the head turns and leaves the string X at a checkpoint, a cells into the new gap.
Then t trips on X fill the gap up to 4 + z cells.  R1: what stands right of the new gap.  F: what stands left of the head when it is back; on the way it may send more packets to the string behind (`Resp`). -/
theorem erase_run {S0 R1 G X F : List Bool} {c : Bool} {a z b : Nat} {as : List Nat} (h1 : isE (lrun trans 20000 0 S0 pk .E) R1 = true)
    (h2 : runG .D 0 [] G (c :: Fz a) .E = some (tailD ++ X)) (h3 : runG .D b as tailD (Fz (4 + z) ++ R1) .D = some F)
    {t : Nat} {Y Z1 Z : Tape} (hy : Trips t (app X Y) Z1) (hr : Resp as b Z1 Z) :
    V (app S0 (rep (a + (4 * t + 4 + z)) [true] (app (c :: G) Y))) (app F Z) := by
  intro R
  unfold isE at h1; split at h1
  · rename_i n1 r' e1
    have hr' := eq_of_beq h1; subst hr'
    have s1 := lrun_sound trans 20000 0 _ _ _ _ e1 (rep (a + (4 * t + 4 + z)) [true] (app (c :: G) Y)) R
    obtain ⟨n2, s2⟩ := ones_erase (a + (4 * t + 4 + z)) (app (c :: G) Y) (app r' R)
    obtain ⟨n3, s3⟩ := runG_sound _ _ _ _ _ _ _ h2 (Y := Y) (Y' := Y) rfl (z1 (4 * t + 4 + z) (app r' R))
    have e3 : app (c :: Fz a) (z1 (4 * t + 4 + z) (app r' R)) = cons c (z1 (a + (4 * t + 4 + z)) (app r' R)) := by
      show cons c (app (Fz a) _) = _
      rw [app_Fz, z1_add]
    rw [e3, ← app_app] at s3
    obtain ⟨n4, -, s4⟩ := gap_trips hy z (app r' R)
    obtain ⟨n5, s5⟩ := runG_sound _ _ _ _ _ _ _ h3 hr R
    rw [← app_app, app_Fz] at s5
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5⟩
  · cases h1

/-! ## Certificates, for all block lengths -/

/-- What happens when the new gap is almost full: the packets that go to the string behind, and the string that is left. -/
structure Meet where
  as : List Nat
  b : Nat
  F : List Bool

def Meet.ok (v : Meet) (R : List Bool) (z : Nat) : Bool := runG .D v.b v.as tailD (Fz (4 + z) ++ R) .D == some v.F

/-- F: the string in front of the run; the program p leads to uL ++ S with 8 cells of the run, and the next packet leaves it in state E.  R: what is then right of the run.  c :: G: the string behind the
run, X: the string that the head leaves there when it has turned.  v0, v1: the end for even and for odd n. -/
structure ErC where
  F : List Bool
  p : List Op
  S : List Bool
  R : List Bool
  c : Bool
  G : List Bool
  X : List Bool
  v0 : Meet
  v1 : Meet

def ErC.ok (C : ErC) : Bool := C.p.all quiet && exec C.p (C.F ++ Os 8) == some (uL ++ C.S) && isE (lrun trans 20000 0 C.S pk .E) C.R &&
  runG .D 0 [] C.G (C.c :: Fz 20) .E == some (tailD ++ C.X) && C.v0.ok C.R 3 && C.v1.ok C.R 1

/-- The trips that fill the gap, for a block of n words, and what is left of the cells. -/
def fill (n : Nat) : Nat := (6 * n - 26) / 4
def ErC.meet (C : ErC) (n : Nat) : Meet := if n % 2 = 0 then C.v0 else C.v1

/-- **The packet that erases the run of a block of n words**, for every n from 5 on.  If the tape behind the run answers `fill n` ordinary packets and the few packets of the end, then the packet comes back.
What it has done to the tape behind is just that. -/
theorem erase_life {C : ErC} (h : C.ok = true) {n : Nat} (hn : 5 ≤ n) {Y Z1 Z : Tape} (hy : Trips (fill n) (app C.X Y) Z1) (hr : Resp (C.meet n).as (C.meet n).b Z1 Z) :
    ∃ f, Row (levs C.p) f ∧ Trips (cost C.p + 4 ^ levs C.p) (app C.F (rep (6 * n + 7) [true] (app (C.c :: C.G) Y))) (f (app (C.meet n).F Z)) := by
  simp only [ErC.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have key : ∃ z, 6 * n + 7 = 8 + (20 + (4 * fill n + 4 + z)) ∧ runG .D (C.meet n).b (C.meet n).as tailD (Fz (4 + z) ++ C.R) .D = some (C.meet n).F := by
    unfold ErC.meet fill
    split
    · exact ⟨3, by omega, eq_of_beq h5⟩
    · exact ⟨1, by omega, eq_of_beq h6⟩
  obtain ⟨z, hz, h7⟩ := key
  obtain ⟨f1, r1, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (20 + (4 * fill n + 4 + z)) [true] (app (C.c :: C.G) Y)))
  obtain ⟨f2, r2, k2⟩ := r1.trips (Trips.one ⟨_, (app_app ..).symm, erase_run h3 h4 h7 hy hr⟩)
  refine ⟨f2, r2, ?_⟩
  rw [hz, rep_add, ← app_ones, app_app]
  rw [Nat.mul_one] at k2
  exact Trips.add k1 k2

/-! ## Two runs at once -/

/-- The cells between the runs of two swept digits. -/
def sepT : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true, false]

/-- The sweep in state E goes on over these cells, and leaves the marks of a swept digit. -/
theorem sep_erase (L R : Tape) : ∃ s, steps s (lcfg (app sepT L) (z1 17 R) .E) = some (lcfg L (z1 3 (app mk27 R)) .E) := by
  have h : isE (lrun trans 20000 0 (sepT.drop 1) (false :: Fz 17) .E) (Fz 3 ++ mk27) = true := by decide +kernel
  unfold isE at h; split at h
  · rename_i n r' e
    have hr := eq_of_beq h; subst hr
    have := lrun_sound trans 20000 0 _ _ _ _ e L R
    rw [← app_app, app_Fz] at this
    have e2 : app (false :: Fz 17) R = cons false (z1 17 R) := by show cons false (app (Fz 17) R) = _; rw [app_Fz]
    rw [e2] at this
    exact ⟨_, this⟩
  · cases h

/-- The swept digit between the runs, for even and for odd m. -/
def digitOf (m : Nat) : Nat × List Bool × List Bool × Nat := if m % 2 = 0 then (6, m6, x6, 2) else (4, m4, x4, 1)

/-- The packets that the tape behind both runs answers: for the second gap, for the digit, and for the first gap. -/
def fill2 (n m : Nat) : Nat := (6 * m - 14) / 4 + (2 + ((digitOf m).2.2.2 + (fill n - 4)))

/-- **A packet that erases two runs**, of blocks of n and m words, with one digit between them.  The two runs become two gaps.  The head fills the second gap with trips on the string behind both runs, goes over
the digit, fills the first gap, and goes back.  The digit stays as one of the two inert strings x4 and x6. -/
theorem erase_two {C : ErC} (h : C.ok = true) {n m : Nat} (hn : 7 ≤ n) (hm : 4 ≤ m) (hb : (C.meet n).b = 0) (ha : (C.meet n).as.all (· == 1) = true)
    {Y Z : Tape} (hy : Trips (fill2 n m + (C.meet n).as.length) (app C.X Y) Z) :
    ∃ f, Row (levs C.p) f ∧ Trips (cost C.p + 4 ^ levs C.p) (app C.F (rep (6 * n + 7) [true] (app sepT (rep (6 * m + 7) [true] (app (C.c :: C.G) Y)))))
      (f (app (C.meet n).F (app (digitOf m).2.2.1 Z))) := by
  simp only [ErC.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  -- the cells of the first gap
  have key : ∃ z, 6 * n - 21 = 4 * fill n + 4 + z ∧ runG .D (C.meet n).b (C.meet n).as tailD (Fz (4 + z) ++ C.R) .D = some (C.meet n).F := by
    unfold ErC.meet fill
    split
    · exact ⟨3, by omega, eq_of_beq h5⟩
    · exact ⟨1, by omega, eq_of_beq h6⟩
  obtain ⟨z, hz, h7⟩ := key
  rw [hb] at h7
  -- the cells of the second gap
  have hD : digitOf m ∈ digits := by unfold digitOf; split <;> simp [digits]
  have d1 : ∃ y, (digitOf m).1 = 4 + y ∧ 6 * m + 10 = 20 + (4 * ((6 * m - 14) / 4) + 4 + y) := by
    unfold digitOf
    split
    · exact ⟨2, rfl, by omega⟩
    · exact ⟨0, rfl, by omega⟩
  obtain ⟨y, d1, d2⟩ := d1
  obtain ⟨j, hj⟩ : ∃ j, fill n = 4 + j := ⟨fill n - 4, by unfold fill; omega⟩
  unfold fill2 at hy
  rw [hj, Nat.add_sub_cancel_left] at hy
  rw [hj] at hz
  generalize digitOf m = D at *
  generalize (6 * m - 14) / 4 = t1 at *
  rw [Nat.add_assoc] at hy
  obtain ⟨X1, y1, hy⟩ := hy.split
  rw [Nat.add_assoc] at hy
  obtain ⟨X2, y2, hy⟩ := hy.split
  -- the packet
  have big : V (app C.S (rep (6 * n - 1) [true] (app sepT (rep (6 * m + 7) [true] (app (C.c :: C.G) Y))))) (app (C.meet n).F (app D.2.2.1 Z)) := by
    intro R
    unfold isE at h3; split at h3
    · rename_i n1 r' e1
      have hr' := eq_of_beq h3; subst hr'
      have s1 := lrun_sound trans 20000 0 _ _ _ _ e1 (rep (6 * n - 1) [true] (app sepT (rep (6 * m + 7) [true] (app (C.c :: C.G) Y)))) R
      obtain ⟨n2, s2⟩ := ones_erase (6 * n - 1) (app sepT (rep (6 * m + 7) [true] (app (C.c :: C.G) Y))) (app C.R R)
      have hz1 : z1 (6 * n - 1) (app C.R R) = z1 17 (z1 3 (z1 (6 * n - 21) (app C.R R))) := by rw [z1_add 3, z1_add 17]; congr 1; omega
      rw [hz1] at s2
      obtain ⟨n3, s3⟩ := sep_erase (rep (6 * m + 7) [true] (app (C.c :: C.G) Y)) (z1 3 (z1 (6 * n - 21) (app C.R R)))
      obtain ⟨n4, s4⟩ := ones_erase (6 * m + 7) (app (C.c :: C.G) Y) (z1 3 (app mk27 (z1 3 (z1 (6 * n - 21) (app C.R R)))))
      rw [z1_add (6 * m + 7) 3, show 6 * m + 7 + 3 = 20 + (4 * t1 + 4 + y) from d2] at s4
      obtain ⟨n5, s5⟩ := runG_sound _ _ _ _ _ _ _ h4 (Y := Y) (Y' := Y) rfl (z1 (4 * t1 + 4 + y) (app mk27 (z1 3 (z1 (6 * n - 21) (app C.R R)))))
      have e5 : ∀ T, app (C.c :: Fz 20) (z1 (4 * t1 + 4 + y) T) = cons C.c (z1 (20 + (4 * t1 + 4 + y)) T) := by
        intro T
        show cons C.c (app (Fz 20) _) = _
        rw [app_Fz, z1_add 20]
      rw [e5, ← app_app] at s5
      obtain ⟨n6, -, s6⟩ := gap_trips y1 y (app mk27 (z1 3 (z1 (6 * n - 21) (app C.R R))))
      obtain ⟨n7, s7⟩ := runG_sound _ _ _ _ _ _ _ (mark_run D hD) (resp_ones [1, 1] rfl y2) (z1 (6 * n - 21) (app C.R R))
      rw [← app_app, ← app_app, app_Fz, app_Fz, ← app_app, d1] at s7
      have y5 := digit_calm hD (j := j + (C.meet n).as.length) (by rwa [← Nat.add_assoc])
      rw [← Nat.add_assoc] at y5
      obtain ⟨X3, y3, y4⟩ := y5.split
      obtain ⟨n8, -, s8⟩ := gap_trips y3 z (app C.R R)
      rw [← hz] at s8
      obtain ⟨n9, s9⟩ := runG_sound _ _ _ _ _ _ _ h7 (resp_ones _ ha y4) R
      rw [← app_app, app_Fz] at s9
      have k1 := steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4
      have k2 := steps_seq trans k1 s5
      have k3 := steps_seq trans k2 s6
      have k4 := steps_seq trans k3 s7
      have k5 := steps_seq trans k4 s8
      exact ⟨_, steps_seq trans k5 s9⟩
    · cases h3
  obtain ⟨f1, r1, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (6 * n - 1) [true] (app sepT (rep (6 * m + 7) [true] (app (C.c :: C.G) Y)))))
  obtain ⟨f2, r2, k2⟩ := r1.trips (Trips.one ⟨_, (app_app ..).symm, big⟩)
  refine ⟨f2, r2, ?_⟩
  rw [show 6 * n + 7 = 8 + (6 * n - 1) by omega, rep_add, ← app_ones, app_app]
  rw [Nat.mul_one] at k2
  exact Trips.add k1 k2

/-! ## With the next run behind it -/

/-- The packets of the end take one word each. -/
def Meet.plain (v : Meet) : Bool := v.b == 0 && v.as.all (· == 1) && decide (v.as.length ≤ 8)

/-- A certificate for the string in front of the run, and one for the string X in front of the next run. -/
structure ErN where
  E : ErC
  N : OneC

def ErN.ok (C : ErN) : Bool := C.E.ok && C.N.long && C.N.F == C.E.X

/-- **The packet comes back, and a part of the next run is still there.**  The run has a block of n words, the next one a block of m words, and m is about n / 4 or more.  Then the packet erases the first
run and goes back.  (For some strings and one parity of n the end asks for other words, then `plain` is false.)  The string Z that it leaves behind the string `(C.E.meet n).F` answers more packets, and after them there are still words of the next run. -/
theorem erase_next {C : ErN} (h : C.ok = true) {n m : Nat} (hp : (C.E.meet n).plain = true) (hn : 5 ≤ n) (hm : 1000 ≤ m) (hnm : n ≤ 4 * m + 600) (Y : Tape) :
    ∃ f Z g v u j, Row (levs C.E.p) f ∧
      Trips (cost C.E.p + 4 ^ levs C.E.p) (app C.E.F (rep (6 * n + 7) [true] (app (C.E.c :: C.E.G) (rep (6 * m + 7) [true] (app [false, true, false] Y)))))
        (f (app (C.E.meet n).F Z)) ∧
      1 ≤ j ∧ Row v g ∧ 7 * m ≤ fill n + 8 + u ∧ Trips u Z (g (app C.N.T.A (rep j tn (app (Os 6) Y)))) := by
  simp only [ErN.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h4⟩, h5⟩ := h
  simp only [Meet.plain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  obtain ⟨⟨p1, p2⟩, p3⟩ := hp
  obtain ⟨t, v, g, j, ht, hj, hg, k⟩ := one_long h4 hm Y
  rw [h5] at k
  have hf : fill n ≤ 6 * m + 900 := by unfold fill; omega
  obtain ⟨u, rfl⟩ : ∃ u, t = fill n + ((C.E.meet n).as.length + u) := ⟨t - fill n - (C.E.meet n).as.length, by omega⟩
  obtain ⟨Z1, k1, k2⟩ := k.split
  obtain ⟨Z, k2, k3⟩ := k2.split
  obtain ⟨f, r, k4⟩ := erase_life h1 hn k1 (by rw [p1]; exact resp_ones _ p2 k2)
  exact ⟨f, Z, g, v, u, j, r, k4, hj, hg, by omega, k3⟩

end H60438

#print axioms H60438.erase_life
#print axioms H60438.erase_two
#print axioms H60438.erase_next
