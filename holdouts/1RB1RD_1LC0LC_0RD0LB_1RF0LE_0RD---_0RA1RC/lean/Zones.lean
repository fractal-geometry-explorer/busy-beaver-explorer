import Sea

/-!
# The zone half: a halt needs more than `R` copy bits in a row

`Sea.lean` reduces a round trip to two things: the slots become their running parities (`u ↦ u / (1 + z)`), and the zone
moves by one bit, the mode in which the sweep meets it (`trip`).  Mode `false` is *copy*, `true` is *cycle*.

Here the run is followed one round trip at a time with the zones taken from a checked table (`Tab.ok`), together with
the number `r` of copy bits in a row so far (`mstep`).  A second check (`closed`) gives each zone an age, the fewest copy
bits in a row with which it can come up, and says: from every zone a cycle bit leads to a zone of age 0, and from every
zone of age below `R` a copy bit leads to a zone at most one older.  Then the run of `mstep` can only stop at a round
trip that would bring the `(R+1)`-th copy bit in a row, and while it goes on the machine makes more and more steps.

**`halt_needs_copies`**: if the machine halts, its run from the start reaches a round-trip configuration after `R` copy
bits in a row whose next bit is a copy bit too.  Which bits come is up to the slots (the Pascal triangle mod 2 of the
bulk); this theorem is the zone half of the conditional result.
-/

namespace Sea

open TM

variable {Q : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {d : Dat Q}

/-- The mode in which the sweep meets the zone: the last running parity. -/
def bit (u n : Nat) : Bool := D 1 u.testBit (n - 1)

/-- The slots after a round trip, with the appended slots `T` (`e` of them) on top. -/
def nextU (u n T : Nat) : Nat := ul n 1 n u ||| (T <<< n)

/-- A state of the run: the zone (by its place in the table), the slots, their number (two bits for the right end
included), and the number of copy bits in a row. -/
structure ZS where
  i : Nat
  u : Nat
  n : Nat
  r : Nat

/-- One round trip; `none` if it would be the `(R+1)`-th copy bit in a row, or if the table has no move. -/
def mstep (t : Tab) (R : Nat) (s : ZS) : Option ZS :=
  if bit s.u s.n = false ∧ R ≤ s.r then none else
  match t.get s.i (bit s.u s.n) with
  | none => none
  | some (j, T, e) => some ⟨j, nextU s.u s.n T, s.n + e, if bit s.u s.n then 0 else s.r + 1⟩

def mrun (t : Tab) (R : Nat) (s : ZS) : Nat → Option ZS
  | 0 => some s
  | k + 1 => (mrun t R s k).bind (mstep t R)

/-- The ages are consistent with the table's moves (see the head of the file). -/
def closed (t : Tab) (R : Nat) (age : Array Nat) : Bool :=
  Nat.beq age.size t.zs.size && Nat.beq (age.getD 0 1) 0 && (List.range age.size).all fun i =>
    (match t.get i true with
     | some (j, _, _) => Nat.blt j age.size && Nat.beq (age.getD j 1) 0
     | none => false) &&
    (!(Nat.blt (age.getD i 0) R) ||
      match t.get i false with
      | some (j, _, _) => Nat.blt j age.size && Nat.ble (age.getD j 0) (age.getD i 0 + 1)
      | none => false)

def Inv (t : Tab) (R : Nat) (age : Array Nat) (s : ZS) : Prop :=
  s.i < t.zs.size ∧ age.getD s.i 0 ≤ s.r ∧ s.r ≤ R ∧ 3 ≤ s.n ∧ s.u.testBit 0 = true

theorem nextU_low {u n T i : Nat} (hi : i < n) : (nextU u n T).testBit i = D 1 u.testBit i := by
  unfold nextU
  rw [Nat.testBit_or, ul_ok' (by omega), Nat.testBit_shiftLeft]
  simp [hi, show ¬ n ≤ i by omega]

theorem nextU_high {u n T i : Nat} : (nextU u n T).testBit (n + i) = T.testBit i := by
  unfold nextU
  rw [Nat.testBit_or, ul_ok' (by omega), Nat.testBit_shiftLeft]
  simp only [show ¬ n + i < n by omega, decide_false, Bool.false_and, Bool.false_or, ge_iff_le,
    Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]

/-- The run of `mstep` keeps the invariant and stops only before an `(R+1)`-th copy bit. -/
theorem mstep_inv {t : Tab} {R : Nat} {age : Array Nat} (hc : closed t R age = true) {s : ZS} (hs : Inv t R age s)
    (hb : ¬ (bit s.u s.n = false ∧ s.r = R)) : ∃ s', mstep t R s = some s' ∧ Inv t R age s' ∧ s'.n ≥ s.n ∧
      ∃ j T e, t.get s.i (bit s.u s.n) = some (j, T, e) ∧ s' = ⟨j, nextU s.u s.n T, s.n + e, if bit s.u s.n then 0 else s.r + 1⟩ := by
  obtain ⟨hi, ha, hr, hn, h0⟩ := hs
  simp only [closed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨hsz, h00⟩, hall⟩ := hc
  have hsz' : age.size = t.zs.size := Nat.eq_of_beq_eq_true hsz
  obtain ⟨hcyc, hcopy⟩ := hall s.i (by omega)
  have hu0 : (nextU s.u s.n 0).testBit 0 = true := by
    rw [nextU_low (by omega), D_lt (by omega), h0]
  cases hbit : bit s.u s.n
  · -- copy
    have hrR : s.r < R := by
      rcases Nat.lt_or_ge s.r R with h | h
      · exact h
      · exact absurd ⟨hbit, by omega⟩ hb
    have hlt : Nat.blt (age.getD s.i 0) R = true := Nat.blt_eq.mpr (by omega)
    rw [hlt] at hcopy
    simp only [Bool.not_true, Bool.false_or] at hcopy
    split at hcopy
    · rename_i j T e hg
      simp only [Bool.and_eq_true] at hcopy
      obtain ⟨hj, hage⟩ := hcopy
      have hj' := Nat.blt_eq.mp hj
      have hage' := Nat.le_of_ble_eq_true hage
      refine ⟨⟨j, nextU s.u s.n T, s.n + e, s.r + 1⟩, ?_, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩, by simp,
        j, T, e, hg, by simp⟩
      · simp [mstep, hbit, show ¬ R ≤ s.r by omega, hg]
      · show (nextU s.u s.n T).testBit 0 = true
        rw [nextU_low (by omega), D_lt (by omega), h0]
    · cases hcopy
  · -- cycle
    split at hcyc
    · rename_i j T e hg
      simp only [Bool.and_eq_true] at hcyc
      obtain ⟨hj, hage⟩ := hcyc
      have hj' := Nat.blt_eq.mp hj
      have hage' : age.getD j 1 = 0 := Nat.eq_of_beq_eq_true hage
      have hage0 : age.getD j 0 = 0 := by
        simp only [Array.getD_eq_getD_getElem?] at hage' ⊢
        rw [Array.getElem?_eq_getElem (by omega)] at hage' ⊢
        simpa using hage'
      refine ⟨⟨j, nextU s.u s.n T, s.n + e, 0⟩, ?_, ⟨by dsimp only; omega, by dsimp only; simp [hage0], by dsimp only; omega, by dsimp only; omega, ?_⟩, by simp,
        j, T, e, hg, by simp⟩
      · simp [mstep, hbit, hg]
      · show (nextU s.u s.n T).testBit 0 = true
        rw [nextU_low (by omega), D_lt (by omega), h0]
    · cases hcyc

/-- One step of the run is a round trip of the machine. -/
theorem mstep_trip (h : Rule δ d) {fu : Nat} {t : Tab} (ht : t.ok δ d fu = true) {s : ZS} {j T e : Nat}
    (hn : 2 ≤ s.n) (h0 : s.u.testBit 0 = true) (hg : t.get s.i (bit s.u s.n) = some (j, T, e)) :
    Rc δ (14 * s.n - 32) (cf d s.u s.n (t.z s.i)) (cf d (nextU s.u s.n T) (s.n + e) (t.z j)) := by
  have hz := Tab.move ht hg
  have hz' : Move δ d (D 1 s.u.testBit (s.n - 1)) (t.z s.i) (up (nextU s.u s.n T >>> s.n) e) (t.z j) := by
    rw [up_congr e _ T (fun i _ => by rw [Nat.testBit_shiftRight, nextU_high])]
    exact hz
  have := trip h (v := nextU s.u s.n T) (T := nextU s.u s.n T >>> s.n) hn h0
    (fun i hi => nextU_low hi) (fun i _ => by rw [Nat.testBit_shiftRight]) hz'
  exact this

/-- **The zone half.**  If the machine halts from `c0`, and `c0` reaches the round-trip configuration of the table's zone 0
(slots `u0`, `n0` bits), then the run of round trips reaches one after `R` copy bits in a row whose next bit is a copy bit
too; that configuration is in the machine's run. -/
theorem halt_needs_copies (h : Rule δ d) {fu R N0 u0 n0 : Nat} {t : Tab} {age : Array Nat} {c0 : Cfg Q}
    (ht : t.ok δ d fu = true) (hc : closed t R age = true) (hn0 : 3 ≤ n0) (h0 : u0.testBit 0 = true)
    (hst : steps δ N0 c0 = some (cf d u0 n0 (t.z 0))) (hh : Halts δ c0) :
    ∃ k s, mrun t R ⟨0, u0, n0, 0⟩ k = some s ∧ s.r = R ∧ bit s.u s.n = false ∧
      ∃ N, steps δ N c0 = some (cf d s.u s.n (t.z s.i)) := by
  apply Classical.byContradiction
  intro hno
  have hsz : 0 < t.zs.size := by
    simp only [closed, Bool.and_eq_true] at hc
    obtain ⟨⟨hs, h00⟩, _⟩ := hc
    have hs' := Nat.eq_of_beq_eq_true hs
    rcases Nat.eq_zero_or_pos age.size with h1 | h1
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : age.size ≤ 0)] at h00
    · omega
  have key : ∀ k, ∃ s, mrun t R ⟨0, u0, n0, 0⟩ k = some s ∧ Inv t R age s ∧ ∃ N, k ≤ N ∧
      steps δ N c0 = some (cf d s.u s.n (t.z s.i)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨_, rfl, ⟨hsz, ?_, by simp, hn0, h0⟩, N0, Nat.zero_le _, hst⟩
      simp only [closed, Bool.and_eq_true] at hc
      have := Nat.eq_of_beq_eq_true hc.1.2
      simp only [Array.getD_eq_getD_getElem?] at this ⊢
      rcases e : age[0]? with _ | a
      · simp
      · rw [e] at this; simp at this; simp [this]
    | succ k ih =>
      obtain ⟨s, hs, hinv, N, hN, hsteps⟩ := ih
      have hb : ¬ (bit s.u s.n = false ∧ s.r = R) := by
        rintro ⟨hb1, hb2⟩
        exact hno ⟨k, s, hs, hb2, hb1, N, hsteps⟩
      obtain ⟨s', hs', hinv', _, j, T, e, hg, rfl⟩ := mstep_inv hc hinv hb
      obtain ⟨m, hm, hms⟩ := mstep_trip h ht (by have := hinv.2.2.2.1; omega) hinv.2.2.2.2 hg
      refine ⟨_, by simp [mrun, hs, hs'], hinv', N + m, ?_, steps_seq δ hsteps hms⟩
      have := hinv.2.2.2.1
      omega
  apply not_halts_of_forall δ (c := c0) _ hh
  intro M
  obtain ⟨s, _, _, N, hN, hsteps⟩ := key M
  exact steps_le δ (a := M) (b := N - M) (by rw [Nat.add_sub_cancel' hN]; exact hsteps)

end Sea
