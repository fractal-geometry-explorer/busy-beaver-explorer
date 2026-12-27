import Digits

/-!
# One width with the long block's wipe given

While its long block fills, `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` has `(011)^6`, the block, a short word and a last block behind it.

* `pre_climb`: as long as the block is not full, the word is `011`, two digits, `011`, whatever the digits show;
* `pass_step`: a width in which the block is full or almost full, for a given word and a given wipe (`wc M (shown M k) = (c, e)`);
* `stepC` computes what becomes of the word.
-/

namespace Trio

open TM

/-! ## A width in front of any tape -/

/-- What the first long block shows after width `k`, before the full `3^M` are taken off. -/
def low (k : Nat) : Nat := 8 * (bE (2 ^ k) / 81)

/-- The number that the looks of width `k + 1` find in the first long block of `M` digits. -/
def shown (M k : Nat) : Nat := (low k + 8 * (W3 (vst (2 ^ (k + 1)))).length) % 3 ^ M

theorem low_bounds (k : Nat) (hk : 4 ≤ 2 ^ k) : 81 * low k ≤ 32 * 2 ^ k ∧ 32 * 2 ^ k ≤ 81 * low k + 1000 := by
  have := f_small (2 * 2 ^ k % 27) (Nat.mod_lt _ (by decide))
  unfold low bE; omega

theorem first_w {M w a b c c1 e : Nat} (hwa : w + a < 3 ^ M) (h : Wipes M (w + a) c1 e) (hb : c1 ≤ b) {X Y : Tape}
    (hz : ZAns (rp e .E ++ rp (b - c1) .C ++ rp (c / 3 ^ M) .E) X Y) :
    ZAns (rp a .E ++ rp b .C ++ rp c .E) (zblk M w X) (zblk M (c % 3 ^ M) Y) := by
  obtain ⟨Z, h1, h2⟩ := zans_append _ hz
  have h3 := count_run (n := c) (pow3_pos M) (X := Z) (Y := Y) (by rw [Nat.zero_add]; exact h2)
  rw [Nat.zero_add] at h3
  exact zans_concat (zans_concat (count_low hwa _) (wipes_run h hb h1)) h3

/-- Width `k + 1` in front of `X`. -/
theorem width_w {M k l b0 c1 e w : Nat} (hl : (W3 (vst (2 ^ (k + 1)))).length = l)
    (hb : 2 * 2 ^ (k + 1) / 27 - f3 (vst (2 ^ (k + 1))) + (W (2 * 2 ^ (k + 1) % 27)).length = b0)
    (hwa : w + 8 * l < 3 ^ M) (h : Wipes M (w + 8 * l) c1 e) (hb1 : c1 ≤ 8 * b0) {X Y : Tape}
    (hz : ZAns (rp e .E ++ rp (8 * b0 - c1) .C ++ rp (low (k + 1) / 3 ^ M) .E) X Y) :
    ZAns (sched3 (2 ^ (k + 1))) (us 6 (zblk M w X)) (us 6 (zblk M (low (k + 1) % 3 ^ M) Y)) := by
  have hW : W3 (vst (2 ^ (k + 1))) = rp l .E := by
    rw [← hl]; exact List.eq_replicate_of_mem (W3_E _ (Nat.mod_lt _ (by decide)))
  refine us_word 6 _ (CE_sched3 _) ?_
  unfold sched3
  rw [hb, hW, dbls6]
  exact first_w hwa h hb1 hz

/-- The sizes in width `k + 1`. -/
theorem looks_bounds (k : Nat) : (W3 (vst (2 ^ (k + 1)))).length ≤ 5 ∧ ∃ b0,
    2 * 2 ^ (k + 1) / 27 - f3 (vst (2 ^ (k + 1))) + (W (2 * 2 ^ (k + 1) % 27)).length = b0 ∧
    2 * 2 ^ (k + 1) ≤ 27 * b0 + 243 ∧ 27 * b0 ≤ 2 * 2 ^ (k + 1) + 216 := by
  have hv : vst (2 ^ (k + 1)) < 81 := Nat.mod_lt _ (by decide)
  have := f3_le _ hv
  have := W_len (2 * 2 ^ (k + 1) % 27) (Nat.mod_lt _ (by decide))
  exact ⟨W3_len _ hv, _, rfl, by omega, by omega⟩

/-! ## Up to the filling: a counter of 2 digits -/

def A5 : List (List Bool) := (List.range 9).map fun v => U ++ (zw 2 v ++ U)

theorem ck5 : ck A5 (fun w o => A5.contains w && zeroed o) = true := by decide +kernel
theorem c5 : closedC A5 .C 54 12 12 = true := by decide +kernel
theorem c5' : closedC A5 .C 1 0 4 = true := by decide +kernel

/-- The tape at the start of width `k + 1`: the long block, a word of 14 cells, and the last block. -/
def Pre (M k : Nat) (S : List (List Bool)) (R : Tape) : Prop := ∃ w m, w ∈ S ∧ 2 ^ (k + 1) ≤ 32 * m ∧ m ≤ 2 ^ (k + 1) ∧
  R = us 6 (zblk M (low k % 3 ^ M) (app w (zblk m 0 blank)))

theorem pre_step {M k : Nat} (hM : 4 ≤ M) (hk : 1000 * M + 100000 ≤ 2 ^ k) (hf : 32 * 2 ^ k + 4000 ≤ 81 * 3 ^ (M - 4)) {R : Tape}
    (h : Pre M k A5 R) : ∃ R', Pre M (k + 1) A5 R' ∧ ZAns (sched3 (2 ^ (k + 1))) R R' := by
  obtain ⟨w, m, hw, h1, h2, rfl⟩ := h
  obtain ⟨hl, b0, hb, hb1, hb2⟩ := looks_bounds k
  obtain ⟨L1, L2⟩ := low_bounds k (by omega)
  obtain ⟨L3, L4⟩ := low_bounds (k + 1) (by rw [Nat.pow_succ]; omega)
  have e4 : 3 ^ M = 81 * 3 ^ (M - 4) := by
    rw [(by omega : M = 4 + (M - 4)), Nat.pow_add]; simp
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have e3 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  have hlt : low k < 3 ^ M := by omega
  have hlt' : low (k + 1) < 3 ^ M := by omega
  obtain ⟨c1, g, hc, hg, hwp⟩ := wipes_low 0 (M - 4) (low k + 8 * (W3 (vst (2 ^ (k + 1)))).length) (by omega)
  rw [(by omega : M - 4 + (0 + 4) = M)] at hc hwp
  obtain ⟨w1, o, hr, hp⟩ := ck_ok ck5 hw hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hp
  obtain ⟨i, hi, hz⟩ := zeroed_ok hp.2
  obtain ⟨w2, j, a1, a2, a3, a4⟩ := drive (n := 8 * b0 - c1) c5 c5' hr hp.1 (by omega)
  have hY := a4 _ _ (hz j m _ _ (by omega) (by omega) (blank_C _))
  rw [zblk_join] at hY
  refine ⟨_, ⟨w2, m + (i + (j - 20)), a1, by omega, by omega, rfl⟩, ?_⟩
  refine width_w rfl hb (by rw [Nat.mod_eq_of_lt hlt]; omega) (by rw [Nat.mod_eq_of_lt hlt]; exact hwp) (by omega) ?_
  rw [Nat.div_eq_of_lt hlt', rp_zero, List.append_nil]
  exact hY

theorem pre_climb {M k K : Nat} (hM : 4 ≤ M) (hk : 1000 * M + 100000 ≤ 2 ^ k) (hf : 32 * 2 ^ K + 4000 ≤ 81 * 3 ^ (M - 4)) (h7 : 7 ≤ k)
    {R : Tape} (h : Pre M k A5 R) (j : Nat) (hj : k + j ≤ K + 1) :
    ∃ R', Pre M (k + j) A5 R' ∧ Reach (k + 1) (front3 (k + 1) R) (k + j + 1) (front3 (k + j + 1) R') := by
  induction j with
  | zero => exact ⟨R, h, .refl _ _⟩
  | succ j ih =>
    obtain ⟨R1, h1, r1⟩ := ih (by omega)
    have p1 : 2 ^ k ≤ 2 ^ (k + j) := Nat.pow_le_pow_right (by decide) (by omega)
    have p2 : 2 ^ (k + j) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨R2, h2, z⟩ := pre_step (k := k + j) hM (by omega) (by omega) h1
    exact ⟨R2, h2, r1.trans (reach3 (by omega) z)⟩

/-! ## A width on a given word, with the numbers of the wipe given -/

/-- What `E^e C^n E^q` makes of the word `w`, for `n ≥ 200` with remainder `r` modulo 54, when all that goes on after the first 18 looks is
looks: the new word, and the looks sent on per 54. -/
def stepC (w : List Bool) (e r q : Nat) : Option (List Bool × Nat) :=
  match wrun (rp e .E ++ rp 18 .C) w with
  | none => none
  | some (w1, o1) => match wrun (rp ((r + 36) % 54) .C ++ rp q .E) w1 with
    | none => none
    | some (w2, o2) => match wrun (rp 54 .C) w1 with
      | none => none
      | some (_, o) => if zeroed o1 && closedC [w1] .C 54 o.length o.length && o2 == rp o2.length .C && decide (o2.length ≤ 100)
          && decide (1 ≤ o.length) then some (w2, o.length) else none

theorem cyc_ok {w : List Bool} {t : St} {j : Nat} (h : closedC [w] t 54 j j = true) (s : Nat) {X Y : Tape}
    (hz : ZAns (rp (s * j) t) X Y) : ZAns (rp (s * 54) .C) (app w X) (app w Y) := by
  obtain ⟨w', j', h1, h2, h3, h4⟩ := closedC_iter h s (List.mem_singleton.mpr rfl)
  rw [List.mem_singleton] at h1
  subst h1
  exact h4 _ _ (by rwa [(by omega : j' = s * j)])

theorem split_C (n : Nat) (hn : 18 ≤ n) (l : List St) (a : List St) : a ++ rp n .C ++ l =
    (a ++ rp 18 .C) ++ (rp ((n - 18) / 54 * 54) .C ++ (rp ((n - 18) % 54) .C ++ l)) := by
  have e : rp n St.C = rp 18 .C ++ (rp ((n - 18) / 54 * 54) .C ++ rp ((n - 18) % 54) .C) := by
    rw [← rp_add, ← rp_add]; congr 1; omega
  rw [e]; simp only [List.append_assoc]

theorem stepC_ok {w w2 : List Bool} {e r q j : Nat} (h : stepC w e r q = some (w2, j)) {n m : Nat} (hr : n % 54 = r)
    (hn : 1200 ≤ n) (hm : 8 ≤ m) : ∃ i, i ≤ 180 ∧
      ZAns (rp e .E ++ rp n .C ++ rp q .E) (app w (zblk m 0 blank)) (app w2 (zblk (m + ((n - 18) / 54 * j - 20 + i)) 0 blank)) := by
  unfold stepC at h
  split at h
  · cases h
  rename_i w1 o1 h1
  split at h
  · cases h
  rename_i w2' o2 h2
  split at h
  · cases h
  rename_i w1' o h3
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
    obtain ⟨i, hi, hz⟩ := zeroed_ok c1
    have h20 : (n - 18) / 54 * 1 ≤ (n - 18) / 54 * o.length := Nat.mul_le_mul_left _ c5
    generalize hs : (n - 18) / 54 = s at *
    have e1 : (n - 18) % 54 = (r + 36) % 54 := by omega
    refine ⟨i + o2.length, by omega, ?_⟩
    rw [split_C n (by omega), hs, e1]
    have g1 := hz (s * o.length) m _ _ (by omega) hm (blank_C _)
    rw [zblk_join] at g1
    obtain ⟨Z, g2, g3⟩ := zans_append _ g1
    refine zans_concat (wrun_ok h1 g2) (zans_concat (cyc_ok c2 s g3) (wrun_ok h2 ?_))
    rw [c3, List.length_replicate]
    have := growN (m + (i + (s * o.length - 20))) o2.length
    rwa [(by omega : m + (i + (s * o.length - 20)) + o2.length = m + (s * o.length - 20 + (i + o2.length)))] at this
  · cases h

/-- `y` is at least `q`, and less than `q + 1`, times `81/32 · 3^M`, with room for small terms. -/
def Fr (P y q : Nat) : Prop := 81 * (q * P) + 1000 ≤ 32 * y ∧ 32 * y + 4000 ≤ 81 * ((q + 1) * P)

theorem fr_low {k P q : Nat} (hk : 4 ≤ 2 ^ k) (h : Fr P (2 ^ k) q) {l : Nat} (hl : l ≤ 5) :
    low k / P = q ∧ low k % P + 8 * l < P ∧ low k % P + 8 * l = (low k + 8 * l) % P ∧ low k = q * P + low k % P := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L1, L2⟩ := low_bounds k hk
  have a1 : q * P ≤ low k := by omega
  have a2 : low k + 40 < (q + 1) * P := by omega
  have hP : 0 < P := by rcases Nat.eq_zero_or_pos P with h | h; · subst h; simp at a2
                        · exact h
  have d : low k / P = q := by rw [Nat.div_eq_iff hP]; rw [Nat.succ_mul] at a2; exact ⟨by omega, by omega⟩
  have e := Nat.div_add_mod (low k) P
  rw [d, Nat.mul_comm] at e
  rw [Nat.succ_mul] at a2
  refine ⟨d, by omega, ?_, by omega⟩
  have e5 : low k + 8 * l = low k % P + 8 * l + P * q := by rw [Nat.mul_comm P q]; omega
  rw [e5, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt (by omega : low k % P + 8 * l < P)).symm

theorem pass_step {M k u ρ l b c c1 e q0 q r jr : Nat} {w w2 : List Bool} {R : Tape} (h : Pre M k [w] R)
    (hx : 2 ^ k = 2187 * u + ρ) (hρ : 8 ≤ ρ ∧ ρ < 2187) (hev : ev ρ = (l, b, c)) (hfact : wc M (shown M k) = (c1, e))
    (hq0 : Fr (3 ^ M) (2 ^ k) q0) (hq : Fr (3 ^ M) (2 ^ (k + 1)) q) (hc1 : 1000 * c1 + 100000 ≤ 2 ^ k)
    (hr : (8 * (324 * u + b - 8) - c1) % 54 = r) (hs : stepC w e r q = some (w2, jr)) (hj : 12 ≤ jr) (hj' : jr ≤ 36) :
    ∃ R', Pre M (k + 1) [w2] R' ∧ ZAns (sched3 (2 ^ (k + 1))) R R' := by
  obtain ⟨w', m, hw, h1, h2, rfl⟩ := h
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨s1, s2, _⟩ := sched_eval hx (by omega) hρ.1 hev
  obtain ⟨hl, b0, hb, hb1, hb2⟩ := looks_bounds k
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have e3 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  rw [s1] at hl
  obtain ⟨_, f2, f3, _⟩ := fr_low (by omega) hq0 hl
  obtain ⟨g1, _, _, _⟩ := fr_low (by omega) hq hl
  have hwp := wc_ok M _ (Nat.mod_lt (low k + 8 * (W3 (vst (2 ^ (k + 1)))).length) (pow3_pos M))
  rw [shown] at hfact
  rw [hfact, s1, ← f3] at hwp
  have e4 : b0 = 324 * u + b - 8 := by omega
  obtain ⟨i, hi, hz⟩ := stepC_ok hs (n := 8 * b0 - c1) (m := m) (by rw [e4]; exact hr) (by omega) (by omega)
  have j1 := Nat.mul_le_mul_left ((8 * b0 - c1 - 18) / 54) hj
  have j2 := Nat.mul_le_mul_left ((8 * b0 - c1 - 18) / 54) hj'
  refine ⟨_, ⟨w2, m + ((8 * b0 - c1 - 18) / 54 * jr - 20 + i), List.mem_singleton.mpr rfl, by omega, by omega, rfl⟩,
    width_w s1 hb f2 hwp (by omega) ?_⟩
  rw [g1]
  exact hz

end Trio
