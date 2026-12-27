import Pass

/-!
# The two widths in which the last block becomes a second long block, and steps with that block open

* `pass24`: widths 64,543,873,024 and 025: the last block counts, and the word becomes `(011)^6`;
* `open_step`: a width in which nothing, or nothing yet, stands behind the new block;
* `step4'`, `climb4'`: the steps of `Behind.lean` when the second block may have up to twice `2^k` digits.
-/

namespace Trio

open TM

theorem two_three (n : Nat) : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n

/-! ## The two widths in which the last block counts -/

/-- The word in front of the last block at width 64,543,873,024, and one width later. -/
def w23 : List Bool := bits [0,1,1,0,1,1,0,1,1,1,1,0,1,1]
def w24 : List Bool := bits [0,1,1,1,1,0,1,1,0,1,1,0,1,1]
def U6 : List Bool := bits [0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1]

theorem word24 {n : Nat} {X X1 X2 : Tape} (hr : n % 54 = 4) (hn : 1200 ≤ n) (h1 : ZAns (rp 4 .C) X X1)
    (h2 : ZAns (rp (240 + (n - 18) / 54 * 216) .E ++ rp 40 .C) X1 X2) :
    ZAns (rp 0 .E ++ rp n .C ++ rp 20 .E) (app w23 X) (app w24 X2) := by
  obtain ⟨w1, a1, a2, a3⟩ : ∃ w1, wrun (rp 0 .E ++ rp 18 .C) w23 = some (w1, rp 4 .C ++ rp 72 .E) ∧
      closedC [w1] .E 54 216 216 = true ∧ wrun (rp 40 .C ++ rp 20 .E) w1 = some (w24, rp 168 .E ++ rp 40 .C) := by
    refine ⟨((wrun (rp 0 .E ++ rp 18 .C) w23).getD ([], [])).1, ?_, ?_, ?_⟩ <;> decide +kernel
  rw [split_C n (by omega), (by omega : (n - 18) % 54 = 40)]
  have e : rp (240 + (n - 18) / 54 * 216) St.E = rp 72 .E ++ (rp ((n - 18) / 54 * 216) .E ++ rp 168 .E) := by
    rw [← rp_add, ← rp_add]; congr 1; omega
  rw [e, List.append_assoc, List.append_assoc] at h2
  obtain ⟨Z1, h3, h4⟩ := zans_append _ h2
  obtain ⟨Z2, h5, h6⟩ := zans_append _ h4
  exact zans_concat (wrun_ok a1 (zans_concat h1 h3)) (zans_concat (cyc_ok a2 _ h5) (wrun_ok a3 h6))

theorem word25 {n : Nat} {X X1 X2 : Tape} (hr : n % 54 = 29) (hn : 1200 ≤ n) (h1 : ZAns (rp 8 .C) X X1)
    (h2 : ZAns (rp (1072 + (n - 18) / 54 * 216) .E) X1 X2) :
    ZAns (rp 1 .E ++ rp n .C ++ rp 121 .E) (app (zd 0 ++ w24) X) (app U6 X2) := by
  obtain ⟨w1, a1, a2, a3⟩ : ∃ w1, wrun (rp 1 .E ++ rp 18 .C) (zd 0 ++ w24) = some (w1, rp 8 .C ++ rp 64 .E) ∧
      closedC [w1] .E 54 216 216 = true ∧ wrun (rp 11 .C ++ rp 121 .E) w1 = some (U6, rp 1008 .E) := by
    refine ⟨((wrun (rp 1 .E ++ rp 18 .C) (zd 0 ++ w24)).getD ([], [])).1, ?_, ?_, ?_⟩ <;> decide +kernel
  rw [split_C n (by omega), (by omega : (n - 18) % 54 = 11)]
  have e : rp (1072 + (n - 18) / 54 * 216) St.E = rp 64 .E ++ (rp ((n - 18) / 54 * 216) .E ++ rp 1008 .E) := by
    rw [← rp_add, ← rp_add]; congr 1; omega
  rw [e] at h2
  obtain ⟨Z1, h3, h4⟩ := zans_append _ h2
  obtain ⟨Z2, h5, h6⟩ := zans_append _ h4
  exact zans_concat (wrun_ok a1 (zans_concat h1 h3)) (zans_concat (cyc_ok a2 _ h5) (wrun_ok a3 h6))

/-- 48 looks on the last block, 40 in one width and 8 in the next, touch only its lowest 63 digits. -/
def lowA : Nat := 148554948472402666824968639532
def lowB : Nat := 148559655878988899162349017313

theorem looks40 (X : Tape) : ZAns (rp 40 .C) (zblk 63 lowA X) (bt 63 (.hole 43 150852294) X) := by
  have h : lks 80 40 63 (.val lowA) = some (List.replicate 17 (.e 0), .hole 43 150852294) := by decide +kernel
  exact lks_ok _ h (.nil _)

theorem looks8 (X : Tape) : ZAns (rp 8 .C) (bt 63 (.hole 43 150852294) X) (zblk 63 lowB X) := by
  have h : lks 80 8 63 (.hole 43 150852294) = some ([.e 0], .val lowB) := by decide +kernel
  exact lks_ok _ h (.nil _)

/-- The tape at the start of width `k + 1`: two long blocks with `(011)^6` in front of each, and nothing behind. -/
def Open (M k : Nat) (P : Nat → Nat → Prop) (R : Tape) : Prop := ∃ D z, P D z ∧
  R = us 6 (zblk M (low k % 3 ^ M) (us 6 (zblk D z blank)))

/-- The numbers of width `k + 1`, from the given wipe of a block of `M` digits. -/
theorem nums {M k u ρ l b c c1 e q0 q : Nat} (hx : 2 ^ k = 2187 * u + ρ) (hρ : 8 ≤ ρ ∧ ρ < 2187) (hev : ev ρ = (l, b, c))
    (hfact : wc M (shown M k) = (c1, e)) (hq0 : Fr (3 ^ M) (2 ^ k) q0) (hq : Fr (3 ^ M) (2 ^ (k + 1)) q)
    (hc1 : 1000 * c1 + 100000 ≤ 2 ^ k) : ∃ b0, b0 + 8 = 324 * u + b ∧ 2 * 2 ^ (k + 1) ≤ 27 * b0 + 243 ∧ 27 * b0 ≤ 2 * 2 ^ (k + 1) + 216 ∧
      ∀ X Y, ZAns (rp e .E ++ rp (8 * b0 - c1) .C ++ rp q .E) X Y →
        ZAns (sched3 (2 ^ (k + 1))) (us 6 (zblk M (low k % 3 ^ M) X)) (us 6 (zblk M (low (k + 1) % 3 ^ M) Y)) := by
  obtain ⟨s1, s2, _⟩ := sched_eval hx (by omega) hρ.1 hev
  obtain ⟨hl, b0, hb, hb1, hb2⟩ := looks_bounds k
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [s1] at hl
  obtain ⟨_, f2, f3, _⟩ := fr_low (by omega) hq0 hl
  obtain ⟨g1, _, _, _⟩ := fr_low (by omega) hq hl
  have hwp := wc_ok M _ (Nat.mod_lt (low k + 8 * (W3 (vst (2 ^ (k + 1)))).length) (pow3_pos M))
  rw [shown] at hfact
  rw [hfact, s1, ← f3] at hwp
  exact ⟨b0, by omega, hb1, hb2, fun X Y hz => width_w s1 hb f2 hwp (by omega) (by rw [g1]; exact hz)⟩

/-- The arithmetic of width 64,543,873,024, with `x` for `2^64543873023`. -/
theorem arith24a {x t : Nat} (hx : x = 30903154382632612361920641803529 * t + 2928506532815204846497811788064) :
    x % 2187 = 1106 := by omega

theorem arith24 {x t b n : Nat} (hx : x = 30903154382632612361920641803529 * t + 2928506532815204846497811788064)
    (hb : b + 8 = 324 * (x / 2187) + 171) (hn : n = 8 * b - 40722721870) :
    n % 54 = 4 ∧ 1200 ≤ n ∧ (n - 18) / 54 * 216 + 240 = lowA + 3 ^ 63 * (128 * t + 12) := by
  rw [show (3 : Nat) ^ 63 = 1144561273430837494885949696427 by decide, show lowA = 148554948472402666824968639532 from rfl]
  obtain ⟨u, hu⟩ : ∃ u, u = x / 2187 := ⟨_, rfl⟩
  have h1 : u = 14130386091738734504764811067 * t + 1339051912581255073844449834 := by omega
  rw [← hu] at hb
  clear hx hu
  have h2 : n = 54 * (48 * u - 754124455) + 4 := by omega
  omega

theorem lowAB : lowB = lowA + 4707406586232337380377781 ∧ lowA ≤ 10 ^ 30 := by decide

/-- The numbers of the next width. -/
theorem arith25 {x b n v c : Nat} (hb : b + 8 = 324 * (2 * x / 2187) + 9) (hn : n = 8 * b - c) (hc : c % 54 = 33) (hc' : c ≤ 10 ^ 12)
    (hx : 10 ^ 40 ≤ x)
    (hv : lowA + v ≤ 5 * x) : n % 54 = 29 ∧ 1200 ≤ n ∧ lowB + v + (1072 + (n - 18) / 54 * 216) ≤ 16 * x := by
  have h := lowAB
  rw [show (10 : Nat) ^ 30 = 1000000000000000000000000000000 by decide] at h
  rw [show (10 : Nat) ^ 40 = 10000000000000000000000000000000000000000 by decide] at hx
  rw [show (10 : Nat) ^ 12 = 1000000000000 by decide] at hc'
  generalize lowA = p at *
  generalize lowB = q at *
  refine ⟨by omega, by omega, by omega⟩

theorem zblk_top (M v : Nat) (w : List Bool) (X : Tape) (h : v < 3 ^ M) :
    zblk (M + 1) v (app w X) = zblk M v (app (zd 0 ++ w) X) := by
  rw [zblk_ext 1 M v _ h, ← app_app]; rfl

theorem app_U6 (X : Tape) : app U6 X = us 6 X := rfl

theorem arith_div {x r : Nat} (h : x % 2187 = r) : x = 2187 * (x / 2187) + r := by omega

/-- Widths 64,543,873,024 and 025 (`k` is 64,543,873,023): the second one makes `(011)^6` of the word and of the top digit of the long block. -/
theorem pass24 {M k t c2 : Nat} {R : Tape} (h : Pre (M + 1) k [w23] R)
    (hx : 2 ^ k = 30903154382632612361920641803529 * t + 2928506532815204846497811788064)
    (h1 : wc (M + 1) (shown (M + 1) k) = (40722721870, 0)) (h2 : wc M (shown M (k + 1)) = (c2, 1))
    (hc : c2 % 54 = 33) (hc' : c2 ≤ 10 ^ 12)
    (q1 : Fr (3 ^ (M + 1)) (2 ^ k) 10) (q2 : Fr (3 ^ (M + 1)) (2 ^ (k + 1)) 20) (q3 : Fr (3 ^ M) (2 ^ (k + 1)) 60)
    (q4 : Fr (3 ^ M) (2 ^ (k + 2)) 121) (hbig : 10 ^ 40 ≤ 2 ^ k) (hk : k + 200 ≤ 2 ^ k / 32) :
    ∃ R', Open M (k + 2) (fun D z => 2 ^ k ≤ 16 * D ∧ D ≤ 2 ^ (k + 1) + 4 ∧ z ≤ 4 * 2 ^ (k + 2)) R' ∧
      Reach (k + 1) (front3 (k + 1) R) (k + 3) (front3 (k + 3) R') := by
  obtain ⟨w, m, hw, m1, m2, rfl⟩ := h
  rw [List.mem_singleton] at hw; subst hw
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have e3 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  have hb' : 40000000000000000 ≤ 2 ^ k := Nat.le_trans (by decide) hbig
  have a0 := arith24a hx
  have x1 := arith_div a0
  have x2 := arith_div (show 2 ^ (k + 1) % 2187 = 25 by rw [e2, Nat.mul_mod, a0])
  obtain ⟨b1, u1, u2, u3, v1⟩ := nums x1 (by decide) (by decide +kernel : ev 1106 = (4, 171, 109)) h1 q1 q2 (by omega)
  obtain ⟨b2, u4, u5, u6, v2⟩ := nums x2 (by decide) (by decide +kernel : ev 25 = (1, 9, 2)) h2 q3 q4 (by
    have := Nat.le_trans (by decide : 1000 * 10 ^ 12 + 100000 ≤ 10 ^ 40) hbig; omega)
  obtain ⟨n1, en1⟩ : ∃ n1, n1 = 8 * b1 - 40722721870 := ⟨_, rfl⟩
  obtain ⟨n2, en2⟩ : ∃ n2, n2 = 8 * b2 - c2 := ⟨_, rfl⟩
  obtain ⟨r1, r2, r3⟩ := arith24 hx u1 en1
  clear hx x1 x2
  rw [e2] at u4
  have bd : lowA + 3 ^ 63 * (128 * t + 12) ≤ 5 * 2 ^ k := by rw [← r3]; omega
  obtain ⟨r4, r5, r6⟩ := arith25 u4 en2 hc hc' hbig bd
  rw [← en1] at v1
  rw [← en2] at v2
  generalize 128 * t + 12 = T at *
  obtain ⟨m', hm'⟩ : ∃ m', m + 4 = 63 + m' := ⟨m + 4 - 63, by omega⟩
  have big : 2 ^ (k + 4) < 3 ^ (m + 4) := Nat.lt_of_le_of_lt (two_three _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have e5 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  -- the first width
  have y1 := count_low (m := m + 4) (v := 0) (n := 240 + (n1 - 18) / 54 * 216) (by omega) blank
  rw [Nat.zero_add, Nat.add_comm 240, r3, hm', zblk_add _ _ _ _ _ (by decide +kernel)] at y1
  have z1 := v1 _ _ (word24 r1 r2 (growN m 4) (by
    rw [hm', Nat.add_comm 240, r3]
    exact zans_concat y1 (looks40 _)))
  -- the second one
  have d1 : low (k + 1) % 3 ^ (M + 1) = low (k + 1) % 3 ^ M := by
    obtain ⟨_, _, _, a1⟩ := fr_low (l := 0) (by omega) q2 (by decide)
    obtain ⟨_, _, _, a2⟩ := fr_low (l := 0) (by omega) q3 (by decide)
    rw [pow3_succ] at a1 ⊢
    omega
  have y2 := count_low (m := m + 4) (v := lowB + 3 ^ 63 * T) (n := 1072 + (n2 - 18) / 54 * 216)
    (Nat.lt_of_le_of_lt r6 (e5 ▸ big)) blank
  have z2 := v2 _ _ (word25 r4 r5 (looks8 (zblk m' T blank)) (by
    rw [← zblk_add _ _ _ _ _ (by decide +kernel), ← hm']
    exact y2))
  have r1 : zblk (M + 1) (low (k + 1) % 3 ^ (M + 1)) (app w24 (bt 63 (.hole 43 150852294) (zblk m' T blank))) =
      zblk M (low (k + 1) % 3 ^ M) (app (zd 0 ++ w24) (bt 63 (.hole 43 150852294) (zblk m' T blank))) := by
    rw [d1, zblk_top _ _ _ _ (Nat.mod_lt _ (pow3_pos M))]
  rw [r1] at z1
  rw [app_U6] at z2
  have k7 : 7 ≤ k + 1 := by
    rcases Nat.lt_or_ge k 6 with h | h
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt h); omega
    · omega
  have p1 : 2 ^ k ≤ 16 * (m + 4) := by omega
  have p2 : m + 4 ≤ 2 ^ (k + 1) + 4 := by omega
  have p3 : lowB + 3 ^ 63 * T + (1072 + (n2 - 18) / 54 * 216) ≤ 4 * 2 ^ (k + 2) := by omega
  exact ⟨_, ⟨m + 4, _, ⟨p1, p2, p3⟩, rfl⟩, (reach3 k7 z1).trans (reach3 (Nat.le_succ_of_le k7) z2)⟩

/-! ## The widths in which the new block is open: nothing is behind it, or the glider makes the last pieces -/

theorem wipe_small {D z j : Nat} (hz : z ≤ 2 ^ j) (hj : j + 4 ≤ D) : ∃ c e, c ≤ D + j + 4 ∧ (e = 0 ∨ e = 5) ∧ Wipes D z c e := by
  obtain ⟨c, e, h1, h2, h3⟩ := wipes_low' (D - 4 - j) j z (Nat.le_trans hz (Nat.le_trans (two_three j) (Nat.le_add_right _ _)))
  rw [(by omega : j + (D - 4 - j + 4) = D)] at h3
  exact ⟨c, e, by omega, h2, h3⟩

theorem small_lt {D v j : Nat} (hv : v ≤ 2 ^ j) (hj : j + 4 ≤ D) : v < 3 ^ D :=
  Nat.lt_of_le_of_lt (Nat.le_trans hv (two_three j)) (Nat.pow_lt_pow_right (by decide) (by omega))

theorem inner {D z e b q c e' j : Nat} {Y : Tape} (hz : z + e ≤ 2 ^ j) (hq : q ≤ 2 ^ j) (hj : j + 4 ≤ D) (hw : Wipes D (z + e) c e')
    (hc : c ≤ b) {X : Tape} (h : ZAns (rp e' .E ++ rp (b - c) .C) X Y) :
    ZAns (rp e .E ++ rp b .C ++ rp q .E) (zblk D z X) (zblk D q Y) := by
  have h4 := count_low (n := q) (v := 0) (by rw [Nat.zero_add]; exact small_lt hq hj) Y
  rw [Nat.zero_add] at h4
  exact zans_concat (zans_concat (count_low (small_lt hz hj) _) (wipes_run hw hc h)) h4

theorem glide {B N q : Nat} (h1 : 81 * (B + 2) ≤ 2 * q) (h2 : q ≤ 5 * N) :
    ∃ Y, Behind B (2 * N) Y ∧ ZAns (rp 5 .E ++ rp q .C) blank Y := by
  refine ⟨us 1 (zblk 4 (2 * q % 3 ^ 4) (us 1 (zblk (2 * q / 3 ^ 4 - 1) 0 blank))), .inr (.inl ⟨U ++ (zw 4 (2 * q % 3 ^ 4) ++ U), 2 * q / 3 ^ 4 - 1,
      List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩), by omega, by omega, ?_⟩),
    zans_concat (blank_E (by decide)) (ua (CE_C q) (dbl_C q) ?_)⟩
  · rw [← app_app, ← app_app, zw_app]; rfl
  · have h1 : 1 ≤ (0 + 2 * q) / 3 ^ 4 := div_ge (by decide) (by omega)
    have := count_run (n := 2 * q) (pow3_pos 4) (blank_E h1)
    rwa [Nat.zero_add] at this

/-- What the first long block passes on in width `k`, when nothing is known of its digits. -/
theorem outer {M k : Nat} (hM : 5 ≤ M) (hN : 100 * M + 100 * k + 10000 ≤ 2 ^ k) {w : Nat} (hw : w < 3 ^ M) :
    ∃ e b, e ≤ 4 * M + 1 ∧ 9 * 2 ^ k ≤ 2 * (8 * b) ∧ 8 * b ≤ 5 * 2 ^ k ∧ low k / 3 ^ M * 3 ^ M ≤ 2 ^ k ∧
      ∀ X Y, ZAns (rp (8 * e) .E ++ rp (8 * b) .C ++ rp (8 * (low k / 3 ^ M)) .E) X Y →
        ZAns (sched3 (2 ^ k)) (us 6 (zblk M w (us 6 X))) (us 6 (zblk M (low k % 3 ^ M) (us 6 Y))) := by
  unfold low
  have hvst : vst (2 ^ k) < 81 := Nat.mod_lt _ (by decide)
  have ha := W3_len _ hvst
  have hbE : bE (2 ^ k) ≤ 4 * 2 ^ k := by unfold bE; omega
  have hc : 8 * (bE (2 ^ k) / 81) ≤ 2 ^ k := by omega
  have hP := pow3_pos M
  have h40 : 3 ^ 5 ≤ 3 ^ M := Nat.pow_le_pow_right (by decide) hM
  have hu : 2 * 2 ^ k % 27 < 27 := Nat.mod_lt _ (by decide)
  have hWl := W_len _ hu
  have hf3 := f3_le _ hvst
  have hW : W3 (vst (2 ^ k)) = rp (W3 (vst (2 ^ k))).length .E := List.eq_replicate_of_mem (W3_E _ hvst)
  unfold sched3
  generalize (W3 (vst (2 ^ k))).length = l at ha hW
  generalize hb0 : 2 * 2 ^ k / 27 - f3 (vst (2 ^ k)) + (W (2 * 2 ^ k % 27)).length = b0
  generalize bE (2 ^ k) / 81 = c at hc
  obtain ⟨e, b, h1, h2, h3, h4⟩ := first (a := 8 * l) (b := 8 * b0) (c := 8 * c) hw (by omega) (by omega)
  refine ⟨e, b, h1, by omega, by omega, Nat.le_trans (Nat.div_mul_le_self _ _) hc, fun X Y h5 => us_word 6 _ ?_ ?_⟩
  · rw [hW]; exact CE_append (CE_append (CE_E _) (CE_C _)) (CE_E _)
  · rw [hW, dbls6]
    exact h4 _ _ (us_word 6 _ (CE_append (CE_append (CE_E _) (CE_C _)) (CE_E _)) (by rw [dbls6]; exact h5))

theorem sizes {P N z e q K : Nat} (hP : 1 ≤ P) (hz : z ≤ 4 * N) (he : 8 * e ≤ N) (hq : q * P ≤ N) (hK : K = 8 * N) : z + 8 * e ≤ K ∧ 8 * q ≤ K := by
  have : q * 1 ≤ q * P := Nat.mul_le_mul_left _ hP
  omega

/-- A width in which the new block is open: it stays so and grows, or the glider writes the last pieces behind it. -/
theorem open_step {M D z B k w : Nat} (hM : 5 ≤ M) (hN : 100 * M + 100 * k + 10000 ≤ 2 ^ k) (hD : k + 7 ≤ D) (hz : z ≤ 4 * 2 ^ k)
    (hB : 41 * B + D + k + 200 ≤ 4 * 2 ^ k + 2 ^ k / 2) (hw : w < 3 ^ M) :
    ∃ R', ZAns (sched3 (2 ^ k)) (us 6 (zblk M w (us 6 (zblk D z blank)))) R' ∧
      ((∃ D', D ≤ D' ∧ D' ≤ D + 5 * 2 ^ k ∧
        R' = us 6 (zblk M (low k % 3 ^ M) (us 6 (zblk D' (8 * (low k / 3 ^ M)) blank)))) ∨
       Form4 M D B (k + 1) R') := by
  obtain ⟨e, b, h1, h2, h3, h4, h5⟩ := outer hM hN hw
  have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  obtain ⟨s1, s2⟩ := sizes (pow3_pos M) hz (by omega : 8 * e ≤ 2 ^ k) h4 e3
  generalize low k = c at *
  obtain ⟨c1, e', a1, a2, a3⟩ := wipe_small s1 (by omega : k + 3 + 4 ≤ D)
  rcases a2 with rfl | rfl
  · have g := inner s1 s2 (by omega) a3 (by omega : c1 ≤ 8 * b) (blank_C (8 * b - c1))
    refine ⟨_, h5 _ _ g, .inl ⟨D + (8 * b - c1), by omega, by omega, ?_⟩⟩
    rw [zblk_ext _ D _ _ (small_lt s2 (by omega))]
  · obtain ⟨Y, hY, gY⟩ := glide (B := B) (N := 2 ^ k) (q := 8 * b - c1) (by omega) (by omega)
    have g := inner s1 s2 (by omega) a3 (by omega : c1 ≤ 8 * b) gY
    exact ⟨_, h5 _ _ g, .inr ⟨_, _, Y, Nat.mod_lt _ (pow3_pos M), by rw [Nat.mul_assoc]; omega, by rw [e1]; exact hY, rfl⟩⟩

/-- The step of `Behind.lean`, with a second block of up to `2N` digits. -/
theorem step4' {M D B k : Nat} (hM : 5 ≤ M) (hN : 100 * M + 100 * k + 10000 ≤ 2 ^ k) (hD : k + 7 ≤ D) (hD' : D ≤ 2 * 2 ^ k) (hB : 8 ≤ B)
    (hB' : 8 * 2 ^ k ≤ 3 ^ (B - 4)) {R : Tape} (h : Form4 M D B k R) : ∃ R', Form4 M D B (k + 1) R' ∧ ZAns (sched3 (2 ^ k)) R R' := by
  obtain ⟨w, z, T, hw, hz, hT, rfl⟩ := h
  obtain ⟨e, b, h1, h2, h3, h4, h5⟩ := outer hM hN hw
  have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hz' : z ≤ 4 * 2 ^ k := Nat.le_trans (Nat.le_mul_of_pos_right z (pow3_pos M)) hz
  obtain ⟨s1, s2⟩ := sizes (pow3_pos M) hz' (by omega : 8 * e ≤ 2 ^ k) h4 e3
  generalize low k = c at *
  obtain ⟨c1, e', a1, a2, a3⟩ := wipe_small s1 (by omega : k + 3 + 4 ≤ D)
  obtain ⟨Y, hY, gY⟩ := behind_step (n := 8 * b - c1) (by omega) hB hB' a2 (by omega) (by omega) hT
  have g := inner s1 s2 (by omega) a3 (by omega : c1 ≤ 8 * b) gY
  exact ⟨_, ⟨_, _, Y, Nat.mod_lt _ (pow3_pos M), by rw [Nat.mul_assoc]; omega, by rw [e1]; exact hY, rfl⟩, h5 _ _ g⟩

theorem k_small {a k : Nat} (h : 100 * a + 100 * k + 10000 ≤ 2 ^ k) (j : Nat) : 100 * a + 100 * (k + j) + 10000 ≤ 2 ^ (k + j) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

theorem climb4' {M D B k W : Nat} (hM : 5 ≤ M) (hN : 100 * M + 100 * k + 10000 ≤ 2 ^ k) (hD : W + 7 ≤ D) (hD' : D ≤ 2 * 2 ^ k) (hB : W + 8 ≤ B)
    {R : Tape} (h : Form4 M D B k R) (j : Nat) (hj : k + j ≤ W) :
    ∃ R', Form4 M D B (k + j) R' ∧ Reach k (front3 k R) (k + j) (front3 (k + j) R') := by
  induction j with
  | zero => exact ⟨R, h, .refl _ _⟩
  | succ j ih =>
    obtain ⟨R1, h1, r1⟩ := ih (by omega)
    have p0 : 2 ^ k ≤ 2 ^ (k + j) := Nat.pow_le_pow_right (by decide) (by omega)
    have p1 : 2 ^ (k + j + 3) ≤ 3 ^ (B - 4) := Nat.le_trans (two_three _) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_add 2 (k + j) 3] at p1
    have k0 := k_small hN j
    have k7 : 7 ≤ k + j := by
      rcases Nat.lt_or_ge (k + j) 7 with h | h
      · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt h); omega
      · exact h
    obtain ⟨R2, h2, z⟩ := step4' (k := k + j) hM k0 (by omega) (by omega) (by omega) (by omega) h1
    exact ⟨R2, h2, r1.trans (reach3 k7 z)⟩

end Trio
