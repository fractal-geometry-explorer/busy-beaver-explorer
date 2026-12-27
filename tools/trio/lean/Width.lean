import Compact

/-!
# One width, for blocks of any size, while the long block does not fill

What the blocks do to the runs of visits of one width, for every length and every value:

* `flush`: a block of zeros gets `E^x C^n` and passes on `E^q C^n'`, with `q ≥ x / 3^m`, and is zero again;
* `wiped`: a counter gets `C^q E^n`: the looks wipe it, then it counts;
* `long0`, `longv`: the long block, as long as its value stays below its four top digits. Its looks wipe it and only the
  glider can leave it, so what goes on is `E^g` with `g` 0 or 5 and then looks;
* `tail_ok`: the counter of at most three digits and the last block. The counter gets at most 5 looks and then many visits in `E`,
  and 5 looks on such a counter leave a half-cleared digit only at its top (40 cases, `five`), where the visits in `E` that
  follow just drop it. So this pair always gets through, and keeps its form.
-/

namespace Trio

open TM

theorem ua {l l' : List St} {X Y : Tape} (hl : CE l) (hd : dbl l = l') (h : ZAns l' X Y) : ZAns l (us 1 X) (us 1 Y) :=
  us_word 1 l hl (by subst hd; exact h)

theorem CE_C (n : Nat) : CE (rp n .C) := CE_rp (.inl rfl)
theorem CE_E (n : Nat) : CE (rp n .E) := CE_rp (.inr rfl)

theorem rp_zero (s : St) : rp 0 s = [] := rfl

/-- `n` looks on a wiped block at the end of the tape. -/
theorem last_looks {m x c n : Nat} (h : Wipes m x c 0) (hc : c ≤ n) :
    ZAns (rp n .C) (zblk m x blank) (zblk (m + (n - c)) 0 blank) := by
  have e1 : rp n .C = rp c .C ++ rp (n - c) .C := by rw [← rp_add, Nat.add_sub_cancel' hc]
  rw [e1]
  exact zans_concat (h _ _ (.nil _)) (growN m (n - c))

theorem small10 : ∀ b, b ≤ 5 → (wp 20 6 (2 * b)).any (fun p => p.1 ≤ 12 ∧ p.2 = 0) = true := by decide

theorem small_wipe {b m : Nat} (hb : b ≤ 5) (hm : 6 ≤ m) : ∃ c, c ≤ 12 ∧ Wipes m (2 * b) c 0 := by
  have h := small10 b hb
  cases hw : wp 20 6 (2 * b) with
  | none => simp [hw] at h
  | some p =>
    simp only [hw, Option.any_some, decide_eq_true_eq] at h
    obtain ⟨n, rfl⟩ : ∃ n, m = 6 + n := ⟨m - 6, by omega⟩
    have h1 := wp_ok 20 (c := p.1) (e := p.2) hw
    rw [h.2] at h1
    exact ⟨p.1, h.1, wipes_extend n (by omega) h1⟩

/-- The last block, zero at the start: a few visits, then many visits in `E`. -/
theorem last_ok (a : Nat) {b q m : Nat} (hb : b ≤ 5) (hq : 12 ≤ q) (hm : 6 ≤ m) :
    ∃ m', m ≤ m' ∧ ZAns (rp a .E ++ rp b .C ++ rp q .E) (us 1 (zblk m 0 blank)) (us 1 (zblk m' 0 blank)) := by
  obtain ⟨c, hc, hw⟩ := small_wipe (m := m + a) hb (by omega)
  refine ⟨m + a + (q - c), by omega, ?_⟩
  refine ua (CE_append (CE_append (CE_E a) (CE_C b)) (CE_E q)) (by rw [dbl_append, dbl_append, dbl_E, dbl_C, dbl_E]) ?_
  refine zans_concat (zans_concat (growN m a) ?_) (last_looks hw (by omega))
  have hlt : 2 * b < 3 ^ (m + a) :=
    Nat.lt_of_lt_of_le (by omega : 2 * b < 3 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
  have := zcount_all (m + a) (2 * b) 0 (pow3_pos _) (X := blank) (Y := blank)
    (by rw [Nat.zero_add, Nat.div_eq_of_lt hlt]; exact .nil _)
  rwa [Nat.zero_add, Nat.mod_eq_of_lt hlt] at this

/-! ## The counter with at most three digits -/

/-- After 5 looks: a value and `E^a C^b` with `a, b ≤ 5`, or a half-cleared top digit over zeros and nothing. -/
def fiveC (m v : Nat) : Bool :=
  match lks 6 5 m (.val v) with
  | some (o, .val w) => fits m w && (List.range 6).any fun a => (List.range 6).any fun b => exs o == rp a .E ++ rp b .C
  | some (o, .hole p _) => p + 1 == m && exs o == []
  | none => false

theorem five : ∀ m, m ≤ 3 → ∀ v, v < 3 ^ m → fiveC m v = true := by decide +kernel

theorem count_run {m v n : Nat} (hv : v < 3 ^ m) {X Y : Tape} (h : ZAns (rp ((v + n) / 3 ^ m) .E) X Y) :
    ZAns (rp n .E) (zblk m v X) (zblk m ((v + n) % 3 ^ m) Y) := zcount_all m n v hv h

theorem pow3_le27 {m : Nat} (h : m ≤ 3) : 3 ^ m ≤ 27 := Nat.pow_le_pow_right (n := 3) (by decide) h

theorem div_ge {n q d : Nat} (hd : 0 < d) (h : q * d ≤ n) : q ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr h

/-- The counter and the last block, after the first few visits. -/
def tail (m v m' : Nat) : Tape := us 1 (zblk m v (us 1 (zblk m' 0 blank)))

theorem tail_ok (e : Nat) {g n m v m' : Nat} (hg : g = 0 ∨ g = 5) (hn : 250 ≤ n) (hm : m ≤ 3) (hv : v < 3 ^ m)
    (hm' : 6 ≤ m') : ∃ m1 v1 m1', m1 ≤ 3 ∧ v1 < 3 ^ m1 ∧ 6 ≤ m1' ∧
      ZAns (rp e .C ++ rp g .E ++ rp n .C) (tail m v m') (tail m1 v1 m1') := by
  have hd := pow3_pos m
  have h27 := pow3_le27 hm
  -- the visits in `E` at the start
  obtain ⟨m2, hm2, h1⟩ := last_ok 0 (b := 0) (q := 12) (by decide) (by decide) hm'
  have hword : dbl (rp e .C ++ rp g .E ++ rp n .C) = rp (2 * e) .E ++ rp g .C ++ rp (2 * n) .E := by
    rw [dbl_append, dbl_append, dbl_C, dbl_E, dbl_C]
  have hCE : CE (rp e .C ++ rp g .E ++ rp n .C) := CE_append (CE_append (CE_C e) (CE_E g)) (CE_C n)
  let v2 := (v + 2 * e) % 3 ^ m
  let a := (v + 2 * e) / 3 ^ m
  have hv2 : v2 < 3 ^ m := Nat.mod_lt _ hd
  rcases hg with rfl | rfl
  · -- no glider: only visits in `E`
    have hq : 12 ≤ (v2 + 2 * n) / 3 ^ m := div_ge hd (by
      have := Nat.mul_le_mul_left 12 h27; omega)
    obtain ⟨m3, hm3, h3⟩ := last_ok a (b := 0) (by decide) hq hm'
    refine ⟨m, (v2 + 2 * n) % 3 ^ m, m3, hm, Nat.mod_lt _ hd, by omega, ?_⟩
    refine ua hCE hword ?_
    rw [rp_zero, List.append_nil] at h3 ⊢
    obtain ⟨Z, h4, h5⟩ := zans_append _ h3
    exact zans_concat (count_run hv h4) (count_run hv2 h5)
  · have h5 := five m hm v2 hv2
    unfold fiveC at h5
    split at h5
    · rename_i o w hl
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h5
      obtain ⟨hw, a', ha', b', hb', ho⟩ := h5
      have hw := fits_ok hw
      have hq : 12 ≤ (w + 2 * n) / 3 ^ m := div_ge hd (by have := Nat.mul_le_mul_left 12 h27; omega)
      obtain ⟨m3, hm3, h3⟩ := last_ok (a + a') (b := b') (by omega) hq hm'
      refine ⟨m, (w + 2 * n) % 3 ^ m, m3, hm, Nat.mod_lt _ hd, by omega, ?_⟩
      refine ua hCE hword ?_
      rw [rp_add, List.append_assoc (rp a .E)] at h3
      obtain ⟨Z2, h34, h6⟩ := zans_append _ h3
      obtain ⟨Z1, h3, h4⟩ := zans_append _ h34
      have hC : CE (exs o) := by rw [ho]; exact CE_append (CE_E _) (CE_C _)
      exact zans_concat (zans_concat (count_run hv h3) (lks_ok _ hl (zans_zt (by rw [ho]; exact h4) hC))) (count_run hw h6)
    · rename_i o p w hl
      simp only [Bool.and_eq_true, beq_iff_eq] at h5
      obtain ⟨rfl, ho⟩ := h5
      have hp27 : 3 ^ p ≤ 9 := Nat.pow_le_pow_right (n := 3) (by decide) (by omega : p ≤ 2)
      have hp := pow3_pos p
      -- the visits in `E` drop the top digit, and the last block gets a digit 0 at its bottom
      have hq : 12 ≤ (0 + (2 * n - 3 ^ p)) / 3 ^ p := div_ge hp (by omega)
      have hm6 : 6 ≤ m' + a + 1 := Nat.le_succ_of_le (Nat.le_trans hm' (Nat.le_add_right m' a))
      obtain ⟨m3, hm3, h3⟩ := last_ok 0 (b := 0) (m := m' + a + 1) (by decide) hq hm6
      refine ⟨p, (0 + (2 * n - 3 ^ p)) % 3 ^ p, m3, by omega, Nat.mod_lt _ hp, Nat.le_trans hm6 hm3, ?_⟩
      refine ua hCE hword ?_
      have ga : ZAns (rp a .E) (us 1 (zblk m' 0 blank)) (us 1 (zblk (m' + a) 0 blank)) :=
        ua (CE_E a) (dbl_E a) (growN m' a)
      have g5 := lks_ok _ hl (X := us 1 (zblk (m' + a) 0 blank)) (Y := us 1 (zblk (m' + a) 0 blank))
        (by rw [ho]; exact .nil _)
      refine zans_concat (zans_concat (count_run hv ga) g5) ?_
      have e2 : rp (2 * n) .E = rp (3 ^ p) .E ++ rp (2 * n - 3 ^ p) .E := by rw [← rp_add, Nat.add_sub_cancel' (by omega)]
      rw [e2]
      have e3 : ∀ X, bt (p + 1) (.hole p w) X = zblk p 0 (app hw X) := by
        intro X
        show zblk p 0 (app hw (zblk (p + 1 - p - 1) w X)) = _
        rw [(by omega : p + 1 - p - 1 = 0)]; rfl
      rw [e3]
      refine zans_concat (Y := zblk p 0 (us 1 (zblk (m' + a + 1) 0 blank))) ?_ (count_run hp ?_)
      · have := zcount_all p (3 ^ p) 0 hp (X := app hw (us 1 (zblk (m' + a) 0 blank)))
          (Y := app w6 (us 1 (zblk (m' + a) 0 blank)))
          (by rw [Nat.zero_add, Nat.div_self hp]; exact .cons (hole_E _) (.nil _))
        rw [Nat.zero_add, Nat.mod_self] at this
        exact this
      · exact h3
    · simp at h5

/-! ## The blocks in front of it -/

/-- A block of zeros gets `E^x C^n`: it is zero again, and passes on `E^q C^n'`. -/
theorem flush {m x n : Nat} (hn : 2 * m ≤ n) : ∃ q n', x / 3 ^ m ≤ q ∧ q ≤ x / 3 ^ m + 4 * m ∧ n - 2 * m ≤ n' ∧ n' ≤ n ∧
    ∀ X Y, ZAns (rp q .E ++ rp n' .C) X Y → ZAns (rp x .E ++ rp n .C) (zblk m 0 X) (zblk m 0 Y) := by
  obtain ⟨c, e, hc, he, hw⟩ := wipes_ex m (x % 3 ^ m) (Nat.mod_lt _ (pow3_pos m))
  refine ⟨x / 3 ^ m + e, n - c, by omega, by omega, by omega, by omega, fun X Y h => ?_⟩
  rw [rp_add, List.append_assoc] at h
  obtain ⟨Z, h1, h2⟩ := zans_append _ h
  have := zcount_all m x 0 (pow3_pos m) (by rw [Nat.zero_add]; exact h1)
  rw [Nat.zero_add] at this
  exact zans_concat this (wipes_run hw (by omega) h2)

/-- A counter gets many looks and then `n` visits in `E`. -/
theorem wiped {m v q n : Nat} (hv : v < 3 ^ m) (hq : 2 * m ≤ q) : ∃ e q', q' ≤ q ∧
    ∀ X Y, ZAns (rp e .E ++ rp q' .C ++ rp (n / 3 ^ m) .E) X Y →
      ZAns (rp q .C ++ rp n .E) (zblk m v X) (zblk m (n % 3 ^ m) Y) := by
  obtain ⟨c, e, hc, he, hw⟩ := wipes_ex m v hv
  refine ⟨e, q - c, by omega, fun X Y h => ?_⟩
  obtain ⟨Z, h1, h2⟩ := zans_append _ h
  have := count_run (n := n) (pow3_pos m) (X := Z) (Y := Y) (by rw [Nat.zero_add]; exact h2)
  rw [Nat.zero_add] at this
  exact zans_concat (wipes_run hw (by omega) h1) this

/-- The long block showing `v` gets `n` looks. -/
theorem longv {M v n : Nat} (hM : 4 ≤ M) (hv : v ≤ 3 ^ (M - 4)) (hn : 2 * M ≤ n) : ∃ g n', (g = 0 ∨ g = 5) ∧ n - 2 * M ≤ n' ∧
    ∀ X Y, ZAns (rp g .E ++ rp n' .C) X Y → ZAns (rp n .C) (zblk M v X) (zblk M 0 Y) := by
  obtain ⟨c, e, hc, he, hw⟩ := wipes_low 0 (M - 4) v (by omega)
  have eM : M - 4 + (0 + 4) = M := by omega
  rw [eM] at hc hw
  exact ⟨e, n - c, he, by omega, fun X Y h => wipes_run hw (by omega) h⟩

theorem low_lt {M v : Nat} (hM : 4 ≤ M) (hv : v ≤ 3 ^ (M - 4)) : v < 3 ^ M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 4 := ⟨M - 4, by omega⟩
  rw [Nat.add_sub_cancel] at hv
  have := pow3_pos m
  have : (3:Nat) ^ (m + 4) = 3 ^ m * 81 := Nat.pow_add 3 m 4
  omega

/-- The long block, zero, with the pair behind it, gets `C^e E^x C^n`. -/
theorem long0 (e : Nat) {M x n m v m' : Nat} (hM : 4 ≤ M) (hx : x ≤ 3 ^ (M - 4)) (hn : 2 * M + 250 ≤ n)
    (hm : m ≤ 3) (hv : v < 3 ^ m) (hm' : 6 ≤ m') : ∃ m1 v1 m1', m1 ≤ 3 ∧ v1 < 3 ^ m1 ∧ 6 ≤ m1' ∧
      ZAns (rp e .C ++ rp x .E ++ rp n .C) (zblk M 0 (tail m v m')) (zblk M 0 (tail m1 v1 m1')) := by
  obtain ⟨g, n', hg, hn', h⟩ := longv hM hx (by omega : 2 * M ≤ n)
  obtain ⟨m1, v1, m1', a1, a2, a3, ht⟩ := tail_ok e hg (by omega : 250 ≤ n') hm hv hm'
  refine ⟨m1, v1, m1', a1, a2, a3, ?_⟩
  rw [List.append_assoc] at ht
  obtain ⟨Z, h1, h2⟩ := zans_append _ ht
  have hlt := low_lt hM hx
  have := zcount_all M x 0 (pow3_pos M) (X := Z) (Y := Z) (by rw [Nat.zero_add, Nat.div_eq_of_lt hlt]; exact .nil _)
  rw [Nat.zero_add, Nat.mod_eq_of_lt hlt] at this
  exact zans_concat (zans_concat (zpass_all M e h1) this) (h _ _ h2)

/-- **The first two machines**: a block of zeros (`m1` digits), a counter (`m2`), the long block (`M`) and the last pair get
`E^x C^n`. -/
theorem chain {m1 m2 M x n u m v m' : Nat} (hu : u < 3 ^ m2) (hM : 4 ≤ M) (hm : m ≤ 3) (hv : v < 3 ^ m) (hm' : 6 ≤ m')
    (hx : 2 * m2 * 3 ^ m1 ≤ x) (hfill : 2 * (x / 3 ^ m1 + 4 * m1) ≤ 3 ^ (M - 4))
    (hn : (2 * M + 250) * 3 ^ m2 + 4 * m1 ≤ n) :
    ∃ u1 m1x v1 m1', u1 < 3 ^ m2 ∧ m1x ≤ 3 ∧ v1 < 3 ^ m1x ∧ 6 ≤ m1' ∧
      ZAns (rp x .E ++ rp n .C) (zblk m1 0 (us 1 (zblk m2 u (us 1 (zblk M 0 (tail m v m'))))))
        (zblk m1 0 (us 1 (zblk m2 u1 (us 1 (zblk M 0 (tail m1x v1 m1')))))) := by
  have hq0 : 2 * m2 ≤ x / 3 ^ m1 := div_ge (pow3_pos m1) hx
  obtain ⟨q, n1, hq, hq', hn1, hn1', h1⟩ := flush (m := m1) (x := x) (n := n) (by omega)
  obtain ⟨e, q', hqq, h2⟩ := wiped (n := 2 * n1) hu (by omega : 2 * m2 ≤ q)
  have hy : 2 * M + 250 ≤ 2 * n1 / 3 ^ m2 := div_ge (pow3_pos m2) (by omega)
  obtain ⟨m1x, v1, m1', a1, a2, a3, h3⟩ := long0 e (x := 2 * q') hM (by omega) hy hm hv hm'
  refine ⟨2 * n1 % 3 ^ m2, m1x, v1, m1', Nat.mod_lt _ (pow3_pos m2), a1, a2, a3, h1 _ _ ?_⟩
  refine ua (CE_append (CE_E _) (CE_C _)) (by rw [dbl_append, dbl_E, dbl_C]) (h2 _ _ ?_)
  exact ua (CE_append (CE_append (CE_E _) (CE_C _)) (CE_E _)) (by rw [dbl_append, dbl_append, dbl_E, dbl_C, dbl_E]) h3

/-- **The third machine**: the long block showing `v` gets `E^a C^b E^c` (through `(011)^6`). -/
theorem chain3 {M a b c w m v m' : Nat} (hM : 4 ≤ M) (hw : w + a ≤ 3 ^ (M - 4)) (hc : c ≤ 3 ^ (M - 4))
    (hb : 2 * M + 250 ≤ b) (hm : m ≤ 3) (hv : v < 3 ^ m) (hm' : 6 ≤ m') : ∃ m1 v1 m1', m1 ≤ 3 ∧ v1 < 3 ^ m1 ∧ 6 ≤ m1' ∧
      ZAns (rp a .E ++ rp b .C ++ rp c .E) (zblk M w (tail m v m')) (zblk M c (tail m1 v1 m1')) := by
  obtain ⟨g, n', hg, hn', h⟩ := longv hM hw (by omega : 2 * M ≤ b)
  obtain ⟨m1, v1, m1', a1, a2, a3, ht⟩ := tail_ok 0 hg (by omega : 250 ≤ n') hm hv hm'
  refine ⟨m1, v1, m1', a1, a2, a3, ?_⟩
  have l1 := low_lt hM hw
  have l2 := low_lt hM hc
  have c1 := count_run (n := a) (by omega : w < 3 ^ M) (X := tail m v m') (Y := tail m v m')
    (by rw [Nat.div_eq_of_lt l1]; exact .nil _)
  rw [Nat.mod_eq_of_lt l1] at c1
  have c2 := count_run (n := c) (pow3_pos M) (X := tail m1 v1 m1') (Y := tail m1 v1 m1')
    (by rw [Nat.zero_add, Nat.div_eq_of_lt l2]; exact .nil _)
  rw [Nat.zero_add, Nat.mod_eq_of_lt l2] at c2
  rw [rp_zero, List.nil_append] at ht
  exact zans_concat (zans_concat c1 (h _ _ ht)) c2

end Trio
