import Runs
import Width

/-!
# None of the three machines halts before its long block fills

`Runs.lean` follows each machine to a width where the counter at the far end has at most three digits. `Width.lean` shows that
from there every width leads to a tape of the same form, as long as the long block does not fill. Together:

* `machine1_runs`: `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` reaches width 2,114,973,785,529,663 (long block of
  1,334,399,889,591,203 digits), so it does not halt in the first `2 ^ 2114973785529663` steps;
* `machine2_runs`: `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` reaches width 2.3896…·10^74 (about 1.5·10^74 digits), so it does not
  halt in the first 2 to that power steps;
* `machine3_runs`: `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` reaches width 64,543,872,998 (40,722,649,898 digits), so it does not
  halt in the first `2 ^ 64543872998` steps.

Everything is checked by the kernel, except that the third machine starts from `start13` (`Long4.lean`, 31,860,224 steps by
compiled code).
-/

set_option exponentiation.threshold 5000
set_option maxRecDepth 20000

namespace Trio

open TM

/-- From width `k` with `X` right of the seam the machine comes to width `k'` with `Z`, after at least `2^k' - 2^k` steps. -/
def Reach (k : Nat) (X : Tape) (k' : Nat) (Z : Tape) : Prop :=
  ∃ n, 2 ^ k' ≤ n + 2 ^ k ∧ steps n ⟨counter k 0, X, .A⟩ = some ⟨counter k' 0, Z, .A⟩

theorem Reach.refl (k : Nat) (X : Tape) : Reach k X k X := ⟨0, by omega, rfl⟩

theorem Reach.trans {k1 k2 k3 : Nat} {X Y Z : Tape} (h1 : Reach k1 X k2 Y) (h2 : Reach k2 Y k3 Z) : Reach k1 X k3 Z := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  exact ⟨a + b, by omega, steps_seq Trio.trans h1 h2⟩

theorem reach_round {k K K' : Nat} {X Y Z : Tape} (hA : Visits .A (3 * 2 ^ k) K X Y) (hE : Visits .E (3 * 2 ^ k) K' Y Z) :
    Reach k X (k + 1) Z := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  exact ⟨_, by rw [Nat.pow_succ]; omega, round k hA hE⟩

/-- One width of the first two machines. -/
theorem reach1 {k : Nat} {R R' : Tape} (h : ZAns (sched1 (2 ^ k)) R R') : Reach k (app U R) (k + 1) (app U R') := by
  obtain ⟨Y, h1, h2⟩ := zans_append _ h
  obtain ⟨K, hK⟩ := phaseA_U _ _ _ h1
  obtain ⟨K', hK'⟩ := phaseE_U _ _ _ h2
  exact reach_round hK hK'

/-- What stands right of the seam on the third machine, in front of the tape `R`. -/
def front3 (k : Nat) (R : Tape) : Tape := app P0 (blk 0 (zb (vst (2 ^ k)) R))

/-- One width of the third machine. -/
theorem reach3 {k : Nat} (hk : 7 ≤ k) {R R' : Tape} (h : ZAns (sched3 (2 ^ k)) R R') :
    Reach k (front3 k R) (k + 1) (front3 (k + 1) R') := by
  have hN : 128 ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (by decide) hk
  have hz := width3 _ hN h
  have hv : bE (2 ^ k) % 81 = vst (2 ^ (k + 1)) := vst_next' k 0
  rw [hv] at hz
  obtain ⟨Y, h1, h2⟩ := width _ (by omega) hz
  obtain ⟨K, hK⟩ := phaseA3 _ _ _ h1
  obtain ⟨K', hK'⟩ := phaseE3 _ _ _ h2
  exact reach_round hK hK'

theorem runC1 (n : Nat) : ∀ {k : Nat} {L L' : Lay}, runC sch1 n k L = some L' →
    Reach k (app U (ltc L)) (k + n) (app U (ltc L')) := by
  induction n with
  | zero => intro k L L' h; simp only [runC, Option.some.injEq] at h; subst h; exact .refl _ _
  | succ n ih =>
    intro k L L' h
    unfold runC at h
    cases hf : feed 400 (sch1 k) L with
    | none => rw [hf] at h; cases h
    | some L1 =>
      rw [hf] at h
      have h1 := feed_zans hf (by rw [sch1_ex]; exact CE_sched1 _)
      rw [sch1_ex] at h1
      have := (reach1 h1).trans (ih (L' := L') h)
      rwa [(by omega : k + 1 + n = k + (n + 1))] at this

theorem runC3 (n : Nat) : ∀ {k : Nat} {L L' : Lay}, 7 ≤ k → runC sch3 n k L = some L' →
    Reach k (front3 k (ltc L)) (k + n) (front3 (k + n) (ltc L')) := by
  induction n with
  | zero => intro k L L' _ h; simp only [runC, Option.some.injEq] at h; subst h; exact .refl _ _
  | succ n ih =>
    intro k L L' hk h
    unfold runC at h
    cases hf : feed 400 (sch3 k) L with
    | none => rw [hf] at h; cases h
    | some L1 =>
      rw [hf] at h
      have h1 := feed_zans hf (by rw [sch3_ex]; exact CE_sched3 _)
      rw [sch3_ex] at h1
      have := (reach3 hk h1).trans (ih (L' := L') (by omega) h)
      rwa [(by omega : k + 1 + n = k + (n + 1))] at this

/-! ## The forms -/

/-- First machine: `(011)^2`, 31 digits 0, a counter of 4 digits, the long block (0), the last pair. -/
def Form1 (M : Nat) (R : Tape) : Prop := ∃ u m v m', u < 3 ^ 4 ∧ m ≤ 3 ∧ v < 3 ^ m ∧ 6 ≤ m' ∧
  R = us 2 (zblk 31 0 (us 1 (zblk 4 u (us 1 (zblk M 0 (tail m v m'))))))

/-- Second machine: two digits 0, `(011)^2`, 149 digits 0, a counter of 2 digits, the long block (0), the last pair. -/
def Form2 (M : Nat) (R : Tape) : Prop := ∃ u m v m', u < 3 ^ 2 ∧ m ≤ 3 ∧ v < 3 ^ m ∧ 6 ≤ m' ∧
  R = zblk 2 0 (us 2 (zblk 149 0 (us 1 (zblk 2 u (us 1 (zblk M 0 (tail m v m')))))))

/-- Third machine: `(011)^6`, the long block showing `w`, the last pair. -/
def Form3 (M k : Nat) (R : Tape) : Prop := ∃ w m v m', w ≤ 2 ^ k ∧ m ≤ 3 ∧ v < 3 ^ m ∧ 6 ≤ m' ∧
  R = us 6 (zblk M w (tail m v m'))

theorem dbls2 (a b : Nat) : dbls 2 (rp a .E ++ rp b .C) = rp (2 * a) .E ++ rp (2 * b) .C := by
  simp only [dbls, dbl_append, dbl_E, dbl_C]

theorem fill_ok {a b x P : Nat} (ha : 0 < a) (hx : 4 * x ≤ a * P) (hb : 16 * b ≤ P) : 2 * (x / a + 4 * b) ≤ P := by
  have : x / a * 4 ≤ P := by
    apply Nat.le_of_mul_le_mul_left _ ha
    have := Nat.mul_div_le x a
    rw [← Nat.mul_assoc]; omega
  omega

theorem pow3_big {M : Nat} (hM : 100 ≤ M) : 100000 ≤ 3 ^ (M - 4) :=
  Nat.le_trans (by decide) (Nat.pow_le_pow_right (n := 3) (i := 20) (by decide) (by omega))

/-- The sizes in a width of the first machine; `T = 3^31`, `P = 3^(M-4)`, `N = 2^k`. -/
theorem arith1 {M N T P : Nat} (h0 : 0 < T) (hP : 100000 ≤ P) (hM : 200 * M ≤ N) (hT : 4 * T ≤ N) (h100 : 100 ≤ M)
    (hf : 8 * N ≤ T * P) : 2 * 4 * T ≤ 2 * N ∧ 2 * (2 * N / T + 4 * 31) ≤ P ∧ (2 * M + 250) * 3 ^ 4 + 4 * 31 ≤ 2 * (3 * N) :=
  ⟨by omega, fill_ok h0 (by omega) (by omega), by rw [(by decide : 3 ^ 4 = 81)]; omega⟩

/-- The sizes in a width of the second machine; `T = 3^149`, and `E^q C^n` is what the first block passes on. -/
theorem arith2 {M N T P q n : Nat} (h0 : 0 < T) (hP : 100000 ≤ P) (hM : 200 * M ≤ N) (hT : 18 * T + 18 ≤ N) (h100 : 100 ≤ M)
    (hf : 4 * N ≤ T * P) (hq : N / 3 ^ 2 ≤ q) (hq' : q ≤ N / 3 ^ 2 + 4 * 2) (hn : 3 * N - 2 * 2 ≤ n) :
    2 * 2 * T ≤ 2 * q ∧ 2 * (2 * q / T + 4 * 149) ≤ P ∧ (2 * M + 250) * 3 ^ 2 + 4 * 149 ≤ 2 * n :=
  ⟨by omega, fill_ok h0 (by omega) (by omega), by rw [(by decide : 3 ^ 2 = 9)] at *; omega⟩

theorem step1 {M k : Nat} (hM : 100 ≤ M) (hk : 117 ≤ k) (hMk : 200 * M ≤ 2 ^ 117) (hf : 8 * 2 ^ k ≤ 3 ^ 31 * 3 ^ (M - 4))
    {R : Tape} (h : Form1 M R) : ∃ R', Form1 M R' ∧ ZAns (sched1 (2 ^ k)) R R' := by
  obtain ⟨u, m, v, m', hu, hm, hv, hm', rfl⟩ := h
  have hN : 2 ^ 117 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hT : 4 * 3 ^ 31 ≤ 2 ^ k := Nat.le_trans (by decide) hN
  obtain ⟨b1, b2, b3⟩ := arith1 (pow3_pos 31) (pow3_big hM) (Nat.le_trans hMk hN) hT hM hf
  obtain ⟨u1, m1, v1, m1', a0, a1, a2, a3, h1⟩ := chain hu (Nat.le_trans (by decide) hM) hm hv hm' b1 b2 b3
  exact ⟨_, ⟨u1, m1, v1, m1', a0, a1, a2, a3, rfl⟩, us_word 2 _ (CE_sched1 _) (by rw [sched1, dbls2]; exact h1)⟩

theorem step2 {M k : Nat} (hM : 100 ≤ M) (hk : 326 ≤ k) (hMk : 200 * M ≤ 2 ^ 326) (hf : 4 * 2 ^ k ≤ 3 ^ 149 * 3 ^ (M - 4))
    {R : Tape} (h : Form2 M R) : ∃ R', Form2 M R' ∧ ZAns (sched1 (2 ^ k)) R R' := by
  obtain ⟨u, m, v, m', hu, hm, hv, hm', rfl⟩ := h
  have hN : 2 ^ 326 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hT : 18 * 3 ^ 149 + 18 ≤ 2 ^ k := Nat.le_trans (by decide) hN
  have h4 : 2 * 2 ≤ 3 * 2 ^ k := Nat.le_trans (by decide) (Nat.mul_le_mul_left 3 hN)
  obtain ⟨q, n, hq, hq', hn, _, h0⟩ := flush (m := 2) (x := 2 ^ k) (n := 3 * 2 ^ k) h4
  obtain ⟨b1, b2, b3⟩ := arith2 (pow3_pos 149) (pow3_big hM) (Nat.le_trans hMk hN) hT hM hf hq hq' hn
  obtain ⟨u1, m1, v1, m1', a0, a1, a2, a3, h1⟩ := chain hu (Nat.le_trans (by decide) hM) hm hv hm' b1 b2 b3
  refine ⟨_, ⟨u1, m1, v1, m1', a0, a1, a2, a3, rfl⟩, h0 _ _ ?_⟩
  exact us_word 2 _ (CE_append (CE_E _) (CE_C _)) (by rw [dbls2]; exact h1)

theorem dbls6 (a b c : Nat) : dbls 6 (rp a .E ++ rp b .C ++ rp c .E) = rp (8 * a) .E ++ rp (8 * b) .C ++ rp (8 * c) .E := by
  simp only [dbls, dbl_append, dbl_E, dbl_C, (by omega : ∀ n, 2 * (2 * (2 * n)) = 8 * n)]

theorem W3_len : ∀ u, u < 81 → (W3 u).length ≤ 5 := by decide

theorem step3 {M k : Nat} (hM : 100 ≤ M) (hk : 75 ≤ k) (hMk : 200 * M ≤ 2 ^ 75) (hf : 2 * 2 ^ k ≤ 3 ^ (M - 4))
    {R : Tape} (h : Form3 M k R) : ∃ R', Form3 M (k + 1) R' ∧ ZAns (sched3 (2 ^ k)) R R' := by
  obtain ⟨w, m, v, m', hw, hm, hv, hm', rfl⟩ := h
  have hN : 2 ^ 75 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hvst : vst (2 ^ k) < 81 := Nat.mod_lt _ (by decide)
  have ha := W3_len _ hvst
  have hf3 := f3_le _ hvst
  have hbE : bE (2 ^ k) ≤ 4 * 2 ^ k := by unfold bE; omega
  have hc : 8 * (bE (2 ^ k) / 81) ≤ 2 ^ k := by omega
  obtain ⟨m1, v1, m1', a1, a2, a3, h1⟩ := chain3 (M := M) (a := 8 * (W3 (vst (2 ^ k))).length)
    (b := 8 * (2 * 2 ^ k / 27 - f3 (vst (2 ^ k)) + (W (2 * 2 ^ k % 27)).length)) (c := 8 * (bE (2 ^ k) / 81)) (w := w)
    (by omega) (by omega) (by omega) (by omega) hm hv hm'
  refine ⟨_, ⟨8 * (bE (2 ^ k) / 81), m1, v1, m1', by rw [Nat.pow_succ]; omega, a1, a2, a3, rfl⟩, us_word 6 _ (CE_sched3 _) ?_⟩
  have hW : W3 (vst (2 ^ k)) = rp (W3 (vst (2 ^ k))).length .E := List.eq_replicate_of_mem (W3_E _ hvst)
  unfold sched3
  generalize hl : (W3 (vst (2 ^ k))).length = l at h1 hW
  rw [hW, dbls6]
  exact h1

/-! ## Up to the filling -/

theorem climb1 {M W : Nat} (hM : 100 ≤ M) (hMk : 200 * M ≤ 2 ^ 117) (hf : 2 ^ (W + 2) ≤ 3 ^ 31 * 3 ^ (M - 4)) {R : Tape}
    (h : Form1 M R) (j : Nat) (hj : 117 + j ≤ W) : ∃ R', Form1 M R' ∧ Reach 117 (app U R) (117 + j) (app U R') := by
  induction j with
  | zero => exact ⟨R, h, .refl _ _⟩
  | succ j ih =>
    obtain ⟨R1, h1, r1⟩ := ih (by omega)
    have hp : 2 ^ (117 + j + 3) ≤ 2 ^ (W + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add 2 (117 + j) 3] at hp
    obtain ⟨R2, h2, z⟩ := step1 (k := 117 + j) hM (by omega) hMk (by omega) h1
    exact ⟨R2, h2, r1.trans (reach1 z)⟩

theorem climb2 {M W : Nat} (hM : 100 ≤ M) (hMk : 200 * M ≤ 2 ^ 326) (hf : 2 ^ (W + 1) ≤ 3 ^ 149 * 3 ^ (M - 4)) {R : Tape}
    (h : Form2 M R) (j : Nat) (hj : 326 + j ≤ W) : ∃ R', Form2 M R' ∧ Reach 326 (app U R) (326 + j) (app U R') := by
  induction j with
  | zero => exact ⟨R, h, .refl _ _⟩
  | succ j ih =>
    obtain ⟨R1, h1, r1⟩ := ih (by omega)
    have hp : 2 ^ (326 + j + 2) ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add 2 (326 + j) 2] at hp
    obtain ⟨R2, h2, z⟩ := step2 (k := 326 + j) hM (by omega) hMk (by omega) h1
    exact ⟨R2, h2, r1.trans (reach1 z)⟩

theorem climb3 {M W : Nat} (hM : 100 ≤ M) (hMk : 200 * M ≤ 2 ^ 75) (hf : 2 ^ W ≤ 3 ^ (M - 4)) {R : Tape}
    (h : Form3 M 75 R) (j : Nat) (hj : 75 + j ≤ W) :
    ∃ R', Form3 M (75 + j) R' ∧ Reach 75 (front3 75 R) (75 + j) (front3 (75 + j) R') := by
  induction j with
  | zero => exact ⟨R, h, .refl _ _⟩
  | succ j ih =>
    obtain ⟨R1, h1, r1⟩ := ih (by omega)
    have hp : 2 ^ (75 + j + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add 2 (75 + j) 1] at hp
    obtain ⟨R2, h2, z⟩ := step3 (k := 75 + j) hM (by omega) hMk (by omega) h1
    exact ⟨R2, h2, r1.trans (reach3 (by omega) z)⟩

/-- `2^50508 < 3^31867` gives almost the whole of `log 3 / log 2`. -/
theorem pow_cmp (q r s : Nat) (h : 2 ^ s ≤ 3 ^ r) : 2 ^ (50508 * q + s) ≤ 3 ^ (31867 * q + r) := by
  have h0 : 2 ^ 50508 ≤ 3 ^ 31867 := by decide +kernel
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h0 q) h

/-- No halt in the first `2^W` steps, from a configuration at width `W`. -/
theorem no_halt_before {c d : Cfg St} {n W : Nat} (h : steps n c = some d) (hn : 2 ^ W ≤ n) (t : Nat) (ht : t ≤ 2 ^ W) :
    steps t c ≠ none := by
  intro h0
  obtain ⟨b, rfl⟩ : ∃ b, n = t + b := ⟨n - t, by omega⟩
  obtain ⟨e, he⟩ := steps_le trans h
  cases h0.symm.trans he

theorem steps_rename (δ' : St → Bool → Option (Bool × Dir × St)) (g : St → St)
    (hδ : ∀ q b, δ' (g q) b = (trans q b).map (fun t => (t.1, t.2.1, g t.2.2))) (n : Nat) (c : Cfg St) :
    TM.steps δ' n (renameCfg g c) = (steps n c).map (renameCfg g) := by
  have h := step_renameCfg trans δ' g hδ
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h1 : TM.steps δ' (n + 1) (renameCfg g c) = (step δ' (renameCfg g c)).bind (TM.steps δ' n) := by
      rw [TM.steps]; cases step δ' (renameCfg g c) <;> rfl
    have h2 : TM.steps trans (n + 1) c = (step trans c).bind (TM.steps trans n) := by
      rw [TM.steps]; cases step trans c <;> rfl
    show _ = (TM.steps trans (n + 1) c).map _
    rw [h1, h2, h c]
    cases step trans c with
    | none => rfl
    | some c' => exact ih c'

theorem add_steps {a n k W : Nat} (h : 2 ^ W ≤ n + 2 ^ k) (ha : 2 ^ k ≤ a) : 2 ^ W ≤ a + n := by omega

theorem ltc1 (a M u m v m' : Nat) : ltc [(2, a, .val 0), (1, 4, .val u), (1, M, .val 0), (1, m, .val v), (1, m', .val 0)] =
    us 2 (zblk a 0 (us 1 (zblk 4 u (us 1 (zblk M 0 (tail m v m')))))) := rfl

theorem us2 (X : Tape) : us 1 (zblk 0 0 (us 1 X)) = us 2 X := rfl

theorem ltc2 (a b c M u m v m' : Nat) : ltc [(0, a, .val 0), (1, 0, .val 0), (1, b, .val 0), (1, c, .val u), (1, M, .val 0),
    (1, m, .val v), (1, m', .val 0)] =
    zblk a 0 (us 2 (zblk b 0 (us 1 (zblk c u (us 1 (zblk M 0 (tail m v m'))))))) := by
  rw [← us2]; rfl

theorem ltc3 (M w m v m' : Nat) : ltc [(6, M, .val w), (1, m, .val v), (1, m', .val 0)] =
    us 6 (zblk M w (tail m v m')) := rfl

theorem ltc0 (k M v : Nat) : ltc [(k, M, .val v)] = us k (zblk M v blank) := rfl

theorem form1_start : ∃ R, Form1 1334399889591203 R ∧ Reach 1 right1 117 (app U R) :=
  ⟨_, ⟨23, 3, 15, 1215572012606233079469047921367010, by decide, by decide, by decide, by decide, ltc1 _ _ _ _ _ _⟩, runC1 116 run1⟩

theorem form2_start : ∃ R, Form2 150770949527755462791108053396729046683945292533386151093043727222282872687 R ∧
    Reach 1 right2 326 (app U R) :=
  ⟨_, ⟨4, 3, 12, 9001031789230501746388838490150068727690294174979779219906538879266953885303995847842337900177582, by decide, by decide, by decide, by decide, ltc2 _ _ _ _ _ _ _ _⟩, runC1 325 run2⟩

theorem dt_zeros (n : Nat) : dt (List.replicate n .z0) blank = zblk n 0 blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; show app (zd 0) (dt _ blank) = app (zd 0) (zblk n 0 blank); rw [ih]

theorem dt_append (a b : List Dg) (X : Tape) : dt (a ++ b) X = dt a (dt b X) := by
  induction a with
  | nil => rfl
  | cons d a ih => show app (dw d) (dt (a ++ b) X) = app (dw d) (dt a (dt b X)); rw [ih]

theorem d13_low (X : Tape) : dt [.z2, .z1, .z2, .z2, .z1, .z0, .z2] X = zblk 7 1616 X := rfl

theorem d13_ext {n m : Nat} (h : m = 7 + n) :
    dt ([.z2, .z1, .z2, .z2, .z1, .z0, .z2] ++ List.replicate n .z0) blank = zblk m 1616 blank := by
  rw [dt_append, dt_zeros, d13_low, h, zblk_ext n 7 1616 blank (by decide)]

theorem d13_eq : dt d13 blank = zblk 2675 1616 blank := d13_ext (by decide)

theorem form3_start : ∃ R, Form3 40722649898 75 R ∧ Reach 13 (front3 13 (us 6 (dt d13 blank))) 75 (front3 75 R) := by
  refine ⟨_, ⟨7462505059349562806824, 3, 4, 1105556305077763646593, by decide, by decide, by decide, by decide, ltc3 _ _ _ _ _⟩, ?_⟩
  rw [d13_eq, ← ltc0]
  exact runC3 62 (by decide) run3

/-! The numbers of the three machines are put in only at the end, so that nothing tries to compute `2^W` or `3^M`. -/

theorem reaches1 {M W j q r s : Nat} (hW : 117 + j = W) (e1 : W + 2 = 50508 * q + s) (e2 : 31 + (M - 4) = 31867 * q + r)
    (hs : 2 ^ s ≤ 3 ^ r) (hM : 100 ≤ M) (hMk : 200 * M ≤ 2 ^ 117) (h0 : ∃ R, Form1 M R ∧ Reach 1 right1 117 (app U R)) :
    ∃ n R, 2 ^ W ≤ n ∧ Form1 M R ∧ steps n (blankCfg .D) = some ⟨counter W 0, app U R, .A⟩ := by
  obtain ⟨R0, f0, r0⟩ := h0
  have hp := pow_cmp q r s hs
  rw [← e1, ← e2, Nat.pow_add 3] at hp
  obtain ⟨R, f, r⟩ := climb1 hM hMk hp f0 j (Nat.le_of_eq hW)
  rw [hW] at r
  obtain ⟨n, hn, h⟩ := r0.trans r
  exact ⟨289 + n, R, add_steps hn (by decide), f, steps_seq trans start1 h⟩

theorem reaches2 {M W j q r s : Nat} (hW : 326 + j = W) (e1 : W + 1 = 50508 * q + s) (e2 : 149 + (M - 4) = 31867 * q + r)
    (hs : 2 ^ s ≤ 3 ^ r) (hM : 100 ≤ M) (hMk : 200 * M ≤ 2 ^ 326) (h0 : ∃ R, Form2 M R ∧ Reach 1 right2 326 (app U R)) :
    ∃ n R, 2 ^ W ≤ n ∧ Form2 M R ∧ steps n (blankCfg .E) = some ⟨counter W 0, app U R, .A⟩ := by
  obtain ⟨R0, f0, r0⟩ := h0
  have hp := pow_cmp q r s hs
  rw [← e1, ← e2, Nat.pow_add 3] at hp
  obtain ⟨R, f, r⟩ := climb2 hM hMk hp f0 j (Nat.le_of_eq hW)
  rw [hW] at r
  obtain ⟨n, hn, h⟩ := r0.trans r
  exact ⟨92 + n, R, add_steps hn (by decide), f, steps_seq trans start2 h⟩

theorem reaches3 {M W j q r s : Nat} (hW : 75 + j = W) (e1 : W = 50508 * q + s) (e2 : M - 4 = 31867 * q + r)
    (hs : 2 ^ s ≤ 3 ^ r) (hM : 100 ≤ M) (hMk : 200 * M ≤ 2 ^ 75)
    (h0 : ∃ R, Form3 M 75 R ∧ Reach 13 (front3 13 (us 6 (dt d13 blank))) 75 (front3 75 R)) :
    ∃ n R, 2 ^ W ≤ n ∧ Form3 M W R ∧ steps n (blankCfg .A) = some ⟨counter W 0, front3 W R, .A⟩ := by
  obtain ⟨R0, f0, r0⟩ := h0
  have hp := pow_cmp q r s hs
  rw [← e1, ← e2] at hp
  obtain ⟨R, f, r⟩ := climb3 hM hMk hp f0 j (Nat.le_of_eq hW)
  rw [hW] at r f
  obtain ⟨n, hn, h⟩ := r0.trans r
  exact ⟨31860224 + n, R, add_steps hn (by decide), f, steps_seq trans start13 h⟩

/-- No halt in the first `2^W` steps of the renamed machine. -/
theorem runs_rename {δ' : St → Bool → Option (Bool × Dir × St)} {g : St → St}
    (hδ : ∀ q b, δ' (g q) b = (trans q b).map (fun t => (t.1, t.2.1, g t.2.2))) {q : St} {W : Nat} {n : Nat} {d : Cfg St}
    (hn : 2 ^ W ≤ n) (h : steps n (blankCfg q) = some d) (t : Nat) (ht : t ≤ 2 ^ W) :
    TM.steps δ' t (blankCfg (g q)) ≠ none := by
  have h1 := steps_rename δ' g hδ t (blankCfg q)
  have e : renameCfg g (blankCfg q) = blankCfg (g q) := rfl
  rw [e] at h1
  rw [h1]
  intro h2
  exact no_halt_before h hn t ht (Option.map_eq_none_iff.mp h2)

/-- **`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` runs until its long block fills**: it reaches width 2,114,973,785,529,663 with
the tape still of the form `Form1` (states named as in the third machine). -/
theorem machine1_reaches : ∃ n R, 2 ^ 2114973785529663 ≤ n ∧ Form1 1334399889591203 R ∧
    steps n (blankCfg .D) = some ⟨counter 2114973785529663 0, app U R, .A⟩ :=
  reaches1 (j := 2114973785529546) (q := 41874035509) (r := 25927) (s := 41093) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) form1_start

/-- **`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` does not halt in its first `2 ^ 2114973785529663` steps.** -/
theorem machine1_runs (t : Nat) (ht : t ≤ 2 ^ 2114973785529663) : TM.steps trans1 t (blankCfg .A) ≠ none :=
  let ⟨_, _, hn, _, h⟩ := machine1_reaches
  runs_rename renames1 hn h t ht

/-- **`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` runs until its long block fills**, near width 2.3896…·10^74. -/
theorem machine2_reaches : ∃ n R, 2 ^ 238966301150025823411469092194495581319631871066503521492686872769418625567 ≤ n ∧
    Form2 150770949527755462791108053396729046683945292533386151093043727222282872687 R ∧
    steps n (blankCfg .E) =
      some ⟨counter 238966301150025823411469092194495581319631871066503521492686872769418625567 0, app U R, .A⟩ :=
  reaches2 (j := 238966301150025823411469092194495581319631871066503521492686872769418625241)
    (q := 4731256457393399529014593573186338427964517919270284340949688619019138) (r := 2186) (s := 3464)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) form2_start

/-- **`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` does not halt in its first `2 ^ (2.3896… · 10^74)` steps.** -/
theorem machine2_runs (t : Nat)
    (ht : t ≤ 2 ^ 238966301150025823411469092194495581319631871066503521492686872769418625567) :
    TM.steps trans2 t (blankCfg .A) ≠ none :=
  let ⟨_, _, hn, _, h⟩ := machine2_reaches
  runs_rename renames2 hn h t ht

/-- **`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` runs until its long block fills**: it reaches width 64,543,872,998. -/
theorem machine3_reaches : ∃ n R, 2 ^ 64543872998 ≤ n ∧ Form3 40722649898 64543872998 R ∧
    steps n (blankCfg .A) = some ⟨counter 64543872998 0, front3 64543872998 R, .A⟩ :=
  reaches3 (j := 64543872923) (q := 1277894) (r := 1796) (s := 2846) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) form3_start

/-- **`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` does not halt in its first `2 ^ 64543872998` steps.** -/
theorem machine3_runs (t : Nat) (ht : t ≤ 2 ^ 64543872998) : steps t (blankCfg .A) ≠ none :=
  let ⟨_, _, hn, _, h⟩ := machine3_reaches
  no_halt_before h hn t ht

end Trio
