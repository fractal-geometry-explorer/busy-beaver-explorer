import Lead

/-!
# From the blank tape to the closed list

`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`, joined together: 31,860,224 steps to width 13 (`Long4.lean`), widths 13 to 320 on numbers
(`Runs.lean` and `run320`), width 320 to 64,543,873,011 with any two-digit counter (`Pass.lean`), the twelve widths in which the counter
breaks, for all nine states at once (`words_data`), the five in which the new block forms (`NewBlock.lean`, `OpenRun.lean`), and from
there the forms of `Behind.lean`.

* `blank_reaches_list`: the run from the blank tape comes to a tape of `Form4`;
* `blank_runs`: it does not halt in its first `2 ^ 2 ^ 64543873018` steps.

Both have one hypothesis, `Counts`: 14 statements about how many looks clear a block of 4·10^10 digits, 13 of them only modulo 54. The
kernel cannot work them out (a number takes 8 GB); `tools/trio/wipes.py` does, with `pow3`. They are a hypothesis, not an axiom. How many
visits such a wipe sends on is not assumed: the leading digits decide it (`Lead.lean`).
-/

set_option exponentiation.threshold 5000
set_option maxRecDepth 20000

namespace Trio

open TM

/-! ## The twelve widths in which the counter breaks -/

/-- What is put in for one width: `2^k` modulo 2187, the looks of the wipe modulo 54, the visits it sends on, and the quotients of the block's visits by `3^M`
before and after it. -/
structure WD where
  ρ : Nat
  c : Nat
  e : Nat
  q0 : Nat
  q : Nat

def Cond (M k : Nat) (d : WD) : Prop := 2 ^ k % 2187 = d.ρ ∧ 8 ≤ d.ρ ∧ (wc M (shown M k)).1 % 54 = d.c ∧ (wc M (shown M k)).2 = d.e ∧
  Fr (3 ^ M) (2 ^ k) d.q0 ∧ Fr (3 ^ M) (2 ^ (k + 1)) d.q ∧ 2000 * M + 100000 ≤ 2 ^ k

def Good (M : Nat) : Nat → List WD → Prop
  | _, [] => True
  | k, d :: l => Cond M k d ∧ Good M (k + 1) l

/-- What the word becomes. -/
def words : List WD → List Bool → Option (List Bool)
  | [], w => some w
  | d :: l, w => match stepC w d.e ((8 * (ev d.ρ).2.1 + 476 - d.c) % 54) d.q with
    | none => none
    | some (w2, j) => if 12 ≤ j ∧ j ≤ 36 then words l w2 else none

theorem words_ok {M : Nat} (l : List WD) : ∀ {k : Nat} {w w' : List Bool} {R : Tape}, 7 ≤ k → Good M k l → words l w = some w' →
    Pre M k [w] R → ∃ R', Pre M (k + l.length) [w'] R' ∧ Reach (k + 1) (front3 (k + 1) R) (k + l.length + 1) (front3 (k + l.length + 1) R') := by
  induction l with
  | nil => intro k w w' R _ _ h hR; simp only [words, Option.some.injEq] at h; subst h; exact ⟨R, hR, .refl _ _⟩
  | cons d l ih =>
    intro k w w' R hk hg h hR
    obtain ⟨⟨g1, g2, g3, g3', g4, g5, g6⟩, hg'⟩ := hg
    have g7 := looks_le M (shown M k)
    unfold words at h
    split at h
    · cases h
    rename_i w2 j hs
    split at h
    · rename_i hj
      have g8 : d.ρ < 2187 := by rw [← g1]; exact Nat.mod_lt _ (by decide)
      generalize hev : ev d.ρ = t at hs
      obtain ⟨l1, b1, c1⟩ := t
      have g9 : (8 * (324 * (2 ^ k / 2187) + b1 - 8) - (wc M (shown M k)).1) % 54 = (8 * b1 + 476 - d.c) % 54 := by clear hev hs; omega
      have g10 : wc M (shown M k) = ((wc M (shown M k)).1, d.e) := Prod.ext_iff.mpr ⟨rfl, g3'⟩
      obtain ⟨R1, p1, z1⟩ := pass_step (u := 2 ^ k / 2187) hR (arith_div g1) ⟨g2, g8⟩ hev g10 g4 g5
        (by omega) g9 hs hj.1 hj.2
      obtain ⟨R2, p2, z2⟩ := ih (by omega) hg' h p1
      have e : k + 1 + l.length = k + (d :: l).length := by rw [List.length_cons]; omega
      rw [e] at p2 z2
      exact ⟨R2, p2, (reach3 (by omega) z1).trans z2⟩
    · cases h

def data : List WD := [⟨1475, 8, 5, 0, 0⟩, ⟨763, 18, 0, 0, 0⟩, ⟨1526, 17, 0, 0, 0⟩,
  ⟨865, 47, 0, 0, 0⟩, ⟨1730, 24, 1, 0, 0⟩, ⟨1273, 11, 1, 0, 0⟩, ⟨359, 22, 5, 0, 0⟩,
  ⟨718, 22, 0, 0, 0⟩, ⟨1436, 0, 1, 0, 1⟩, ⟨685, 16, 1, 1, 2⟩, ⟨1370, 24, 2, 2, 5⟩,
  ⟨553, 53, 0, 5, 10⟩]

/-- **The state of the counter does not matter**: all nine come to the same word. -/
theorem words_data : A5.all (fun w => words data w == some w23) = true := by decide +kernel

/-! ## The numbers -/

/-- What only a computation on all digits of the long block can tell, for 14 widths. An entry `(M, k, n, r)` says that the number of looks
that clear `shown M k` in a block of `M` digits is `r` modulo `n`. One entry is the whole number, for it is less than `10^11`. -/
def countData : List (Nat × Nat × Nat × Nat) := [
  (40722649898, 64543873011, 54, 8), (40722649898, 64543873012, 54, 18), (40722649898, 64543873013, 54, 17),
  (40722649898, 64543873014, 54, 47), (40722649898, 64543873015, 54, 24), (40722649898, 64543873016, 54, 11),
  (40722649898, 64543873017, 54, 22), (40722649898, 64543873018, 54, 22), (40722649898, 64543873019, 54, 0),
  (40722649898, 64543873020, 54, 16), (40722649898, 64543873021, 54, 24), (40722649898, 64543873022, 54, 53),
  (40722649898, 64543873023, 100000000000, 40722721870), (40722649897, 64543873024, 54, 33)]

def Counts : Prop := ∀ t ∈ countData, (wc t.1 (shown t.1 t.2.1)).1 % t.2.2.1 = t.2.2.2

/-- The same with `m = 40722649897` and `k = 64543873011` left open, so that nothing tries to compute the powers. -/
def Facts (m k : Nat) : Prop :=
  (wc (m + 1) (shown (m + 1) (k + 0))).1 % 54 = 8 ∧
  (wc (m + 1) (shown (m + 1) (k + 1))).1 % 54 = 18 ∧
  (wc (m + 1) (shown (m + 1) (k + 2))).1 % 54 = 17 ∧
  (wc (m + 1) (shown (m + 1) (k + 3))).1 % 54 = 47 ∧
  (wc (m + 1) (shown (m + 1) (k + 4))).1 % 54 = 24 ∧
  (wc (m + 1) (shown (m + 1) (k + 5))).1 % 54 = 11 ∧
  (wc (m + 1) (shown (m + 1) (k + 6))).1 % 54 = 22 ∧
  (wc (m + 1) (shown (m + 1) (k + 7))).1 % 54 = 22 ∧
  (wc (m + 1) (shown (m + 1) (k + 8))).1 % 54 = 0 ∧
  (wc (m + 1) (shown (m + 1) (k + 9))).1 % 54 = 16 ∧
  (wc (m + 1) (shown (m + 1) (k + 10))).1 % 54 = 24 ∧
  (wc (m + 1) (shown (m + 1) (k + 11))).1 % 54 = 53 ∧
  (wc (m + 1) (shown (m + 1) (k + 12))).1 % 100000000000 = 40722721870 ∧
  (wc m (shown m (k + 13))).1 % 54 = 33

/-- What is needed of the sizes and residues of the powers. -/
structure Nums (m k Z : Nat) : Prop where
  big : 10 ^ 30 ≤ Z
  size : 47 ≤ m ∧ m ≤ 49000000000
  pow : 2 ^ k = 2 ^ 94 * Z
  lo : 1059519655430480975061165334069 * Z ≤ 3 ^ m
  hi : 3 ^ m ≤ 1059519655430480975062226480533 * Z
  r1 : 2 ^ k % 2187 = 1475
  r2 : 2 ^ (k + 12) % 3 ^ 66 = 2928506532815204846497811788064

theorem Nums.fr {m k Z : Nat} (h : Nums m k Z) (i q : Nat)
    (h1 : 81 * q * 1059519655430480975062226480533 + 1 ≤ 32 * 2 ^ (94 + i))
    (h2 : 32 * 2 ^ (94 + i) + 1 ≤ 81 * (q + 1) * 1059519655430480975061165334069) : Fr (3 ^ m) (2 ^ (k + i)) q := by
  have e : 2 ^ (k + i) = 2 ^ (94 + i) * Z := by rw [Nat.pow_add, h.pow, Nat.pow_add 2 94]; ac_rfl
  have hz : 4000 ≤ Z := Nat.le_trans (by decide) h.big
  have a1 := Nat.mul_le_mul_left (81 * q) h.hi
  have a2 := Nat.mul_le_mul_left (81 * (q + 1)) h.lo
  have a3 := Nat.mul_le_mul_right Z h1
  have a4 := Nat.mul_le_mul_right Z h2
  rw [Nat.add_mul, Nat.one_mul] at a3 a4
  rw [← Nat.mul_assoc] at a1 a2
  unfold Fr
  rw [e, ← Nat.mul_assoc 32, ← Nat.mul_assoc 81, ← Nat.mul_assoc 81]
  exact ⟨by omega, by omega⟩

theorem Nums.fr3 {m k Z : Nat} (h : Nums m k Z) (i q : Nat)
    (h1 : 81 * q * 3 * 1059519655430480975062226480533 + 1 ≤ 32 * 2 ^ (94 + i))
    (h2 : 32 * 2 ^ (94 + i) + 1 ≤ 81 * (q + 1) * 3 * 1059519655430480975061165334069) : Fr (3 ^ (m + 1)) (2 ^ (k + i)) q := by
  have e : 2 ^ (k + i) = 2 ^ (94 + i) * Z := by rw [Nat.pow_add, h.pow, Nat.pow_add 2 94]; ac_rfl
  have hz : 4000 ≤ Z := Nat.le_trans (by decide) h.big
  have a1 := Nat.mul_le_mul_left (81 * q * 3) h.hi
  have a2 := Nat.mul_le_mul_left (81 * (q + 1) * 3) h.lo
  have a3 := Nat.mul_le_mul_right Z h1
  have a4 := Nat.mul_le_mul_right Z h2
  rw [Nat.add_mul, Nat.one_mul] at a3 a4
  rw [← Nat.mul_assoc] at a1 a2
  unfold Fr
  rw [e, pow3_succ, ← Nat.mul_assoc 32, ← Nat.mul_assoc 81, ← Nat.mul_assoc 81, ← Nat.mul_assoc (81 * q), ← Nat.mul_assoc (81 * (q + 1))]
  exact ⟨by omega, by omega⟩

/-- The leading digits of the number of a width, from the bounds on `3^m`: `tops` of the highest `b` of them decides what is sent on. -/
theorem Nums.lead {m k Z : Nat} (h : Nums m k Z) (g : Nat) (hg : g ≤ 47) (hm : g ≤ m) (i Q b e : Nat)
    (hc : (81 * Q * 1059519655430480975062226480533 + 1 ≤ 32 * 2 ^ (94 + i) * 3 ^ g ∧
      32 * 2 ^ (94 + i) * 3 ^ g + 1 ≤ 81 * (Q + 1) * 1059519655430480975061165334069) ∧ tops b (Q % 3 ^ b) e = true) :
    (wc (m - g + b) (shown (m - g + b) (k + i))).2 = e := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have e2 : 2 ^ (k + i) = 2 ^ (94 + i) * Z := by rw [Nat.pow_add, h.pow, Nat.pow_add 2 94]; ac_rfl
  have e3 : 3 ^ m = 3 ^ g * 3 ^ (m - g) := by rw [← Nat.pow_add]; congr 1; omega
  have F : Fr (3 ^ (m - g)) (2 ^ (k + i)) Q := by
    have lo := h.lo
    have hi := h.hi
    have hz : 4000 * 3 ^ g ≤ Z := Nat.le_trans (Nat.mul_le_mul_left 4000 (Nat.pow_le_pow_right (by decide) hg)) (Nat.le_trans (by decide) h.big)
    rw [e3] at lo hi
    unfold Fr
    rw [e2, ← Nat.mul_assoc 32]
    exact lead_arith h1 h2 lo hi hz
  have hk : 4 ≤ 2 ^ (k + i) := by
    rw [e2]
    have : 1 * Z ≤ 2 ^ (94 + i) * Z := Nat.mul_le_mul_right _ (Nat.pow_pos (by decide))
    have : 4 ≤ Z := Nat.le_trans (by decide) h.big
    omega
  obtain ⟨hl, _⟩ := looks_bounds (k + i)
  obtain ⟨f1, f2, f3, f4⟩ := fr_low hk F hl
  have hp := pow3_pos (m - g)
  have ed : (low (k + i) + 8 * (W3 (vst (2 ^ (k + i + 1)))).length) / 3 ^ (m - g) = Q := by
    rw [Nat.div_eq_iff hp]
    omega
  refine glider_of (t := Q % 3 ^ b) (Nat.mod_lt _ (pow3_pos _)) ?_ h3
  rw [shown, Nat.pow_add 3 (m - g) b, Nat.mod_mul_right_div_self, ed]

theorem res_next {k r : Nat} (h : 2 ^ k % 2187 = r) (i : Nat) {s : Nat} (hs : r * 2 ^ i % 2187 = s) : 2 ^ (k + i) % 2187 = s := by
  rw [Nat.pow_add, Nat.mul_mod, h, ← hs, Nat.mul_mod_mod]

/-- `lead` for blocks of `m + 1` digits. -/
theorem Nums.lead1 {m k Z : Nat} (h : Nums m k Z) (g : Nat) (hg : g ≤ 47) (i Q e : Nat)
    (hc : (81 * Q * 1059519655430480975062226480533 + 1 ≤ 32 * 2 ^ (94 + i) * 3 ^ g ∧
      32 * 2 ^ (94 + i) * 3 ^ g + 1 ≤ 81 * (Q + 1) * 1059519655430480975061165334069) ∧ tops (g + 1) (Q % 3 ^ (g + 1)) e = true) :
    (wc (m + 1) (shown (m + 1) (k + i))).2 = e := by
  have hm := h.size.1
  have := h.lead g hg (by omega) i Q (g + 1) e hc
  rwa [(by omega : m - g + (g + 1) = m + 1)] at this

theorem Nums.lead0 {m k Z : Nat} (h : Nums m k Z) (g : Nat) (hg : g ≤ 47) (i Q e : Nat)
    (hc : (81 * Q * 1059519655430480975062226480533 + 1 ≤ 32 * 2 ^ (94 + i) * 3 ^ g ∧
      32 * 2 ^ (94 + i) * 3 ^ g + 1 ≤ 81 * (Q + 1) * 1059519655430480975061165334069) ∧ tops g (Q % 3 ^ g) e = true) :
    (wc m (shown m (k + i))).2 = e := by
  have hm := h.size.1
  have := h.lead g hg (by omega) i Q g e hc
  rwa [(by omega : m - g + g = m)] at this

theorem Nums.room {m k Z : Nat} (h : Nums m k Z) (i : Nat) : 1000000000100000 ≤ 2 ^ (k + i) := by
  have h1 : 2 ^ k ≤ 2 ^ (k + i) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 1 * Z ≤ 2 ^ k := by rw [h.pow]; exact Nat.mul_le_mul_right _ (by decide)
  exact Nat.le_trans (Nat.le_trans (by decide) h.big) (Nat.le_trans (by omega) h1)

theorem Nums.digits {m k Z : Nat} (h : Nums m k Z) : m ≤ 49000000000 := h.size.2

theorem Nums.good {m k Z : Nat} (h : Nums m k Z) (f : Facts m k) : Good (m + 1) k data := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, -⟩ := f
  have hb : ∀ i, 2000 * (m + 1) + 100000 ≤ 2 ^ (k + i) := by
    intro i
    have h1 := h.room i
    have h2 := h.digits
    omega
  have hf : ∀ i q, 81 * q * 3 * 1059519655430480975062226480533 + 1 ≤ 32 * 2 ^ (94 + i) ∧
      32 * 2 ^ (94 + i) + 1 ≤ 81 * (q + 1) * 3 * 1059519655430480975061165334069 → Fr (3 ^ (m + 1)) (2 ^ (k + i)) q :=
    fun i q hh => h.fr3 i q hh.1 hh.2
  exact ⟨⟨res_next h.r1 0 (by decide), by decide, f1, h.lead1 35 (by decide) 0 369504259562898 _ (by decide +kernel),
      hf 0 _ (by decide), hf 1 _ (by decide), hb 0⟩,
    ⟨res_next h.r1 1 (by decide), by decide, f2, h.lead1 35 (by decide) 1 739008519125796 _ (by decide +kernel),
      hf 1 _ (by decide), hf 2 _ (by decide), hb 1⟩,
    ⟨res_next h.r1 2 (by decide), by decide, f3, h.lead1 35 (by decide) 2 1478017038251593 _ (by decide +kernel),
      hf 2 _ (by decide), hf 3 _ (by decide), hb 2⟩,
    ⟨res_next h.r1 3 (by decide), by decide, f4, h.lead1 35 (by decide) 3 2956034076503187 _ (by decide +kernel),
      hf 3 _ (by decide), hf 4 _ (by decide), hb 3⟩,
    ⟨res_next h.r1 4 (by decide), by decide, f5, h.lead1 35 (by decide) 4 5912068153006375 _ (by decide +kernel),
      hf 4 _ (by decide), hf 5 _ (by decide), hb 4⟩,
    ⟨res_next h.r1 5 (by decide), by decide, f6, h.lead1 45 (by decide) 5 698203424733746963903 _ (by decide +kernel),
      hf 5 _ (by decide), hf 6 _ (by decide), hb 5⟩,
    ⟨res_next h.r1 6 (by decide), by decide, f7, h.lead1 35 (by decide) 6 23648272612025503 _ (by decide +kernel),
      hf 6 _ (by decide), hf 7 _ (by decide), hb 6⟩,
    ⟨res_next h.r1 7 (by decide), by decide, f8, h.lead1 35 (by decide) 7 47296545224051006 _ (by decide +kernel),
      hf 7 _ (by decide), hf 8 _ (by decide), hb 7⟩,
    ⟨res_next h.r1 8 (by decide), by decide, f9, h.lead1 35 (by decide) 8 94593090448102012 _ (by decide +kernel),
      hf 8 _ (by decide), hf 9 _ (by decide), hb 8⟩,
    ⟨res_next h.r1 9 (by decide), by decide, f10, h.lead1 35 (by decide) 9 189186180896204024 _ (by decide +kernel),
      hf 9 _ (by decide), hf 10 _ (by decide), hb 9⟩,
    ⟨res_next h.r1 10 (by decide), by decide, f11, h.lead1 35 (by decide) 10 378372361792408048 _ (by decide +kernel),
      hf 10 _ (by decide), hf 11 _ (by decide), hb 10⟩,
    ⟨res_next h.r1 11 (by decide), by decide, f12, h.lead1 35 (by decide) 11 756744723584816096 _ (by decide +kernel),
      hf 11 _ (by decide), hf 12 _ (by decide), hb 11⟩, trivial⟩

/-! ## From width 13 to the filling, and through it -/

theorem run320 : runC sch3 245 75 [(6, 40722649898, .val 7462505059349562806824), (1, 3, .val 4), (1, 1105556305077763646593, .val 0)] =
    some [(6, 40722649898, .val 421923365120179769361979596280405355970904597008721534804353897841426118672719120992190041864008), (1, 2, .val 2), (1, 257842056462332081276765308838025495315552809283107604602660715347538183632775573564779370774608, .val 0)] := by
  decide +kernel

theorem low319 : low 319 = 421923365120179769361979596280405355970904597008721534804353897841426118672719120992190041864008 := by decide +kernel

theorem pre_start {M : Nat} (hM : M = 40722649898) (h : low 319 < 3 ^ M) :
    ∃ R, Pre M 319 A5 R ∧ Reach 13 (front3 13 (us 6 (dt d13 blank))) 320 (front3 320 R) := by
  subst hM
  refine ⟨_, ⟨U ++ (zw 2 2 ++ U), 257842056462332081276765308838025495315552809283107604602660715347538183632775573564779370774608,
    List.mem_map.mpr ⟨2, by decide, rfl⟩, by decide +kernel, by decide +kernel, rfl⟩, ?_⟩
  have h1 := runC3 245 (by decide) run320
  have h0 := runC3 62 (by decide) run3
  rw [d13_eq, ← ltc0, Nat.mod_eq_of_lt h, low319, ← app_app, ← app_app, zw_app]
  exact h0.trans h1

theorem mem_split {M k : Nat} {S : List (List Bool)} {R : Tape} (h : Pre M k S R) : ∃ w, w ∈ S ∧ Pre M k [w] R := by
  obtain ⟨w, m, hw, h1, h2, h3⟩ := h
  exact ⟨w, hw, w, m, List.mem_singleton.mpr rfl, h1, h2, h3⟩

/-- From the second-last width in which the counter stands to the closed list, with the powers left open. -/
theorem through {m k Z : Nat} (h : Nums m k Z) (f : Facts m k) (hk : 100 * m + 100 * (k + 12) + 10000 ≤ 2 ^ (k + 12)) (hm : 10 ≤ m)
    (hk2 : k + 12 + 200 ≤ 2 ^ (k + 12) / 32) (h7 : 7 ≤ k) {R : Tape} (hR : Pre (m + 1) k A5 R) :
    ∃ a D R', k + 16 ≤ a ∧ a ≤ k + 18 ∧ 2 ^ (k + 12) ≤ 16 * D ∧ D ≤ 2 * 2 ^ a ∧ Form4 m D (2 ^ (k + 11)) a R' ∧
      Reach (k + 1) (front3 (k + 1) R) a (front3 a R') := by
  obtain ⟨w, hw, hR⟩ := mem_split hR
  have hw' := List.all_eq_true.mp words_data w hw
  rw [beq_iff_eq] at hw'
  obtain ⟨R1, p1, r1⟩ := words_ok data h7 (h.good f) hw' hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, f1, f2⟩ := f
  have hbig : 10 ^ 40 ≤ 2 ^ (k + 12) := by
    rw [Nat.pow_add, h.pow]
    exact Nat.le_trans (by decide) (Nat.mul_le_mul_right (2 ^ 12) (Nat.mul_le_mul_left (2 ^ 94) h.big))
  have hdiv := Nat.div_add_mod (2 ^ (k + 12)) (3 ^ 66)
  rw [h.r2, (by decide : 3 ^ 66 = 30903154382632612361920641803529)] at hdiv
  have hs := h.digits
  have hc : (wc (m + 1) (shown (m + 1) (k + 12))).1 = 40722721870 := by
    have := looks_le (m + 1) (shown (m + 1) (k + 12))
    omega
  have e13 : wc m (shown m (k + 13)) = ((wc m (shown m (k + 13))).1, 1) :=
    Prod.ext_iff.mpr ⟨rfl, h.lead0 35 (by decide) 13 3026978894339264386 1 (by decide +kernel)⟩
  have e16 : wc m (shown m (k + 16)) = ((wc m (shown m (k + 16))).1, 0) :=
    Prod.ext_iff.mpr ⟨rfl, h.lead0 35 (by decide) 16 24215831154714115092 0 (by decide +kernel)⟩
  have s16 : 1000 * (wc m (shown m (k + 16))).1 + 100000 ≤ 2 ^ (k + 16) := by
    have := looks_le m (shown m (k + 16)); have := h.room 16; omega
  obtain ⟨R2, p2, r2⟩ := pass24 (k := k + 12) p1 hdiv.symm
    (Prod.ext_iff.mpr ⟨hc, h.lead1 35 (by decide) 12 1513489447169632193 _ (by decide +kernel)⟩)
    e13 f2
    (Nat.le_trans (looks_le _ _) (Nat.le_trans (by omega : _ ≤ 200000000000) (by decide)))
    (h.fr3 12 10 (by decide) (by decide)) (h.fr3 13 20 (by decide) (by decide))
    (h.fr 13 60 (by decide) (by decide)) (h.fr 14 121 (by decide) (by decide)) hbig hk2
  obtain ⟨a, D, R3, a1, a2, a3, a4, p3, r3⟩ := pass26 (k := k + 12) (by omega) hk (Nat.le_trans (by decide) hbig) p2
    (res_next h.r1 16 (by decide)) e16
    s16
    (h.fr 16 484 (by decide) (by decide)) (h.fr 17 968 (by decide) (by decide))
  exact ⟨a, D, R3, a1, a2, a3, a4, p3, (r1.trans r2).trans r3⟩

theorem nums_ok {m k s : Nat} (hm : m = 40722649897) (hk : k = 64543873011) (hs : s = 64543872917) : Nums m k (2 ^ s) := by
  have e : enc 36 m = (1059519655430480975061165334069, 1059519655430480975062226480533, s) := by
    subst hm; subst hs; decide +kernel
  have h := enc_ok 36 (n := m) (by subst hm; decide)
  rw [e] at h
  refine ⟨?_, by subst hm; decide, by rw [← Nat.pow_add]; congr 1; omega, h.1, h.2, ?_, ?_⟩
  · exact Nat.le_trans (by decide : 10 ^ 30 ≤ 2 ^ 100) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [← pm_ok 36 (by subst hk; decide)]; subst hk; decide +kernel
  · rw [← pm_ok 36 (by subst hk; decide)]; subst hk; decide +kernel

theorem Counts.pick (h : Counts) {M k n r m' k' : Nat} (ht : (M, k, n, r) ∈ countData) (hm : m' = M) (hk : k' = k) :
    (wc m' (shown m' k')).1 % n = r := by
  subst hm; subst hk; exact h _ ht

theorem facts_of (h : Counts) {m k : Nat} (hm : m = 40722649897) (hk : k = 64543873011) : Facts m k :=
  ⟨h.pick (M := 40722649898) (k := 64543873011) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873012) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873013) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873014) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873015) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873016) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873017) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873018) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873019) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873020) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873021) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873022) (by decide) (by omega) (by omega),
    h.pick (M := 40722649898) (k := 64543873023) (by decide) (by omega) (by omega),
    h.pick (M := 40722649897) (k := 64543873024) (by decide) (by omega) (by omega)⟩

/-- With `m = 40722649897` and `k = 64543873011`: from the blank tape to the closed list, and on to width `2^(k+7)`. -/
theorem passage {m k s : Nat} (hm : m = 40722649897) (hk : k = 64543873011) (hs : s = 64543872917) (f : Facts m k) :
    ∃ a D R n R' n', k + 16 ≤ a ∧ a ≤ k + 18 ∧ 2 ^ (k + 12) ≤ 16 * D ∧ D ≤ 2 * 2 ^ a ∧ Form4 m D (2 ^ (k + 11)) a R ∧
      steps n (blankCfg .A) = some ⟨counter a 0, front3 a R, .A⟩ ∧
      Form4 m D (2 ^ (k + 11)) (2 ^ (k + 7)) R' ∧ 2 ^ 2 ^ (k + 7) ≤ n' ∧
      steps n' (blankCfg .A) = some ⟨counter (2 ^ (k + 7)) 0, front3 (2 ^ (k + 7)) R', .A⟩ := by
  have hN := nums_ok hm hk hs
  have hZ := hN.big
  have hlo := hN.lo
  have hpow := hN.pow
  have p3 : 3 ^ m = 27 * 3 ^ (m + 1 - 4) := by
    have : 3 ^ m = 3 ^ (3 + (m + 1 - 4)) := by congr 1; omega
    rw [this, Nat.pow_add]
  have pk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : 2 ^ k = 2 ^ (1 + (k - 1)) := by congr 1; omega
    rw [this, Nat.pow_add]
  generalize 2 ^ s = Z at *
  rw [show (10 : Nat) ^ 30 = 1000000000000000000000000000000 by decide] at hZ
  rw [show (2 : Nat) ^ 94 = 19807040628566084398385987584 by decide] at hpow
  have hfit : 32 * 2 ^ (k - 1) + 4000 ≤ 81 * 3 ^ (m + 1 - 4) := by omega
  have h20 : 2 ^ 50 ≤ 2 ^ (k + 12) / 32 := by
    have : 2 ^ (k + 12) = 32 * 2 ^ (k + 7) := by rw [(by omega : k + 12 = 5 + (k + 7)), Nat.pow_add]
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show (2 : Nat) ^ 50 = 1125899906842624 by decide] at h20
  have hl : low 319 < 3 ^ (m + 1) := by
    refine Nat.lt_of_lt_of_le (?_ : low 319 < 3 ^ 1000) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [low319]; decide +kernel
  obtain ⟨R0, h0, r0⟩ := pre_start (M := m + 1) (by omega) hl
  have hk0 : 1000 * (m + 1) + 100000 ≤ 2 ^ 319 := by subst hm; decide
  obtain ⟨R1, h1, r1⟩ := pre_climb (K := k - 1) (by omega) hk0 hfit (by decide) h0 (k - 319) (by omega)
  rw [(by omega : 319 + (k - 319) = k)] at h1 r1
  have hk1 : 100 * m + 100 * (k + 12) + 10000 ≤ 2 ^ (k + 12) := by omega
  obtain ⟨a, D, R, a1, a2, a3, a4, h2, r2⟩ := through hN f hk1 (by omega) (by omega) (by omega) h1
  obtain ⟨R', h3, r3⟩ := passB (k := k + 12) (by omega) hk1 a1 a2 a3 a4 h2
  have r := (r0.trans r1).trans r2
  obtain ⟨n, _, e1⟩ := r
  obtain ⟨n', b1, e2⟩ := ((r0.trans r1).trans r2).trans r3
  exact ⟨a, D, R, 31860224 + n, R', 31860224 + n', a1, a2, a3, a4, h2, steps_seq trans start13 e1, h3,
    add_steps b1 (by decide), steps_seq trans start13 e2⟩

theorem reaches_list (h : Counts) {m A B C : Nat} (hm : m = 40722649897) (hA : A = 64543873023) (hB : B = 64543873022)
    (hC : C = 64543873018) :
    (∃ a D R n, 64543873027 ≤ a ∧ a ≤ 64543873029 ∧ 2 ^ A ≤ 16 * D ∧ Form4 m D (2 ^ B) a R ∧
      steps n (blankCfg .A) = some ⟨counter a 0, front3 a R, .A⟩) ∧
    ∃ n d, 2 ^ 2 ^ C ≤ n ∧ steps n (blankCfg .A) = some d := by
  obtain ⟨k, hk⟩ : ∃ k, k = 64543873011 := ⟨_, rfl⟩
  have f := facts_of h hm hk
  obtain rfl : A = k + 12 := by omega
  obtain rfl : B = k + 11 := by omega
  obtain rfl : C = k + 7 := by omega
  obtain ⟨a, D, R, n, R', n', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := passage hm hk rfl f
  exact ⟨⟨a, D, R, n, by rw [hk] at h1; exact h1, by rw [hk] at h2; exact h2, h3, h5, h6⟩, n', _, h8, h9⟩

/-- **The run of `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` from the blank tape comes to the closed list**, at one of the widths
64,543,873,027 to 029, if the 14 counts of `countData` are as stated: `(011)^6`, 40,722,649,897 digits, `(011)^6`, a second long block of
`D ≥ 2^64543873019` digits, and behind it one of the forms of `Behind`. -/
theorem blank_reaches_list (h : Counts) : ∃ a D R n, 64543873027 ≤ a ∧ a ≤ 64543873029 ∧ 2 ^ 64543873023 ≤ 16 * D ∧
    Form4 40722649897 D (2 ^ 64543873022) a R ∧ steps n (blankCfg .A) = some ⟨counter a 0, front3 a R, .A⟩ :=
  (reaches_list h rfl rfl rfl rfl).1

/-- **Then it does not halt in its first `2 ^ 2 ^ 64543873018` steps.** -/
theorem blank_runs (h : Counts) (t : Nat) (ht : t ≤ 2 ^ 2 ^ 64543873018) : steps t (blankCfg .A) ≠ none :=
  let ⟨_, _, _, hn, e⟩ := reaches_list h rfl rfl rfl rfl
  no_halt_before e hn t ht

/-! ## The 14 wipes in plain numbers

`shown M k` is `(32 · 2^k + B) / 81`, an exact quotient, cut to its lowest `M` digits, where `B` depends only on `2^k` modulo 2187.
`tools/trio/wipes.py` puts these numbers to `pow3`. -/

/-- `B` as a sum and what is taken off it. -/
def plus (ρ : Nat) : Nat := 648 * (W3 ((4 * ρ - 2 * f (2 * ρ % 27)) % 81)).length
def minus (ρ : Nat) : Nat := 16 * f (2 * ρ % 27) + 8 * ((4 * ρ - 2 * f (2 * ρ % 27)) % 81)

theorem shown_eq {M k ρ : Nat} (h : 2 ^ k % 2187 = ρ) (hρ : 8 ≤ ρ) :
    81 ∣ 32 * 2 ^ k + plus ρ - minus ρ ∧ shown M k = (32 * 2 ^ k + plus ρ - minus ρ) / 81 % 3 ^ M := by
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ k = 2187 * u + ρ := ⟨2 ^ k / 2187, by omega⟩
  have e1 : 2 * 2 ^ k % 27 = 2 * ρ % 27 := by omega
  have e2 : vst (2 ^ (k + 1)) = (4 * ρ - 2 * f (2 * ρ % 27)) % 81 := by
    have := f_small (2 * ρ % 27) (Nat.mod_lt _ (by decide))
    rw [vst, Nat.pow_succ, Nat.mul_div_cancel _ (by decide), bE, e1]
    omega
  have e3 : low k * 81 + minus ρ = 32 * 2 ^ k := by
    have := f_small (2 * ρ % 27) (Nat.mod_lt _ (by decide))
    unfold low bE minus
    rw [e1]
    omega
  have e4 : 32 * 2 ^ k + plus ρ - minus ρ = 81 * (low k + 8 * (W3 (vst (2 ^ (k + 1)))).length) := by
    rw [e2]; unfold plus; omega
  rw [e4]
  exact ⟨Nat.dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left _ (by decide)]; rfl⟩

/-- `B` for the 14 entries of `countData`, in their order. -/
theorem wipe_offsets : ([1475, 763, 1526, 865, 1730, 1273, 359, 718, 1436, 685, 1370, 553, 1106, 25].map fun ρ => (plus ρ : Int) - minus ρ) =
    [2048, 208, 2360, 2776, -280, 2032, 176, -296, 2000, 112, 224, 448, 2192, 496] := by decide +kernel

end Trio
