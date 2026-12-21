import CollatzLHard.Prop1
import CollatzLHard.Section6

/-!
# Theorem 1: composing controlled swaps, the packed seed and the readout

* `Scales`: the explicit scale conditions of Proposition 1, bundled.
* `compose`: any word of conditional adjacent swaps is realized by one family of programs with common chunk
  lengths and centering parameters, one switched residue per instruction, sending the start list to `Y ∘ σ`.
* `pack_select`: the packed seed is a fixed constant plus a sum of constants selected by the control bits.
* `readout_Z2`: the two-label readout for 2-adic records.
* `theorem1_core`: the seed's parity after `K` steps tells which of two labels the start label reaches.
-/

namespace Collatz.Adic

open Finset

/-- The explicit scale conditions of Proposition 1 for lists of `m` records. -/
structure Scales (L : ℕ) (ρ : ℝ) (w C : ℕ) (CU : ℝ) (m : ℕ) where
  D : ℝ
  R : ℕ
  E : ℝ
  δ : ℝ
  K : ℝ
  Vm : ℝ
  N1 : ℕ
  dmax : ℕ
  Bc : ℕ
  Λ2 : ℕ
  Emax : ℕ
  N3 : ℕ
  n1 : ℕ
  n2 : ℕ
  T1 : ℝ
  T2 : ℝ
  Gap0 : ℕ
  Pmax : ℕ
  N5 : ℕ
  Nh : ℕ
  hm2 : 2 * m ≤ w
  hρ : 0 < ρ
  hL : Even L
  hL25 : 25 ≤ L
  hCU : 0 ≤ CU
  hδ : m * L / 10 + ρ / 4 ≤ δ
  hE : E = δ ^ 2 / ρ + δ
  hK : 2 * (L / 10 + ρ / 8) ^ 2 + m * L ^ 2 ≤ K
  hVm : Vm = (K / ρ) ^ 2 + K
  hRD : (R : ℝ) ≤ D
  hRL : (L : ℝ) + 2 * E < R
  hDL : (L : ℝ) + 2 * E < D / 2 - R / 2
  hwin : (m + 1) * D + E + R ≤ (w ^ C : ℕ)
  hN1 : 0 < N1
  hspeed : 4 * (m * D) ≤ ρ * N1
  hdmax : (R : ℝ) + 2 * E ≤ dmax
  hBc : (3 * (3 / 2 : ℝ) ^ L + 2 * (3 / 2) ^ L) * (1 + 3 ^ dmax) ≤ Bc
  hΛ2 : 200 * (1 + dmax + Nat.log 2 (2 + Bc)) ^ 2 ≤ Λ2
  hEmax : m * D + 2 * (E + Λ2) ≤ Emax
  hRV : (L : ℝ) + 2 * Real.sqrt Vm < R
  hR7 : 7 + 2 * (R : ℝ) ≤ 4 * R
  hsep : 2 * (7 + 2 * R + N3 * L / 2) + L + 2 * (E + Λ2 + 4 + 2 * R) < D / 2 - R / 2
  hw2 : m * D + D / 2 + (E + Λ2 + 4 + 2 * R) + (7 + 2 * R + N3 * L / 2) ≤ (w ^ C : ℕ)
  hn1 : 0 < n1
  hn2 : 0 < n2
  hev : 2 ∣ n1 + n2
  hT1 : 0 ≤ T1
  hT2 : 0 ≤ T2
  hlow : (Emax : ℝ) + T1 ≤ n1 / 2
  hG0 : 4 * (R : ℝ) + Real.sqrt Vm ≤ Gap0
  hP : (Gap0 : ℝ) + 2 * T1 ≤ Pmax
  hnum : (m * 2 : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) * 2 ^ n2 +
      2 ^ n1 * ((m * 2 : ℝ) * (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) +
      2 ^ n1 * (m * (CU * (1 + Pmax + Real.sqrt (2 * ((7 + 2 * R + N3 * L : ℕ) + n1 +
        ((7 + 2 * R + N3 * L : ℕ) + n1 + Emax) + Pmax + 2))) / Real.sqrt n2 * 2 ^ n2)) < 2 ^ n1 * 2 ^ n2
  hN5 : 0 < N5
  hspeed5 : 4 * (m * D) ≤ ρ * N5
  h5a : (L : ℝ) + 2 * E + 2 * ((E + Λ2 + 4 + 2 * R) + 7 + 2 * R + N3 * L / 2 + T1 + T2) < D / 2 - R / 2
  h5b : (L : ℝ) + 2 * E + 2 * Real.sqrt Vm + 2 * (T1 + T2) < R + ρ * N3 / 8
  h5d : m * D + D / 2 + ((E + Λ2 + 4 + 2 * R) + 7 + 2 * R + N3 * L / 2 + T1 + T2) + E ≤ (w ^ C : ℕ)
  hER : E ≤ R / 10
  hNh : (3 / 2 : ℝ) ^ (N3 * L + (n1 + n2)) *
      ((3 / 2) ^ (7 + 2 * R) * ((3 / 2) ^ Λ2 * (3 * (3 / 2) ^ L + 2 * (3 / 2) ^ L + 1) + 1) + 1) ≤
        2 ^ (N5 + Nh) * (3 / 2) ^ L

/-- The instruction length bound. -/
def Scales.cost {L : ℕ} {ρ : ℝ} {w C : ℕ} {CU : ℝ} {m : ℕ} (sc : Scales L ρ w C CU m) : ℕ :=
  sc.N1 * L + sc.Λ2 + 7 + 2 * sc.R + sc.N3 * L + (sc.n1 + sc.n2) + (sc.N5 + sc.Nh) * L

/-- **Proposition 1** from bundled scales. -/
theorem prop1_sc {L : ℕ} {ρ : ℝ} {w C : ℕ} {CU : ℝ} {m : ℕ} (sc : Scales L ρ w C CU m)
    (hS : Steering L ρ w C) (hU : CoalescenceU CU) (lo hi : Fin m) (hhi : (hi : ℕ) = lo + 1)
    (x : Fin m → Rec) (hx : Bdry sc.D sc.R x) (hβ : HistB x (3 * (3 / 2) ^ L)) :
    ∃ (Pre Post : List Chunk) (r0 r1 : Z2) (Y : Fin m → Rec),
      runList (Pre ++ (7, 3, r0) :: Post) x = Y ∧
      runList (Pre ++ (7, 3, r1) :: Post) x = Y ∘ Equiv.swap lo hi ∧
      Bdry sc.D sc.R Y ∧ HistB Y (3 * (3 / 2) ^ L) ∧ len (Pre ++ (7, 3, r0) :: Post) ≤ sc.cost :=
  prop1_explicit hS sc.hρ sc.hL sc.hL25 sc.hCU hU sc.hm2 lo hi hhi sc.D sc.R sc.E sc.δ sc.hδ sc.hE sc.K sc.Vm sc.hK
    sc.hVm sc.hRD sc.hRL sc.hDL sc.hwin sc.N1 sc.hN1 sc.hspeed sc.dmax sc.Bc sc.Λ2 sc.hdmax sc.hBc sc.hΛ2 sc.Emax
    sc.hEmax sc.hRV sc.hR7 sc.N3 sc.hsep sc.hw2 sc.n1 sc.n2 sc.hn1 sc.hn2 sc.hev sc.T1 sc.T2 sc.hT1 sc.hT2 sc.hlow
    sc.Gap0 sc.hG0 sc.Pmax sc.hP sc.hnum sc.N5 sc.Nh sc.hN5 sc.hspeed5 sc.h5a sc.h5b sc.h5d sc.hER sc.hNh x hx hβ

/-! ## Composing instructions -/

/-- One instruction: prefix, suffix, and the two residues of the switch chunk. -/
abbrev Ins := List Chunk × List Chunk × Z2 × Z2

/-- The program of one instruction for one value of its control bit. -/
noncomputable def insProg (d : Ins) (b : Bool) : List Chunk :=
  d.1 ++ (7, 3, if b then d.2.2.2 else d.2.2.1) :: d.2.1

/-- The program of a word of instructions for given control bits. -/
noncomputable def prog : List Ins → List Bool → List Chunk
  | d :: ds, b :: bs => insProg d b ++ prog ds bs
  | _, _ => []

theorem len_insProg (d : Ins) (b : Bool) : len (insProg d b) = len d.1 + 7 + len d.2.1 := by
  simp only [insProg, len_append, len_cons]; ring

theorem ssum_insProg (d : Ins) (b : Bool) : ssum (insProg d b) = ssum d.1 + 3 + ssum d.2.1 := by
  simp only [insProg, ssum_append, ssum_cons]; ring

/-- The adjacent transposition of positions `p, p+1`. -/
def adjSwap (m p : ℕ) : Equiv.Perm (Fin m) :=
  if h : p + 1 < m then Equiv.swap ⟨p, by omega⟩ ⟨p + 1, h⟩ else 1

/-- The label map of a word of conditional adjacent swaps, applied in order. -/
def perm (m : ℕ) : List ℕ → List Bool → Fin m → Fin m
  | p :: ps, b :: bs => perm m ps bs ∘ (if b then (adjSwap m p : Fin m → Fin m) else id)
  | _, _ => id

/-- **Composition**: a word of conditional adjacent swaps, realized by one family of programs. -/
theorem compose {L : ℕ} {ρ : ℝ} {w C : ℕ} {CU : ℝ} {m : ℕ} (sc : Scales L ρ w C CU m)
    (hS : Steering L ρ w C) (hU : CoalescenceU CU) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p + 1 < m) → ∀ (x : Fin m → Rec), Bdry sc.D sc.R x →
      HistB x (3 * (3 / 2) ^ L) →
      ∃ ds : List Ins, ds.length = ps.length ∧ (∀ d ∈ ds, ∀ b, len (insProg d b) ≤ sc.cost) ∧
        ∃ Y : Fin m → Rec, Bdry sc.D sc.R Y ∧ HistB Y (3 * (3 / 2) ^ L) ∧
          ∀ bs : List Bool, bs.length = ps.length → runList (prog ds bs) x = Y ∘ perm m ps bs := by
  intro ps
  induction ps with
  | nil =>
    intro _ x hx hβ
    refine ⟨[], rfl, by simp, x, hx, hβ, fun bs hbs => ?_⟩
    have : bs = [] := List.length_eq_zero_iff.mp hbs
    subst this; rfl
  | cons p ps ih =>
    intro hps x hx hβ
    have hp : p + 1 < m := hps p (by simp)
    obtain ⟨Pre, Post, r0, r1, Y1, h0, h1, hY1, hβ1, hlen⟩ :=
      prop1_sc sc hS hU ⟨p, by omega⟩ ⟨p + 1, hp⟩ rfl x hx hβ
    obtain ⟨ds, hdl, hdc, Y, hY, hβY, hrun⟩ := ih (fun q hq => hps q (by simp [hq])) Y1 hY1 hβ1
    refine ⟨(Pre, Post, r0, r1) :: ds, by simp [hdl], ?_, Y, hY, hβY, fun bs hbs => ?_⟩
    · intro d hd b
      rcases List.mem_cons.mp hd with rfl | hd
      · rw [len_insProg]
        have := hlen; rw [len_append, len_cons] at this; simp only at this ⊢; omega
      · exact hdc d hd b
    · obtain ⟨b, bs, rfl⟩ : ∃ b bs', bs = b :: bs' := by
        cases bs with
        | nil => simp at hbs
        | cons b bs' => exact ⟨b, bs', rfl⟩
      simp only [List.length_cons, add_left_inj] at hbs
      simp only [prog, perm]
      rw [runList_append]
      cases b
      · simp only [insProg, Bool.false_eq_true, ite_false]
        rw [h0, hrun bs hbs]; rfl
      · simp only [insProg, ite_true]
        rw [h1, runList_comp, hrun bs hbs]
        funext i; simp [adjSwap, hp]

/-! ## The packed seed -/

/-- The multiplier of a program in the packing identity. -/
noncomputable def gain (P : List Chunk) : Z2 := 2 ^ len P * p3 (-ssum P)

theorem pack_affine : ∀ (P : List Chunk) (H : Z2), pack P H = pack P 0 + gain P * H := by
  intro P
  induction P with
  | nil => intro H; simp [pack, gain, len, ssum, p3]
  | cons ch P ih =>
    intro H
    simp only [pack, gain, len_cons, ssum_cons]
    rw [ih H]
    rw [pow_add, neg_add, p3_add]
    simp only [gain]; ring

theorem pack_append : ∀ (P Q : List Chunk) (H : Z2), pack (P ++ Q) H = pack P (pack Q H) := by
  intro P
  induction P with
  | nil => intro Q H; rfl
  | cons ch P ih => intro Q H; simp only [List.cons_append, pack, ih]

/-- Sum of the constants selected by the bits. -/
noncomputable def selSum : List Z2 → List Bool → Z2
  | δ :: δs, b :: bs => (if b then δ else 0) + selSum δs bs
  | _, _ => 0

/-- **The packed seed selects constants**: for every word of instructions there are constants `c₀, δ_t` with
`pack (prog ds bs) H = c₀ + Σ_t [b_t] δ_t` for all bit vectors. -/
theorem pack_select : ∀ (ds : List Ins) (H : Z2), ∃ (c0 : Z2) (δs : List Z2), δs.length = ds.length ∧
    ∀ bs : List Bool, bs.length = ds.length → pack (prog ds bs) H = c0 + selSum δs bs := by
  intro ds
  induction ds with
  | nil =>
    intro H; refine ⟨H, [], rfl, fun bs hbs => ?_⟩
    have : bs = [] := List.length_eq_zero_iff.mp hbs
    subst this; simp [prog, pack, selSum]
  | cons d ds ih =>
    intro H
    obtain ⟨c0, δs, hl, hsel⟩ := ih H
    set G : Z2 := gain (insProg d false)
    have hG : ∀ b, gain (insProg d b) = G := by
      intro b; simp only [G, gain, len_insProg, ssum_insProg]
    have hA : ∀ b, pack (insProg d b) 0 = pack (insProg d false) 0 +
        (if b then gain d.1 * (d.2.2.2 - d.2.2.1) else 0) := by
      intro b
      cases b
      · simp
      · simp only [insProg, pack_append, ite_true, Bool.false_eq_true, ite_false]
        rw [pack_affine d.1 (pack _ 0), pack_affine d.1 (pack ((7, 3, d.2.2.1) :: d.2.1) 0)]
        simp only [pack]; ring
    refine ⟨pack (insProg d false) 0 + G * c0, gain d.1 * (d.2.2.2 - d.2.2.1) :: δs.map (G * ·),
      by simp [hl], fun bs hbs => ?_⟩
    obtain ⟨b, bs, rfl⟩ : ∃ b bs', bs = b :: bs' := by
      cases bs with
      | nil => simp at hbs
      | cons b bs' => exact ⟨b, bs', rfl⟩
    simp only [List.length_cons, add_left_inj] at hbs
    have hmap : ∀ (δs : List Z2) (bs : List Bool), selSum (δs.map (G * ·)) bs = G * selSum δs bs := by
      intro δs; induction δs with
      | nil => intro bs; simp [selSum]
      | cons δ δs ihd =>
        intro bs; cases bs with
        | nil => simp [selSum]
        | cons b bs => simp only [List.map_cons, selSum, ihd]; split_ifs <;> ring
    simp only [prog, pack_append]
    rw [pack_affine (insProg d b), hA b, hG b, hsel bs (by omega), selSum, hmap]
    ring

/-! ## The readout -/

theorem par_Tn_rep (j N : ℕ) (hN : j + 1 ≤ N) (y : Z2) (n : ℤ) (hy : (2 : Z2) ^ N ∣ y - n) (H : Z2) :
    par (Tn j (y + 2 ^ (j + 1) * H)) = Collatz.par (Collatz.Tn j n) := by
  obtain ⟨q, hq⟩ := hy
  have e : y + 2 ^ (j + 1) * H = (n : Z2) + 2 ^ (j + 1) * (2 ^ (N - (j + 1)) * q + H) := by
    have : (2 : Z2) ^ N = 2 ^ (j + 1) * 2 ^ (N - (j + 1)) := by rw [← pow_add]; congr 1; omega
    rw [show y = n + 2 ^ N * q by rw [← hq]; ring, this]; ring
  rw [e, par_Tn_mod, (Tn_cast j n).1, par_cast]

/-- **The two-label readout** for 2-adic records `b + 3^a H`, `c + 3^d H` with `a ≠ d`. -/
theorem readout_Z2 (b c : Z2) (a d : ℕ) (had : a ≠ d) :
    ∃ j, j ≤ 2 + Nat.log 2 (((a : ℤ) - d).natAbs) ∧ ∀ β : ℕ, β ≤ 1 → ∃ h : ℤ, ∀ H : Z2,
      par (Tn j (b + 3 ^ a * ((h : Z2) + 2 ^ (j + 1) * H))) = β ∧
      par (Tn j (c + 3 ^ d * ((h : Z2) + 2 ^ (j + 1) * H))) = 1 - β := by
  set N := 3 + Nat.log 2 (((a : ℤ) - d).natAbs)
  obtain ⟨b', hb'⟩ := exists_int_rep N b
  obtain ⟨c', hc'⟩ := exists_int_rep N c
  obtain ⟨j, hj, hread⟩ := Collatz.readout (b' : ℤ) (c' : ℤ) a d had
  refine ⟨j, hj, fun β hβ => ?_⟩
  obtain ⟨h, hh⟩ := hread β hβ
  refine ⟨h, fun H => ?_⟩
  have hN : j + 1 ≤ N := by omega
  have e1 : b + 3 ^ a * ((h : Z2) + 2 ^ (j + 1) * H) = (b + 3 ^ a * h) + 2 ^ (j + 1) * (3 ^ a * H) := by ring
  have e2 : c + 3 ^ d * ((h : Z2) + 2 ^ (j + 1) * H) = (c + 3 ^ d * h) + 2 ^ (j + 1) * (3 ^ d * H) := by ring
  have d1 : (2 : Z2) ^ N ∣ (b + 3 ^ a * h) - (((b' : ℤ) + 3 ^ a * (h + 2 ^ (j + 1) * 0) : ℤ) : Z2) := by
    have : (b + 3 ^ a * h) - (((b' : ℤ) + 3 ^ a * (h + 2 ^ (j + 1) * 0) : ℤ) : Z2) = b - (b' : Z2) := by
      push_cast; ring
    rw [this]; exact hb'
  have d2 : (2 : Z2) ^ N ∣ (c + 3 ^ d * h) - (((c' : ℤ) + 3 ^ d * (h + 2 ^ (j + 1) * 0) : ℤ) : Z2) := by
    have : (c + 3 ^ d * h) - (((c' : ℤ) + 3 ^ d * (h + 2 ^ (j + 1) * 0) : ℤ) : Z2) = c - (c' : Z2) := by
      push_cast; ring
    rw [this]; exact hc'
  rw [e1, e2, par_Tn_rep j N hN _ _ d1, par_Tn_rep j N hN _ _ d2]
  exact hh 0

/-! ## Theorem 1, core form -/

/-- The common length of the programs of a word. -/
def progLen (ds : List Ins) : ℕ := (ds.map fun d => len d.1 + 7 + len d.2.1).sum

/-- The common centering sum of the programs of a word. -/
def progS (ds : List Ins) : ℤ := (ds.map fun d => ssum d.1 + 3 + ssum d.2.1).sum

theorem len_prog : ∀ (ds : List Ins) (bs : List Bool), bs.length = ds.length → len (prog ds bs) = progLen ds := by
  intro ds; induction ds with
  | nil => intro bs _; simp [prog, progLen, len]
  | cons d ds ih =>
    intro bs hbs; cases bs with
    | nil => simp at hbs
    | cons b bs =>
      simp only [List.length_cons, add_left_inj] at hbs
      simp only [prog, len_append, len_insProg, ih bs hbs, progLen, List.map_cons, List.sum_cons]

theorem ssum_prog : ∀ (ds : List Ins) (bs : List Bool), bs.length = ds.length → ssum (prog ds bs) = progS ds := by
  intro ds; induction ds with
  | nil => intro bs _; simp [prog, progS, ssum]
  | cons d ds ih =>
    intro bs hbs; cases bs with
    | nil => simp at hbs
    | cons b bs =>
      simp only [List.length_cons, add_left_inj] at hbs
      simp only [prog, ssum_append, ssum_insProg, ih bs hbs, progS, List.map_cons, List.sum_cons]

theorem progLen_le (c : ℕ) : ∀ (ds : List Ins), (∀ d ∈ ds, len d.1 + 7 + len d.2.1 ≤ c) → progLen ds ≤ ds.length * c := by
  intro ds; induction ds with
  | nil => intro _; simp [progLen]
  | cons d ds ih =>
    intro h
    have h1 := h d (by simp)
    have h2 := ih (fun d' hd' => h d' (by simp [hd']))
    simp only [progLen, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    nlinarith

theorem exp_ne_of_bdry {m : ℕ} {D R : ℝ} (hRD : R < 2 * D) {Y : Fin m → Rec} (hY : Bdry D R Y) (A B : Fin m)
    (hAB : A ≠ B) (hD : 0 ≤ D) : (Y A).2 ≠ (Y B).2 := by
  intro h
  have h1 := abs_le.mp (hY A); have h2 := abs_le.mp (hY B)
  rw [h] at h1
  rcases lt_or_gt_of_ne hAB with hlt | hlt
  · have := idx_gap D hD A B hlt; linarith
  · have := idx_gap D hD B A hlt; linarith

/-- **Theorem 1, core form.**  For a word of conditional adjacent swaps on `m` labels, a start label `ℓ₀` with
record `3^(a₀) H₀`, and two target labels `A ≠ B`, there are a length `K`, a constant `c₀` and one constant `δ_t` per
instruction such that for every choice of control bits the seed `c₀ + Σ_t [b_t] δ_t` (modulo `2^(K+1)`) has parity
`0` after `K` steps if the selected swaps send `ℓ₀` to `A`, and `1` if they send it to `B`. -/
theorem theorem1_core {L : ℕ} {ρ : ℝ} {w C : ℕ} {CU : ℝ} {m : ℕ} (sc : Scales L ρ w C CU m)
    (hS : Steering L ρ w C) (hU : CoalescenceU CU) (ps : List ℕ) (hps : ∀ p ∈ ps, p + 1 < m)
    (x0 : Fin m → Rec) (hx : Bdry sc.D sc.R x0) (hβ : HistB x0 (3 * (3 / 2) ^ L))
    (ℓ0 : Fin m) (a0 : ℕ) (hℓ0 : x0 ℓ0 = (0, (a0 : ℤ))) (A B : Fin m) (hAB : A ≠ B)
    (Wb : ℕ) (hWb : (m : ℝ) * sc.D + sc.R ≤ Wb) :
    ∃ (K : ℕ) (c0 : Z2) (δs : List Z2), δs.length = ps.length ∧
      K ≤ ps.length * sc.cost + 2 + Nat.log 2 Wb ∧
      ∀ bs : List Bool, bs.length = ps.length → ∀ H : Z2,
        (perm m ps bs ℓ0 = A → par (Tn K (3 ^ a0 * (c0 + selSum δs bs + 2 ^ (K + 1) * H))) = 0) ∧
        (perm m ps bs ℓ0 = B → par (Tn K (3 ^ a0 * (c0 + selSum δs bs + 2 ^ (K + 1) * H))) = 1) := by
  obtain ⟨ds, hdl, hdc, Y, hY, _, hrun⟩ := compose sc hS hU ps hps x0 hx hβ
  have hR0 : (0 : ℝ) ≤ sc.R := Nat.cast_nonneg _
  have hD0 : 0 ≤ sc.D := hR0.trans sc.hRD
  have hE0 : 0 ≤ sc.E := by
    have : 0 ≤ sc.δ := le_trans (by have := sc.hρ; positivity) sc.hδ
    rw [sc.hE]; have := sc.hρ; positivity
  have hRD2 : (sc.R : ℝ) < 2 * sc.D := by
    have := sc.hDL; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have hne := exp_ne_of_bdry hRD2 hY A B hAB hD0
  -- exponents are positive
  have hpos : ∀ i, 0 ≤ (Y i).2 := by
    intro i
    have h1 := abs_le.mp (hY i); obtain ⟨c1, _⟩ := idx_range sc.D hD0 i
    have : (0 : ℝ) ≤ (Y i).2 := by have := sc.hDL; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
    exact_mod_cast this
  set aA := (Y A).2.toNat
  set aB := (Y B).2.toNat
  have eA : ((aA : ℕ) : ℤ) = (Y A).2 := Int.toNat_of_nonneg (hpos A)
  have eB : ((aB : ℕ) : ℤ) = (Y B).2 := Int.toNat_of_nonneg (hpos B)
  have hab : aA ≠ aB := fun h => hne (by rw [← eA, ← eB, h])
  obtain ⟨j, hj, hread⟩ := readout_Z2 (Y A).1 (Y B).1 aA aB hab
  obtain ⟨h, hh⟩ := hread 0 (by norm_num)
  obtain ⟨c0, δs, hδl, hsel⟩ := pack_select ds (h : Z2)
  set K := progLen ds + j
  refine ⟨K, c0, δs, by rw [hδl, hdl], ?_, fun bs hbs H => ?_⟩
  · have h1 : progLen ds ≤ ds.length * sc.cost := progLen_le sc.cost ds (fun d hd => by
      have := hdc d hd false; rw [len_insProg] at this; exact this)
    have h2 : (((aA : ℤ) - aB).natAbs) ≤ Wb := by
      have a1 := abs_le.mp (hY A); have a2 := abs_le.mp (hY B)
      obtain ⟨c1, c2⟩ := idx_range sc.D hD0 A; obtain ⟨d1, d2⟩ := idx_range sc.D hD0 B
      have : |(((aA : ℤ) - aB : ℤ) : ℝ)| ≤ Wb := by
        have eA' : ((aA : ℕ) : ℝ) = ((Y A).2 : ℝ) := by exact_mod_cast eA
        have eB' : ((aB : ℕ) : ℝ) = ((Y B).2 : ℝ) := by exact_mod_cast eB
        rw [abs_le]; push_cast; rw [eA', eB']; constructor <;> linarith
      have : (((aA : ℤ) - aB).natAbs : ℝ) ≤ Wb := by rwa [Nat.cast_natAbs, Int.cast_abs]
      exact_mod_cast this
    have h3 := Nat.log_mono_right (b := 2) h2
    rw [hdl] at h1; omega
  · set P := prog ds bs
    have hlen : len P = progLen ds := len_prog ds bs (by rw [hbs, hdl])
    have hss : ssum P = progS ds := ssum_prog ds bs (by rw [hbs, hdl])
    have hseed : c0 + selSum δs bs + 2 ^ (K + 1) * H = pack P ((h : Z2) + 2 ^ (j + 1) * (p3 (ssum P) * H)) := by
      have e1 := pack_affine P ((h : Z2) + 2 ^ (j + 1) * (p3 (ssum P) * H))
      have e2 := pack_affine P (h : Z2)
      have e3 : pack P (h : Z2) = c0 + selSum δs bs := hsel bs (by rw [hbs, hdl])
      have hg : gain P * (2 ^ (j + 1) * (p3 (ssum P) * H)) = 2 ^ (K + 1) * H := by
        have hp : p3 (-ssum P) * p3 (ssum P) = 1 := by rw [← p3_add, neg_add_cancel]; simp [p3]
        simp only [gain, hlen, K]
        rw [show progLen ds + j + 1 = progLen ds + (j + 1) by ring, pow_add]
        linear_combination (2 ^ progLen ds * 2 ^ (j + 1) * H) * hp
      rw [e1, mul_add, hg]
      linear_combination e2 - e3
    have hval : ∀ X : Z2, Tn K (3 ^ a0 * pack P X) = Tn j ((runRec P (x0 ℓ0)).1 + p3 (runRec P (x0 ℓ0)).2 * X) := by
      intro X
      rw [show K = len P + j by rw [hlen], Tn_add, ← run_value, hℓ0]
      simp [p3_nat]
    have hY' : runRec P (x0 ℓ0) = Y (perm m ps bs ℓ0) := by
      have := congrFun (hrun bs hbs) ℓ0
      simpa [runList_apply] using this
    rw [hseed, hval, hY']
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · rw [hA, ← eA, p3_nat]; exact (hh _).1
    · rw [hB, ← eB, p3_nat]; exact (hh _).2

end Collatz.Adic

/-!
# The scales of Proposition 1

`scales_of_R`: with `ρ = w⁻⁴`, and the draft's scales built from one even `R`:
`D = R³⁰`, amplification to `A = R²⁰` (`N₃ = 8w⁴R²⁰` chunks), a block of `R³² + R³⁵` fair bits with deviations
`T₁ = R¹⁷`, `T₂ = R¹⁸`, phases of `4w⁵R³⁰` chunks and a hold of `R³⁶` chunks, every condition of Proposition 1 holds
as soon as `R ≥ 10⁶ (C_U + 1)² w⁸ L⁴` and `3wR³⁰ ≤ w^C`.  In particular the draft's choice `R = w²⁰L⁴` works for all
large `w`.
-/

namespace Collatz.Adic

theorem pow_gap {x : ℝ} (hx : 10 ^ 6 ≤ x) {a b : ℕ} (hab : a + 1 ≤ b) : 10 ^ 6 * x ^ a ≤ x ^ b := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have h1 : x ^ (a + 1) ≤ x ^ b := pow_le_pow_right₀ hx1 hab
  have h2 : 10 ^ 6 * x ^ a ≤ x ^ a * x := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hx (pow_nonneg (by linarith) _)
  rw [pow_succ] at h1; linarith

theorem sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a ^ 2 + b) ≤ a + b + 1 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- The steering error and the V-bound in terms of `w` and `L`. -/
theorem small_bounds (w m L : ℕ) (hw : 1 ≤ w) (hmw : m ≤ w) (hL : 1 ≤ L) :
    let ρ : ℝ := 1 / (w : ℝ) ^ 4
    let δ : ℝ := m * L / 10 + ρ / 4
    let K : ℝ := 2 * (L / 10 + ρ / 8) ^ 2 + m * L ^ 2
    0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ δ ∧ δ ^ 2 / ρ + δ ≤ 2 * (w : ℝ) ^ 6 * L ^ 2 ∧ 0 ≤ K ∧
      Real.sqrt ((K / ρ) ^ 2 + K) ≤ 7 * (w : ℝ) ^ 5 * L ^ 2 := by
  intro ρ δ K
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hm : (m : ℝ) ≤ w := by exact_mod_cast hmw
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hw4 : (1 : ℝ) ≤ (w : ℝ) ^ 4 := one_le_pow₀ hw1
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by simp only [ρ]; rw [div_le_one (by positivity)]; exact hw4
  have hδ0 : 0 ≤ δ := by positivity
  have hwL : (1 : ℝ) ≤ w * L := by nlinarith
  have hδ : δ ≤ w * L := by
    simp only [δ]
    have : (m : ℝ) * L ≤ w * L := by nlinarith
    linarith
  have hdiv : δ ^ 2 / ρ = δ ^ 2 * (w : ℝ) ^ 4 := by simp only [ρ]; field_simp
  have hE : δ ^ 2 / ρ + δ ≤ 2 * (w : ℝ) ^ 6 * L ^ 2 := by
    rw [hdiv]
    have h1 : δ ^ 2 ≤ ((w : ℝ) * L) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
    have h2 : δ ^ 2 * (w : ℝ) ^ 4 ≤ ((w : ℝ) * L) ^ 2 * (w : ℝ) ^ 4 := by nlinarith
    have h3 : (w : ℝ) * L ≤ (w : ℝ) ^ 6 * L ^ 2 := by
      have : (w : ℝ) ≤ (w : ℝ) ^ 6 := by
        calc (w : ℝ) = w ^ 1 := (pow_one _).symm
          _ ≤ w ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
      have : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hK0 : 0 ≤ K := by positivity
  have hK : K ≤ 3 * w * (L : ℝ) ^ 2 := by
    simp only [K]
    have : (L : ℝ) / 10 + ρ / 8 ≤ L := by linarith
    have : ((L : ℝ) / 10 + ρ / 8) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    have : (m : ℝ) * L ^ 2 ≤ w * L ^ 2 := by nlinarith
    nlinarith
  have hKρ : K / ρ = K * (w : ℝ) ^ 4 := by simp only [ρ]; field_simp
  refine ⟨hρ0, hρ1, hδ0, hE, hK0, ?_⟩
  refine (sqrt_add_le _ _ (by positivity) hK0).trans ?_
  rw [hKρ]
  have h5 : (w : ℝ) * (w : ℝ) ^ 4 = (w : ℝ) ^ 5 := by ring
  have hw5 : (w : ℝ) ≤ (w : ℝ) ^ 5 := by
    calc (w : ℝ) = w ^ 1 := (pow_one _).symm
      _ ≤ w ^ 5 := pow_le_pow_right₀ hw1 (by norm_num)
  have h1 : K * (w : ℝ) ^ 4 ≤ 3 * (w : ℝ) ^ 5 * L ^ 2 := by nlinarith
  have h2 : K ≤ 3 * (w : ℝ) ^ 5 * L ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ (w : ℝ) ^ 5 * L ^ 2 := by nlinarith [one_le_pow₀ (n := 5) hw1]
  linarith

theorem exp_neg_le_inv (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 / (1 + y) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])

/-- The union bound of Step 4 at the draft's scales. -/
theorem hnum_bound (w m : ℕ) (CU : ℝ) (hCU : 0 ≤ CU) (hmw : m ≤ w) (x : ℝ) (hx6 : 10 ^ 6 ≤ x)
    (hxw : 10 ^ 6 * (CU + 1) ^ 2 * (w : ℝ) ^ 2 ≤ x) (hwx : (w : ℝ) ≤ x / 10 ^ 6)
    (n1 n2 : ℕ) (hn1 : (n1 : ℝ) = x ^ 32) (hn2 : (n2 : ℝ) = x ^ 35) (T1 T2 : ℝ) (hT1 : T1 = x ^ 17)
    (hT2 : T2 = x ^ 18) (Pm S : ℝ) (hPm0 : 0 ≤ Pm) (hPm : 1 + Pm + Real.sqrt S ≤ 3 * x ^ 17) :
    (m * 2 : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) * 2 ^ n2 +
      2 ^ n1 * ((m * 2 : ℝ) * (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) +
      2 ^ n1 * (m * (CU * (1 + Pm + Real.sqrt S) / Real.sqrt n2 * 2 ^ n2)) < 2 ^ n1 * 2 ^ n2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hm : (m : ℝ) ≤ w := by exact_mod_cast hmw
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  set Q : ℝ := 2 ^ n1 * 2 ^ n2
  have hQ : 0 < Q := by positivity
  -- the two Hoeffding terms
  have e1 : -2 * T1 ^ 2 / n1 = -(2 * x ^ 2) := by
    rw [hT1, hn1]; field_simp
  have e2 : -2 * T2 ^ 2 / n2 = -(2 * x) := by
    rw [hT2, hn2]; field_simp
  have t1 : Real.exp (-2 * T1 ^ 2 / n1) ≤ 1 / x := by
    rw [e1]; refine (exp_neg_le_inv _ (by positivity)).trans ?_
    exact one_div_le_one_div_of_le hx0 (by nlinarith)
  have t2 : Real.exp (-2 * T2 ^ 2 / n2) ≤ 1 / x := by
    rw [e2]; refine (exp_neg_le_inv _ (by positivity)).trans ?_
    exact one_div_le_one_div_of_le hx0 (by nlinarith)
  have hmx : (m : ℝ) * (1 / x) ≤ 1 / 10 ^ 6 := by
    rw [mul_one_div, div_le_div_iff₀ hx0 (by norm_num)]; nlinarith
  have a1 : (m * 2 : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) * 2 ^ n2 ≤ 4 / 10 ^ 6 * Q := by
    have : (m * 2 : ℝ) * (2 * 2 ^ n1 * Real.exp (-2 * T1 ^ 2 / n1)) * 2 ^ n2 =
        4 * (m * Real.exp (-2 * T1 ^ 2 / n1)) * Q := by simp only [Q]; ring
    rw [this]
    have : (m : ℝ) * Real.exp (-2 * T1 ^ 2 / n1) ≤ 1 / 10 ^ 6 :=
      (mul_le_mul_of_nonneg_left t1 hm0).trans hmx
    nlinarith
  have a2 : 2 ^ n1 * ((m * 2 : ℝ) * (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) ≤ 4 / 10 ^ 6 * Q := by
    have : 2 ^ n1 * ((m * 2 : ℝ) * (2 * 2 ^ n2 * Real.exp (-2 * T2 ^ 2 / n2))) =
        4 * (m * Real.exp (-2 * T2 ^ 2 / n2)) * Q := by simp only [Q]; ring
    rw [this]
    have : (m : ℝ) * Real.exp (-2 * T2 ^ 2 / n2) ≤ 1 / 10 ^ 6 :=
      (mul_le_mul_of_nonneg_left t2 hm0).trans hmx
    nlinarith
  -- the merging term
  have hsx : 1000 * (CU + 1) * w ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hs2 : Real.sqrt n2 = x ^ 17 * Real.sqrt x := by
    rw [hn2, show x ^ 35 = (x ^ 17) ^ 2 * x by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsn : 0 < Real.sqrt (n2 : ℝ) := by rw [hs2]; have := Real.sqrt_pos.mpr hx0; positivity
  have a3 : (m : ℝ) * (CU * (1 + Pm + Real.sqrt S) / Real.sqrt n2) ≤ 3 / 1000 := by
    rw [← mul_div_assoc, ← mul_assoc, div_le_iff₀ hsn, hs2]
    have hP0 : 0 ≤ 1 + Pm + Real.sqrt S := by positivity
    have b1 : (m : ℝ) * CU * (1 + Pm + Real.sqrt S) ≤ w * (CU + 1) * (3 * x ^ 17) := by
      have : (m : ℝ) * CU ≤ w * (CU + 1) := by nlinarith
      exact mul_le_mul this hPm hP0 (by positivity)
    have b2 : (w : ℝ) * (CU + 1) * (3 * x ^ 17) ≤ 3 / 1000 * (x ^ 17 * Real.sqrt x) := by
      have : 0 ≤ x ^ 17 := by positivity
      nlinarith
    linarith
  have a3' : 2 ^ n1 * (m * (CU * (1 + Pm + Real.sqrt S) / Real.sqrt n2 * 2 ^ n2)) ≤ 3 / 1000 * Q := by
    have : 2 ^ n1 * (m * (CU * (1 + Pm + Real.sqrt S) / Real.sqrt n2 * 2 ^ n2)) =
        ((m : ℝ) * (CU * (1 + Pm + Real.sqrt S) / Real.sqrt n2)) * Q := by simp only [Q]; ring
    rw [this]; nlinarith
  linarith

/-- The hold of Step 5 wipes the history bound. -/
theorem hold_bound (A r Λ L M : ℕ) (hM : A + 2 * r + Λ + 10 ≤ M) :
    (3 / 2 : ℝ) ^ A * ((3 / 2) ^ (7 + 2 * r) * ((3 / 2) ^ Λ * (3 * (3 / 2) ^ L + 2 * (3 / 2) ^ L + 1) + 1) + 1) ≤
      2 ^ M * (3 / 2) ^ L := by
  set a : ℝ := 3 / 2
  have ha : 1 ≤ a := by norm_num
  have hL1 : 1 ≤ a ^ L := one_le_pow₀ ha
  have hΛ1 : 1 ≤ a ^ Λ := one_le_pow₀ ha
  have h71 : 1 ≤ a ^ (7 + 2 * r) := one_le_pow₀ ha
  have hA1 : 1 ≤ a ^ A := one_le_pow₀ ha
  have s1 : a ^ Λ * (3 * a ^ L + 2 * a ^ L + 1) + 1 ≤ 7 * (a ^ Λ * a ^ L) := by nlinarith
  have s2 : a ^ (7 + 2 * r) * (a ^ Λ * (3 * a ^ L + 2 * a ^ L + 1) + 1) + 1 ≤
      8 * (a ^ (7 + 2 * r) * (a ^ Λ * a ^ L)) := by
    have : 1 ≤ a ^ (7 + 2 * r) * (a ^ Λ * a ^ L) := by nlinarith
    nlinarith
  have s3 : a ^ A * (a ^ (7 + 2 * r) * (a ^ Λ * (3 * a ^ L + 2 * a ^ L + 1) + 1) + 1) ≤
      8 * a ^ (A + (7 + 2 * r) + Λ) * a ^ L := by
    have e : a ^ (A + (7 + 2 * r) + Λ) = a ^ A * a ^ (7 + 2 * r) * a ^ Λ := by rw [pow_add, pow_add]
    rw [e]
    have := mul_le_mul_of_nonneg_left s2 (le_trans zero_le_one hA1)
    linarith
  have s4 : a ^ (A + (7 + 2 * r) + Λ) ≤ 2 ^ (A + (7 + 2 * r) + Λ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have s5 : (8 : ℝ) * 2 ^ (A + (7 + 2 * r) + Λ) ≤ 2 ^ M := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

theorem log_Bc (L R : ℕ) : Nat.log 2 (2 + 5 * 2 ^ L * (1 + 3 ^ (2 * R))) ≤ L + 4 * R + 6 := by
  have h9 : 3 ^ (2 * R) ≤ 2 ^ (4 * R) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) R
  have h1 : 1 ≤ 2 ^ (4 * R) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hlt : 2 + 5 * 2 ^ L * (1 + 3 ^ (2 * R)) < 2 ^ (L + 4 * R + 5) := by
    have : 5 * 2 ^ L * (1 + 3 ^ (2 * R)) ≤ 5 * 2 ^ L * (2 * 2 ^ (4 * R)) := by
      apply Nat.mul_le_mul_left; omega
    have e : 2 ^ (L + 4 * R + 5) = 32 * (2 ^ L * 2 ^ (4 * R)) := by rw [pow_add, pow_add]; ring
    have : 1 ≤ 2 ^ L * 2 ^ (4 * R) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

theorem mono_le (w L : ℕ) (CU : ℝ) (hCU : 0 ≤ CU) (hw : 1 ≤ w) (hL : 1 ≤ L) (a b : ℕ) (ha : a ≤ 8) (hb : b ≤ 4) :
    (w : ℝ) ^ a * (L : ℝ) ^ b ≤ (CU + 1) ^ 2 * (w : ℝ) ^ 8 * (L : ℝ) ^ 4 := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (w : ℝ) ^ a ≤ (w : ℝ) ^ 8 := pow_le_pow_right₀ hw1 ha
  have h2 : (L : ℝ) ^ b ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 hb
  have h3 : (w : ℝ) ^ a * (L : ℝ) ^ b ≤ (w : ℝ) ^ 8 * (L : ℝ) ^ 4 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : (1 : ℝ) ≤ (CU + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h5 : (0 : ℝ) ≤ (w : ℝ) ^ 8 * (L : ℝ) ^ 4 := by positivity
  rw [mul_assoc]; nlinarith

/-- The scale inequalities, as real arithmetic in `x = R`. -/
theorem scale_ineqs (x w m L E sv N3L Λ Wc : ℝ) (hx6 : 10 ^ 6 ≤ x) (hwx : w ≤ x / 10 ^ 6) (hLx : L ≤ x / 10 ^ 6)
    (hL0 : 0 ≤ L) (hEx : E ≤ x / 10 ^ 5) (hE0 : 0 ≤ E) (hsv : sv ≤ x / 10 ^ 5) (hsv0 : 0 ≤ sv)
    (hΛ : Λ ≤ 12800 * x ^ 2) (hΛ0 : 0 ≤ Λ) (hN : N3L ≤ x ^ 21 / 10 ^ 5) (hN0 : 0 ≤ N3L)
    (hm : m ≤ w) (hm0 : 0 ≤ m) (hm1 : m + 1 ≤ w) (hw1 : 1 ≤ w) (hC : 3 * w * x ^ 30 ≤ Wc) :
    x ≤ x ^ 30 ∧ L + 2 * E < x ∧ L + 2 * E < x ^ 30 / 2 - x / 2 ∧ (m + 1) * x ^ 30 + E + x ≤ Wc ∧
    x + 2 * E ≤ 2 * x ∧ m * x ^ 30 + 2 * (E + Λ) ≤ w * x ^ 30 + x ^ 3 ∧ L + 2 * sv < x ∧ 7 + 2 * x ≤ 4 * x ∧
    2 * (7 + 2 * x + N3L / 2) + L + 2 * (E + Λ + 4 + 2 * x) < x ^ 30 / 2 - x / 2 ∧
    m * x ^ 30 + x ^ 30 / 2 + (E + Λ + 4 + 2 * x) + (7 + 2 * x + N3L / 2) ≤ Wc ∧
    (w * x ^ 30 + x ^ 3) + x ^ 17 ≤ x ^ 32 / 2 ∧ 4 * x + sv ≤ 5 * x ∧
    L + 2 * E + 2 * ((E + Λ + 4 + 2 * x) + 7 + 2 * x + N3L / 2 + x ^ 17 + x ^ 18) < x ^ 30 / 2 - x / 2 ∧
    L + 2 * E + 2 * sv + 2 * (x ^ 17 + x ^ 18) < x + x ^ 20 ∧
    m * x ^ 30 + x ^ 30 / 2 + ((E + Λ + 4 + 2 * x) + 7 + 2 * x + N3L / 2 + x ^ 17 + x ^ 18) + E ≤ Wc ∧
    E ≤ x / 10 ∧
    2 * ((7 + 2 * x + N3L) + x ^ 32 + ((7 + 2 * x + N3L) + x ^ 32 + (w * x ^ 30 + x ^ 3)) + (5 * x + 2 * x ^ 17) + 2)
      ≤ (3 * x ^ 16) ^ 2 ∧
    1 + (5 * x + 2 * x ^ 17) + 3 * x ^ 16 ≤ 3 * x ^ 17 ∧
    N3L + (x ^ 32 + x ^ 35) + 2 * x + Λ + 10 ≤ x ^ 36 := by
  have g := fun a b (h : a + 1 ≤ b) => pow_gap hx6 (a := a) (b := b) h
  have hx0 : 0 < x := by linarith
  have q2 := g 1 2 (by norm_num); have q3 := g 2 3 (by norm_num); have q16 := g 3 16 (by norm_num)
  have q17 := g 16 17 (by norm_num); have q18 := g 17 18 (by norm_num); have q20 := g 18 20 (by norm_num)
  have q21 := g 20 21 (by norm_num); have q30 := g 21 30 (by norm_num); have q31 := g 30 31 (by norm_num)
  have q32 := g 31 32 (by norm_num); have q35 := g 32 35 (by norm_num); have q36 := g 35 36 (by norm_num)
  simp only [pow_one] at q2
  have p := fun k : ℕ => (pow_pos hx0 k).le
  have p16 := p 16; have p17 := p 17; have p18 := p 18; have p20 := p 20; have p21 := p 21
  have p30 := p 30; have p31 := p 31; have p32 := p 32; have p35 := p 35; have p3 := p 3; have p2 := p 2
  have hwx30 : w * x ^ 30 ≤ x ^ 31 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right hwx p30
    have e : x / 10 ^ 6 * x ^ 30 = x ^ 31 / 10 ^ 6 := by ring
    linarith
  have hmx30 : m * x ^ 30 ≤ w * x ^ 30 := mul_le_mul_of_nonneg_right hm p30
  have hm1x : (m + 1) * x ^ 30 ≤ w * x ^ 30 := mul_le_mul_of_nonneg_right hm1 p30
  have hwge : x ^ 30 ≤ w * x ^ 30 := by nlinarith
  refine ⟨by nlinarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    ?_, by linarith, by linarith⟩
  have : (3 * x ^ 16) ^ 2 = 9 * x ^ 32 := by ring
  rw [this]; linarith

/-- **The draft's scales satisfy every condition of Proposition 1.** -/
theorem scales_of_R (w m L C : ℕ) (CU : ℝ) (hCU : 0 ≤ CU) (hw : 1 ≤ w) (hm2 : 2 * m ≤ w) (hL : Even L)
    (hL25 : 25 ≤ L) (R : ℕ) (hRe : Even R) (hR : 10 ^ 6 * ((CU + 1) ^ 2 * (w : ℝ) ^ 8 * (L : ℝ) ^ 4) ≤ R)
    (hC : 3 * (w : ℝ) * (R : ℝ) ^ 30 ≤ ((w ^ C : ℕ) : ℝ)) :
    ∃ sc : Scales L (1 / (w : ℝ) ^ 4) w C CU m, sc.D = (R : ℝ) ^ 30 ∧ sc.R = R ∧
      sc.cost = 4 * w ^ 5 * R ^ 30 * L + 200 * (7 + 6 * R + L) ^ 2 + 7 + 2 * R + 8 * w ^ 4 * R ^ 20 * L +
        (R ^ 32 + R ^ 35) + (4 * w ^ 5 * R ^ 30 + R ^ 36) * L := by
  have hL1 : 1 ≤ L := by omega
  have hmw : m ≤ w := by omega
  obtain ⟨hρ0, hρ1, hδ0, hEb, hK0, hsq⟩ := small_bounds w m L hw hmw hL1
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : (m : ℝ) ≤ w := by exact_mod_cast hmw
  have hm1 : (m : ℝ) + 1 ≤ w := by
    have : m + 1 ≤ w := by omega
    exact_mod_cast this
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hB := mono_le w L CU hCU hw hL1
  have hx6 : (10 : ℝ) ^ 6 ≤ R := le_trans (by nlinarith [hB 0 0 (by norm_num) (by norm_num)]) hR
  have hx0 : (0 : ℝ) < R := by linarith
  have hwx : (w : ℝ) ≤ R / 10 ^ 6 := by
    have := hB 1 0 (by norm_num) (by norm_num); simp at this
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hLx : (L : ℝ) ≤ R / 10 ^ 6 := by
    have := hB 0 1 (by norm_num) (by norm_num); simp at this
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hEx := le_trans hEb (by have := hB 6 2 (by norm_num) (by norm_num); linarith : 2 * (w : ℝ) ^ 6 * L ^ 2 ≤ R / 10 ^ 5)
  have hsqx := le_trans hsq (by have := hB 5 2 (by norm_num) (by norm_num); linarith : 7 * (w : ℝ) ^ 5 * L ^ 2 ≤ R / 10 ^ 5)
  have h8 : 8 * (w : ℝ) ^ 4 * L ≤ R / 10 ^ 5 := by
    have := hB 4 1 (by norm_num) (by norm_num); simp only [pow_one] at this; linarith
  have hxw2 : 10 ^ 6 * (CU + 1) ^ 2 * (w : ℝ) ^ 2 ≤ R := by
    have h1 : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 8 * L ^ 4 := by
      have := hB 2 0 (by norm_num) (by norm_num)
      have a : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 8 := pow_le_pow_right₀ hw1 (by norm_num)
      have b : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hL1)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < w) 8]
    have h2 : (0 : ℝ) ≤ (CU + 1) ^ 2 := by positivity
    nlinarith
  set ρ : ℝ := 1 / (w : ℝ) ^ 4 with hρ
  set δ : ℝ := m * L / 10 + ρ / 4 with hδ
  set Kp : ℝ := 2 * (L / 10 + ρ / 8) ^ 2 + m * L ^ 2 with hKp
  set E : ℝ := δ ^ 2 / ρ + δ with hE
  set Vm : ℝ := (Kp / ρ) ^ 2 + Kp with hVm
  set x : ℝ := (R : ℝ) with hx
  set N3L : ℝ := 8 * (w : ℝ) ^ 4 * x ^ 20 * L with hN3L
  set Λ : ℝ := 200 * (7 + 6 * x + L) ^ 2 with hΛ
  have hΛb : Λ ≤ 12800 * x ^ 2 := by
    have : (7 : ℝ) + 6 * x + L ≤ 8 * x := by linarith
    have : ((7 : ℝ) + 6 * x + L) ^ 2 ≤ (8 * x) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    simp only [hΛ]; nlinarith
  have hNb : N3L ≤ x ^ 21 / 10 ^ 5 := by
    have e : N3L = (8 * (w : ℝ) ^ 4 * L) * x ^ 20 := by simp only [hN3L]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h8 (pow_pos hx0 20).le
    have e2 : x / 10 ^ 5 * x ^ 20 = x ^ 21 / 10 ^ 5 := by ring
    linarith
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19⟩ :=
    scale_ineqs x w m L E (Real.sqrt Vm) N3L Λ ((w ^ C : ℕ) : ℝ) hx6 hwx hLx hL0 hEx hE0 hsqx
      (Real.sqrt_nonneg _) hΛb (by positivity) hNb (by positivity) hm hm0 hm1 hw1 hC
  have hρN3 : ρ * ((8 * w ^ 4 * R ^ 20 : ℕ) : ℝ) / 8 = x ^ 20 := by
    simp only [hρ, hx]; push_cast; field_simp
  have hρN1 : ρ * ((4 * w ^ 5 * R ^ 30 : ℕ) : ℝ) = 4 * w * x ^ 30 := by
    simp only [hρ, hx]; push_cast; field_simp
  have fspeed : 4 * (m * x ^ 30) ≤ ρ * ((4 * w ^ 5 * R ^ 30 : ℕ) : ℝ) := by
    rw [hρN1]; have := mul_le_mul_of_nonneg_right hm (pow_pos hx0 30).le; linarith
  have fBc : (3 * (3 / 2 : ℝ) ^ L + 2 * (3 / 2) ^ L) * (1 + 3 ^ (2 * R)) ≤ ((5 * 2 ^ L * (1 + 3 ^ (2 * R)) : ℕ) : ℝ) := by
    push_cast
    have : (3 / 2 : ℝ) ^ L ≤ 2 ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
    have h0 : (0 : ℝ) ≤ 1 + 3 ^ (2 * R) := by positivity
    have := mul_le_mul_of_nonneg_right this h0
    have e : (3 * (3 / 2 : ℝ) ^ L + 2 * (3 / 2) ^ L) * (1 + 3 ^ (2 * R)) = 5 * ((3 / 2 : ℝ) ^ L * (1 + 3 ^ (2 * R))) := by
      ring
    rw [e]; linarith
  have fΛ2 : 200 * (1 + 2 * R + Nat.log 2 (2 + 5 * 2 ^ L * (1 + 3 ^ (2 * R)))) ^ 2 ≤ 200 * (7 + 6 * R + L) ^ 2 := by
    have := log_Bc L R
    have : 1 + 2 * R + Nat.log 2 (2 + 5 * 2 ^ L * (1 + 3 ^ (2 * R))) ≤ 7 + 6 * R + L := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  have hcΛ : (((200 * (7 + 6 * R + L) ^ 2 : ℕ)) : ℝ) = Λ := by simp only [hΛ, hx]; push_cast; ring
  have hcN : (((8 * w ^ 4 * R ^ 20 : ℕ)) : ℝ) * L = N3L := by simp only [hN3L, hx]; push_cast; ring
  have fnum := hnum_bound w m CU hCU hmw x hx6 hxw2 hwx (R ^ 32) (R ^ 35) (by simp [hx]) (by simp [hx]) (x ^ 17) (x ^ 18)
    rfl rfl (((5 * R + 2 * R ^ 17 : ℕ) : ℝ))
    (2 * (((7 + 2 * R + 8 * w ^ 4 * R ^ 20 * L : ℕ) : ℝ) + ((R ^ 32 : ℕ) : ℝ) +
      (((7 + 2 * R + 8 * w ^ 4 * R ^ 20 * L : ℕ) : ℝ) + ((R ^ 32 : ℕ) : ℝ) + ((w * R ^ 30 + R ^ 3 : ℕ) : ℝ)) +
      ((5 * R + 2 * R ^ 17 : ℕ) : ℝ) + 2)) (by positivity) (by
        have hs : Real.sqrt (2 * (((7 + 2 * R + 8 * w ^ 4 * R ^ 20 * L : ℕ) : ℝ) + ((R ^ 32 : ℕ) : ℝ) +
            (((7 + 2 * R + 8 * w ^ 4 * R ^ 20 * L : ℕ) : ℝ) + ((R ^ 32 : ℕ) : ℝ) + ((w * R ^ 30 + R ^ 3 : ℕ) : ℝ)) +
            ((5 * R + 2 * R ^ 17 : ℕ) : ℝ) + 2)) ≤ 3 * x ^ 16 := by
          rw [Real.sqrt_le_left (by positivity)]
          have e : ((7 + 2 * R + 8 * w ^ 4 * R ^ 20 * L : ℕ) : ℝ) = 7 + 2 * x + N3L := by
            simp only [hN3L, hx]; push_cast; ring
          rw [e]; push_cast; rw [← hx]; linarith
        push_cast; rw [← hx]; push_cast at hs; linarith)
  have fhold := hold_bound (8 * w ^ 4 * R ^ 20 * L + (R ^ 32 + R ^ 35)) R (200 * (7 + 6 * R + L) ^ 2) L
    (4 * w ^ 5 * R ^ 30 + R ^ 36) (by
      have : ((8 * w ^ 4 * R ^ 20 * L + (R ^ 32 + R ^ 35) + 2 * R + 200 * (7 + 6 * R + L) ^ 2 + 10 : ℕ) : ℝ) ≤
          ((R ^ 36 : ℕ) : ℝ) := by
        have e : ((8 * w ^ 4 * R ^ 20 * L + (R ^ 32 + R ^ 35) + 2 * R + 200 * (7 + 6 * R + L) ^ 2 + 10 : ℕ) : ℝ) =
            N3L + (x ^ 32 + x ^ 35) + 2 * x + Λ + 10 := by
          simp only [hN3L, hΛ, hx]; push_cast; ring
        rw [e]; push_cast; rw [← hx]; exact c19
      have := (Nat.cast_le (α := ℝ)).mp this
      omega)
  have fR : 0 < R := by have : (0 : ℝ) < (R : ℝ) := hx0; exact_mod_cast this
  have fw : 0 < w := by omega
  have fN1 : 0 < 4 * w ^ 5 * R ^ 30 := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos fw 5)) (pow_pos fR 30)
  have fev : 2 ∣ R ^ 32 + R ^ 35 := by
    obtain ⟨k, hk⟩ := hRe
    exact ⟨k * R ^ 31 + k * R ^ 34, by subst hk; ring⟩
  refine ⟨
    { D := x ^ 30, R := R, E := E, δ := δ, K := Kp, Vm := Vm, N1 := 4 * w ^ 5 * R ^ 30, dmax := 2 * R,
      Bc := 5 * 2 ^ L * (1 + 3 ^ (2 * R)), Λ2 := 200 * (7 + 6 * R + L) ^ 2, Emax := w * R ^ 30 + R ^ 3,
      N3 := 8 * w ^ 4 * R ^ 20, n1 := R ^ 32, n2 := R ^ 35, T1 := x ^ 17, T2 := x ^ 18, Gap0 := 5 * R,
      Pmax := 5 * R + 2 * R ^ 17, N5 := 4 * w ^ 5 * R ^ 30, Nh := R ^ 36,
      hm2 := hm2, hρ := hρ0, hL := hL, hL25 := hL25, hCU := hCU, hδ := le_rfl, hE := rfl, hK := le_rfl,
      hVm := rfl, hRD := c1, hRL := c2, hDL := c3, hwin := c4, hN1 := fN1, hspeed := fspeed,
      hdmax := by push_cast; exact c5, hBc := fBc, hΛ2 := fΛ2,
      hEmax := by rw [hcΛ]; push_cast; rw [← hx]; exact c6,
      hRV := c7, hR7 := c8, hsep := by rw [hcΛ, hcN]; exact c9, hw2 := by rw [hcΛ, hcN]; exact c10,
      hn1 := pow_pos fR 32, hn2 := pow_pos fR 35,
      hev := fev,
      hT1 := by positivity, hT2 := by positivity,
      hlow := by push_cast; rw [← hx]; exact c11,
      hG0 := by push_cast; rw [← hx]; exact c12,
      hP := by push_cast; linarith,
      hnum := fnum, hN5 := fN1, hspeed5 := fspeed,
      h5a := by rw [hcΛ, hcN]; exact c13,
      h5b := by rw [hρN3]; exact c14,
      h5d := by rw [hcΛ, hcN]; exact c15,
      hER := c16, hNh := fhold}, rfl, rfl, rfl⟩

end Collatz.Adic

/-!
# Proposition 1 and Theorem 1 at the draft's scales

With estimate (1) and the unequal-exponent estimate of Appendix A as hypotheses, Lemma 1 gives steering with
`L = L(w)` and `ρ = w⁻⁴`, and the draft's scales `R = w²⁰L⁴`, `D = R³⁰` satisfy every condition of Proposition 1
for all large `w`.
-/

namespace Collatz.Adic

theorem Lw_le (K w : ℕ) (hw : 1 ≤ w) : Lw K w ≤ 4 ^ K * w ^ (2 * K) := by
  unfold Lw
  have h : 2 ^ Nat.log 2 w ≤ w := Nat.pow_log_le_self 2 (by omega)
  have h4 : 4 ^ Nat.log 2 w ≤ w ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h 2
  rw [mul_add, mul_one, pow_add, mul_comm (4 ^ _) _, mul_comm K, pow_mul, mul_comm 2 K, pow_mul]
  rw [mul_comm (4 ^ K)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by simpa [pow_mul] using h4) K) |>.trans (by
    rw [← pow_mul, mul_comm 2 K, pow_mul]; ring_nf; exact le_rfl)

theorem Lw_even (K w : ℕ) (hK : 1 ≤ K) : Even (Lw K w) := by
  unfold Lw
  obtain ⟨e, he⟩ : ∃ e, K * (Nat.log 2 w + 1) = e + 1 := ⟨K * (Nat.log 2 w + 1) - 1, by
    have : 1 ≤ K * (Nat.log 2 w + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega⟩
  rw [he, pow_succ]; exact ⟨2 * 4 ^ e, by ring⟩

theorem Lw_ge (K w : ℕ) (hK : 3 ≤ K) : 25 ≤ Lw K w := by
  unfold Lw
  have : 3 ≤ K * (Nat.log 2 w + 1) := by nlinarith
  calc 25 ≤ 4 ^ 3 := by norm_num
    _ ≤ 4 ^ (K * (Nat.log 2 w + 1)) := Nat.pow_le_pow_right (by norm_num) this

/-- **The draft's scales work for all large `w`.** -/
theorem scales_draft (K : ℕ) (hK : 17 ≤ K) (CU : ℝ) (hCU : 0 ≤ CU) :
    ∃ w1 : ℕ, ∀ w, w1 ≤ w → ∀ m, 2 * m ≤ w →
      ∃ sc : Scales (Lw K w) (1 / (w : ℝ) ^ 4) w (602 + 360 * K) CU m,
        sc.D = ((w ^ 20 * Lw K w ^ 4 : ℕ) : ℝ) ^ 30 ∧ sc.R = w ^ 20 * Lw K w ^ 4 ∧
        sc.cost = 4 * w ^ 5 * (w ^ 20 * Lw K w ^ 4) ^ 30 * Lw K w + 200 * (7 + 6 * (w ^ 20 * Lw K w ^ 4) + Lw K w) ^ 2 +
          7 + 2 * (w ^ 20 * Lw K w ^ 4) + 8 * w ^ 4 * (w ^ 20 * Lw K w ^ 4) ^ 20 * Lw K w +
          ((w ^ 20 * Lw K w ^ 4) ^ 32 + (w ^ 20 * Lw K w ^ 4) ^ 35) +
          (4 * w ^ 5 * (w ^ 20 * Lw K w ^ 4) ^ 30 + (w ^ 20 * Lw K w ^ 4) ^ 36) * Lw K w := by
  refine ⟨max 4 ⌈10 ^ 6 * (CU + 1) ^ 2⌉₊, fun w hw m hm => ?_⟩
  have hw4 : 4 ≤ w := le_trans (le_max_left _ _) hw
  have hwc : 10 ^ 6 * (CU + 1) ^ 2 ≤ (w : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hw)
  set L := Lw K w
  have hLe : Even L := Lw_even K w (by omega)
  have hL25 : 25 ≤ L := Lw_ge K w (by omega)
  set R := w ^ 20 * L ^ 4
  have hRe : Even R := by
    obtain ⟨k, hk⟩ := hLe
    exact ⟨w ^ 20 * (8 * k ^ 4), by simp only [R, hk]; ring⟩
  have hR : 10 ^ 6 * ((CU + 1) ^ 2 * (w : ℝ) ^ 8 * (L : ℝ) ^ 4) ≤ (R : ℝ) := by
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
    have h12 : (w : ℝ) ≤ (w : ℝ) ^ 12 := by
      calc (w : ℝ) = w ^ 1 := (pow_one _).symm
        _ ≤ w ^ 12 := pow_le_pow_right₀ hw1 (by norm_num)
    have e : (R : ℝ) = (w : ℝ) ^ 12 * ((w : ℝ) ^ 8 * (L : ℝ) ^ 4) := by simp only [R]; push_cast; ring
    rw [e]
    have : (0 : ℝ) ≤ (w : ℝ) ^ 8 * (L : ℝ) ^ 4 := by positivity
    nlinarith
  have hC : 3 * (w : ℝ) * (R : ℝ) ^ 30 ≤ ((w ^ (602 + 360 * K) : ℕ) : ℝ) := by
    have hn : 3 * w * R ^ 30 ≤ w ^ (602 + 360 * K) := by
      have hL := Lw_le K w (by omega)
      have h4 : 4 ^ K ≤ w ^ K := Nat.pow_le_pow_left hw4 K
      have hL' : L ≤ w ^ (3 * K) := by
        calc L ≤ 4 ^ K * w ^ (2 * K) := hL
          _ ≤ w ^ K * w ^ (2 * K) := Nat.mul_le_mul_right _ h4
          _ = w ^ (3 * K) := by rw [← pow_add]; ring_nf
      have hR' : R ≤ w ^ (20 + 12 * K) := by
        calc R = w ^ 20 * L ^ 4 := rfl
          _ ≤ w ^ 20 * (w ^ (3 * K)) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL' 4)
          _ = w ^ (20 + 12 * K) := by rw [← pow_mul, ← pow_add]; ring_nf
      calc 3 * w * R ^ 30 ≤ w * w * (w ^ (20 + 12 * K)) ^ 30 := by
            apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left hR' 30)
        _ = w ^ (602 + 360 * K) := by rw [← pow_mul]; ring_nf
    exact_mod_cast hn
  obtain ⟨sc, hD, hRR, hcost⟩ := scales_of_R w m L (602 + 360 * K) CU hCU (by omega) hm hLe hL25 R hRe hR hC
  exact ⟨sc, by rw [hD], hRR, hcost⟩

/-- The cost of one instruction at the draft's scales. -/
def draftCost (K w : ℕ) : ℕ :=
  4 * w ^ 5 * (w ^ 20 * Lw K w ^ 4) ^ 30 * Lw K w + 200 * (7 + 6 * (w ^ 20 * Lw K w ^ 4) + Lw K w) ^ 2 +
    7 + 2 * (w ^ 20 * Lw K w ^ 4) + 8 * w ^ 4 * (w ^ 20 * Lw K w ^ 4) ^ 20 * Lw K w +
    ((w ^ 20 * Lw K w ^ 4) ^ 32 + (w ^ 20 * Lw K w ^ 4) ^ 35) +
    (4 * w ^ 5 * (w ^ 20 * Lw K w ^ 4) ^ 30 + (w ^ 20 * Lw K w ^ 4) ^ 36) * Lw K w

/-- **Proposition 1 at the draft's scales**, from estimate (1) and the unequal-exponent estimate. -/
theorem prop1_draft (C0 CU : ℝ) (hC0 : 0 ≤ C0) (hcoal : Coalescence C0) (hCU : 0 ≤ CU) (hU : CoalescenceU CU) :
    ∃ K : ℕ, 17 ≤ K ∧ ∃ w0 : ℕ, ∀ w, w0 ≤ w → ∀ m, 2 * m ≤ w → ∀ (lo hi : Fin m), (hi : ℕ) = lo + 1 →
      ∀ x : Fin m → Rec, Bdry (((w ^ 20 * Lw K w ^ 4 : ℕ) : ℝ) ^ 30) (w ^ 20 * Lw K w ^ 4 : ℕ) x →
        HistB x (3 * (3 / 2) ^ Lw K w) →
        ∃ (Pre Post : List Chunk) (r0 r1 : Z2) (Y : Fin m → Rec),
          runList (Pre ++ (7, 3, r0) :: Post) x = Y ∧
          runList (Pre ++ (7, 3, r1) :: Post) x = Y ∘ Equiv.swap lo hi ∧
          Bdry (((w ^ 20 * Lw K w ^ 4 : ℕ) : ℝ) ^ 30) (w ^ 20 * Lw K w ^ 4 : ℕ) Y ∧
          HistB Y (3 * (3 / 2) ^ Lw K w) ∧ len (Pre ++ (7, 3, r0) :: Post) ≤ draftCost K w := by
  obtain ⟨K, hK17, hK⟩ := steering_of_coalescence C0 hC0 hcoal
  obtain ⟨ws, hws⟩ := hK (602 + 360 * K)
  obtain ⟨w1, hw1⟩ := scales_draft K hK17 CU hCU
  refine ⟨K, hK17, max ws w1, fun w hw m hm lo hi hhi x hx hβ => ?_⟩
  obtain ⟨sc, hD, hR, hcost⟩ := hw1 w (le_trans (le_max_right _ _) hw) m hm
  have hS : Steering (Lw K w) (1 / (w : ℝ) ^ 4) w (602 + 360 * K) := hws w (le_trans (le_max_left _ _) hw)
  rw [← hD, ← hR] at hx ⊢
  obtain ⟨Pre, Post, r0, r1, Y, h0, h1, hY, hβY, hlen⟩ := prop1_sc sc hS hU lo hi hhi x hx hβ
  refine ⟨Pre, Post, r0, r1, Y, h0, h1, hY, hβY, ?_⟩
  rw [hcost] at hlen; exact hlen

/-- **Theorem 1, core form, at the draft's scales.**  The start list is `3^((i+1)D) H₀`. -/
theorem theorem1_draft (C0 CU : ℝ) (hC0 : 0 ≤ C0) (hcoal : Coalescence C0) (hCU : 0 ≤ CU) (hU : CoalescenceU CU) :
    ∃ K : ℕ, 17 ≤ K ∧ ∃ w0 : ℕ, ∀ w, w0 ≤ w → ∀ m, 2 * m ≤ w →
      ∀ (ps : List ℕ), (∀ p ∈ ps, p + 1 < m) → ∀ (ℓ0 A B : Fin m), A ≠ B →
        ∃ (T : ℕ) (c0 : Z2) (δs : List Z2), δs.length = ps.length ∧
          T ≤ ps.length * draftCost K w + 2 + Nat.log 2 ((m + 1) * (w ^ 20 * Lw K w ^ 4) ^ 30) ∧
          ∀ bs : List Bool, bs.length = ps.length → ∀ H : Z2,
            (perm m ps bs ℓ0 = A →
              par (Tn T (3 ^ (((ℓ0 : ℕ) + 1) * (w ^ 20 * Lw K w ^ 4) ^ 30) * (c0 + selSum δs bs + 2 ^ (T + 1) * H))) = 0) ∧
            (perm m ps bs ℓ0 = B →
              par (Tn T (3 ^ (((ℓ0 : ℕ) + 1) * (w ^ 20 * Lw K w ^ 4) ^ 30) * (c0 + selSum δs bs + 2 ^ (T + 1) * H))) = 1) := by
  obtain ⟨K, hK17, hK⟩ := steering_of_coalescence C0 hC0 hcoal
  obtain ⟨ws, hws⟩ := hK (602 + 360 * K)
  obtain ⟨w1, hw1⟩ := scales_draft K hK17 CU hCU
  refine ⟨K, hK17, max ws w1, fun w hw m hm ps hps ℓ0 A B hAB => ?_⟩
  obtain ⟨sc, hD, hR, hcost⟩ := hw1 w (le_trans (le_max_right _ _) hw) m hm
  have hS : Steering (Lw K w) (1 / (w : ℝ) ^ 4) w (602 + 360 * K) := hws w (le_trans (le_max_left _ _) hw)
  set Rn := w ^ 20 * Lw K w ^ 4
  set x0 : Fin m → Rec := fun i => (0, (((i : ℕ) + 1) * Rn ^ 30 : ℕ))
  have hx0 : Bdry sc.D sc.R x0 := by
    intro i; rw [hD, hR]; simp only [x0]; push_cast
    have : (0 : ℝ) ≤ (Rn : ℝ) / 10 := by positivity
    simpa using this
  have hβ0 : HistB x0 (3 * (3 / 2) ^ Lw K w) :=
    histB_mono (histB_init (fun i => (((i : ℕ) + 1) * Rn ^ 30 : ℕ))) (by positivity)
  have hWb : (m : ℝ) * sc.D + sc.R ≤ (((m + 1) * Rn ^ 30 : ℕ) : ℝ) := by
    rw [hD, hR]; push_cast
    have h1 : (1 : ℝ) ≤ (Rn : ℝ) := by
      have hpos : (0 : ℝ) < (sc.R : ℝ) := by
        have h := sc.hRL
        have hE : 0 ≤ sc.E := by
          have : 0 ≤ sc.δ := le_trans (by have := sc.hρ; positivity) sc.hδ
          rw [sc.hE]; have := sc.hρ; positivity
        have : (0 : ℝ) ≤ Lw K w := Nat.cast_nonneg _
        linarith
      rw [hR] at hpos
      have : 1 ≤ Rn := by exact_mod_cast hpos
      exact_mod_cast this
    have : (Rn : ℝ) ≤ (Rn : ℝ) ^ 30 := by
      calc (Rn : ℝ) = Rn ^ 1 := (pow_one _).symm
        _ ≤ Rn ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    linarith
  obtain ⟨T, c0, δs, hl, hT, hread⟩ := theorem1_core sc hS hU ps hps x0 hx0 hβ0 ℓ0
    (((ℓ0 : ℕ) + 1) * Rn ^ 30) (by simp [x0]) A B hAB _ hWb
  refine ⟨T, c0, δs, hl, by rw [hcost] at hT; exact hT, hread⟩

end Collatz.Adic
