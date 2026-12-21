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
