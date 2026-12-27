import CollatzLHard.Circuit

/-!
# The reduction from ORD to Collatz prediction as a threshold circuit family

This file puts the pieces together.

* An ORD instance on `n` vertices (a line `π` through `0, …, n − 1` and two vertices `a`, `b`) is given to the circuit
  as the bits `ordEnc π a b`: the successor matrix (`edge u w`: `w` follows `u` on the line) and the two vertices in
  unary (`isA v`: `v = a`; `isB v`: `v = b`).
* `ordBits_src`: **every control bit of the ORD word is one of these input bits or a constant**, and which one
  depends on `n` alone (`srcList n`).
* `cost_poly`: the step count of `ord_hard_unconditional` is at most `C n^e`.
* `collatz_ord_tc0`: **there are constants `C`, `e` such that for every `n ≥ 1` there are `N ≤ C n^e` output bits,
  each computed from the instance bits by a threshold circuit of depth `6` with at most `C n^e` gates, and for every
  ORD instance on `n` vertices the number `x` they spell has exactly `N` binary digits and
  `F(x) = [a precedes b]`.**

So ORD many-one reduces to `F` by a nonuniform family of constant-depth, polynomial-size circuits of linear threshold
gates (the constants `A_i`, `Δ_t` are the advice).  What is cited and not formalized: such families are TC⁰
(Goldmann–Håstad–Razborov), and ORD is L-complete under (much weaker) reductions (Etessami).
-/

namespace Collatz.Adic

open Collatz.Ord Collatz.Circuit

/-! ## The instance bits and the control bits -/

/-- The input bits of an ORD instance. -/
inductive OrdVar
  | edge (u w : ℕ)
  | isA (v : ℕ)
  | isB (v : ℕ)

/-- The encoding of the instance `(π, a, b)`: the successor matrix of the line and the two vertices in unary. -/
def ordEnc (π : List ℕ) (a b : ℕ) : OrdVar → Bool
  | .edge u w => decide (succ? π u = some w)
  | .isA v => decide (v = a)
  | .isB v => decide (v = b)

/-- A source of a control bit: a function of the instance bits. -/
abbrev Src := (OrdVar → Bool) → Bool

def sEdges (n : ℕ) : List (ℕ × ℕ × Src) :=
  (List.range n ×ˢ (List.range n ×ˢ List.range 2)).map
    (fun x => (lab x.1 0 x.2.2, lab x.2.1 1 x.2.2, fun e => e (.edge x.1 x.2.1)))

def sFlip (n : ℕ) : List (ℕ × ℕ × Src) :=
  (List.range n ×ˢ List.range 2).map (fun x => (lab x.1 0 x.2, lab x.1 1 x.2, fun _ => true))

def sToggle (n : ℕ) : List (ℕ × ℕ × Src) :=
  (List.range n).map (fun v => (lab v 0 0, lab v 0 1, fun e => e (.isB v)))

def sSwapV (n : ℕ) : List (ℕ × ℕ × Src) :=
  (List.range n ×ˢ (List.range 2 ×ˢ List.range 2)).map
    (fun x => (lab 0 x.2.1 x.2.2, lab x.1 x.2.1 x.2.2, if x.1 = 0 then (fun _ => false) else fun e => e (.isA x.1)))

/-- The ORD word with every control bit replaced by its source. -/
def srcOps (n : ℕ) : List (ℕ × ℕ × Src) :=
  sSwapV n ++ (List.replicate n (sEdges n ++ sFlip n ++ sToggle n)).flatten ++
    (List.replicate n (sFlip n ++ sEdges n)).flatten ++ sSwapV n

theorem wordOps_src (n : ℕ) (π : List ℕ) (a b : ℕ) :
    wordOps n π a b = (srcOps n).map fun c => (c.1, c.2.1, c.2.2 (ordEnc π a b)) := by
  have hS : opSwapV n a = (sSwapV n).map fun c => (c.1, c.2.1, c.2.2 (ordEnc π a b)) := by
    simp only [opSwapV, sSwapV, List.map_map]
    apply List.map_congr_left
    intro x _
    by_cases h : x.1 = 0 <;> simp [h, ordEnc]
  have hE : opEdges n π = (sEdges n).map fun c => (c.1, c.2.1, c.2.2 (ordEnc π a b)) := by
    simp only [opEdges, sEdges, List.map_map]; rfl
  have hF : opFlip n = (sFlip n).map fun c => (c.1, c.2.1, c.2.2 (ordEnc π a b)) := by
    simp only [opFlip, sFlip, List.map_map]; rfl
  have hT : opToggle n b = (sToggle n).map fun c => (c.1, c.2.1, c.2.2 (ordEnc π a b)) := by
    simp only [opToggle, sToggle, List.map_map]; rfl
  simp only [wordOps, srcOps, roundOps, undoOps, hS, hE, hF, hT, List.map_append, List.map_flatten,
    List.map_replicate]

/-- The sources of the control bits, one per adjacent swap of the ORD word. -/
def srcList (n : ℕ) : List Src :=
  (srcOps n).flatMap fun c => (tw (min c.1 c.2.1) (max c.1 c.2.1 - min c.1 c.2.1)).map fun _ => c.2.2

/-- **The control bits are projections of the instance bits.** -/
theorem ordBits_src (n : ℕ) (π : List ℕ) (a b : ℕ) :
    ordBits n π a b = (srcList n).map fun g => g (ordEnc π a b) := by
  rw [ordBits, wordOps_src, srcList]
  simp only [List.flatMap_map, List.map_flatMap, expand, List.map_map, Function.comp_def]

theorem srcList_length (n : ℕ) : (srcList n).length = (wordPos n).length := by
  rw [← ordBits_length n [] 0 0, ordBits_src, List.length_map]

/-- Every source is an input bit or a constant. -/
theorem srcList_thr (n : ℕ) : ∀ g ∈ srcList n, Thr 0 0 g := by
  intro g hg
  simp only [srcList, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨c, hc, -, -, rfl⟩ := hg
  have hSw : ∀ c ∈ sSwapV n, Thr 0 0 c.2.2 := by
    intro c hc
    simp only [sSwapV, List.mem_map] at hc
    obtain ⟨x, -, rfl⟩ := hc
    by_cases h : x.1 = 0
    · simp only [h, ite_true]; exact Thr.const false
    · simp only [h, ite_false]; exact Thr.var _
  have hEd : ∀ c ∈ sEdges n, Thr 0 0 c.2.2 := by
    intro c hc
    simp only [sEdges, List.mem_map] at hc
    obtain ⟨x, -, rfl⟩ := hc
    exact Thr.var _
  have hFl : ∀ c ∈ sFlip n, Thr 0 0 c.2.2 := by
    intro c hc
    simp only [sFlip, List.mem_map] at hc
    obtain ⟨x, -, rfl⟩ := hc
    exact Thr.const true
  have hTo : ∀ c ∈ sToggle n, Thr 0 0 c.2.2 := by
    intro c hc
    simp only [sToggle, List.mem_map] at hc
    obtain ⟨x, -, rfl⟩ := hc
    exact Thr.var _
  simp only [srcOps, List.mem_append, List.mem_flatten, List.mem_replicate] at hc
  rcases hc with ((hc | ⟨l, ⟨-, rfl⟩, hc⟩) | ⟨l, ⟨-, rfl⟩, hc⟩) | hc
  · exact hSw c hc
  · simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hEd c hc
    · exact hFl c hc
    · exact hTo c hc
  · simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · exact hFl c hc
    · exact hEd c hc
  · exact hSw c hc

theorem selSumN_val (x : OrdVar → Bool) : ∀ (Δ : List ℕ) (gs : List Src),
    selSumN Δ (gs.map fun g => g x) = val (Δ.zip gs) x
  | [], _ => by simp [selSumN, val]
  | _ :: _, [] => by simp [selSumN, val]
  | δ :: Δ, g :: gs => by
    simp only [List.map_cons, selSumN, List.zip_cons_cons, val_cons, selSumN_val x Δ gs]

/-! ## The step count is polynomial -/

theorem Lw_le_two_mul (K w : ℕ) (hw : 1 ≤ w) : Lw K w ≤ (2 * w) ^ (2 * K) := by
  have h1 : 2 ^ (Nat.log 2 w + 1) ≤ 2 * w := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  calc Lw K w = (2 ^ (Nat.log 2 w + 1)) ^ (2 * K) := by
        rw [Lw, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (2 * w) ^ (2 * K) := Nat.pow_le_pow_left h1 _

theorem wordPos_le (n : ℕ) (hn : 1 ≤ n) : (wordPos n).length ≤ 136 * n ^ 4 := by
  refine (wordPos_length n).trans ?_
  have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have h1 : n ^ 1 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  rw [pow_one] at h1
  calc 8 * n * (4 * n ^ 3 + 5 * n ^ 2 + 8 * n) ≤ 8 * n * (17 * n ^ 3) := Nat.mul_le_mul_left _ (by omega)
    _ = 136 * n ^ 4 := by ring

/-- The cost of one instruction as a function of `w`, `R = w²⁰L⁴` and `L`. -/
def dc (w R L : ℕ) : ℕ :=
  4 * w ^ 5 * R ^ 30 * L + 200 * (7 + 6 * R + L) ^ 2 + 7 + 2 * R + 8 * w ^ 4 * R ^ 20 * L + (R ^ 32 + R ^ 35) +
    (4 * w ^ 5 * R ^ 30 + R ^ 36) * L

theorem dc_le (P : ℕ) (hP : 1 ≤ P) : dc P P P ≤ 40000 * P ^ 37 := by
  have h : ∀ k, k ≤ 37 → P ^ k ≤ P ^ 37 := fun k hk => Nat.pow_le_pow_right hP hk
  have h2 := h 2 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h25 := h 25 (by norm_num)
  have h32 := h 32 (by norm_num)
  have h35 := h 35 (by norm_num)
  have h36 := h 36 (by norm_num)
  have h0 := h 0 (by norm_num)
  have hsq : (7 + 6 * P + P) ^ 2 ≤ 196 * P ^ 2 := by
    calc (7 + 6 * P + P) ^ 2 ≤ (14 * P) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 196 * P ^ 2 := by ring
  have e : dc P P P = 4 * P ^ 36 + 200 * (7 + 6 * P + P) ^ 2 + 7 + 2 * P ^ 1 + 8 * P ^ 25 + (P ^ 32 + P ^ 35) +
      (4 * P ^ 36 + P ^ 37) := by unfold dc; ring
  rw [e]
  simp only [pow_zero] at h0
  omega

/-- **The step count of the reduction is polynomial in `n`.** -/
theorem cost_poly (K0 w0 : ℕ) : ∃ C e : ℕ, ∀ n, 1 ≤ n →
    (wordPos n).length * draftCost K0 (w0 + 8 * n) + 2 +
      Nat.log 2 ((4 * n + 1) * ((w0 + 8 * n) ^ 20 * Lw K0 (w0 + 8 * n) ^ 4) ^ 30) ≤ C * n ^ e := by
  refine ⟨6000000 * (2 * w0 + 16) ^ ((20 + 8 * K0) * 41), (20 + 8 * K0) * 41, fun n hn => ?_⟩
  set w := w0 + 8 * n with hw
  set L := Lw K0 w with hL
  set P := (2 * w) ^ (20 + 8 * K0) with hP
  have hw1 : 1 ≤ w := by omega
  have hB : w ≤ 2 * w := by omega
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hwP : w ≤ P := by
    calc w ≤ 2 * w := hB
      _ = (2 * w) ^ 1 := (pow_one _).symm
      _ ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have hL' : L ≤ (2 * w) ^ (2 * K0) := Lw_le_two_mul K0 w hw1
  have hLP : L ≤ P := hL'.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hRP : w ^ 20 * L ^ 4 ≤ P := by
    calc w ^ 20 * L ^ 4 ≤ (2 * w) ^ 20 * ((2 * w) ^ (2 * K0)) ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hB 20) (Nat.pow_le_pow_left hL' 4)
      _ = P := by rw [hP, ← pow_mul, ← pow_add]; congr 1; ring
  set R := w ^ 20 * L ^ 4 with hR
  have hnP : n ≤ P := le_trans (by omega) hwP
  have hdc : draftCost K0 w ≤ 40000 * P ^ 37 := by
    have : draftCost K0 w = dc w R L := rfl
    rw [this]
    refine le_trans ?_ (dc_le P hP1)
    unfold dc; gcongr
  clear_value R L P
  have hlen : (wordPos n).length ≤ 136 * P ^ 4 :=
    (wordPos_le n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnP 4))
  have hlog : Nat.log 2 ((4 * n + 1) * R ^ 30) ≤ 5 * P ^ 31 := by
    refine (Nat.log_le_self _ _).trans ?_
    calc (4 * n + 1) * R ^ 30 ≤ (5 * P) * P ^ 30 := by gcongr; omega
      _ = 5 * P ^ 31 := by ring
  have h41 : ∀ k, k ≤ 41 → P ^ k ≤ P ^ 41 := fun k hk => Nat.pow_le_pow_right hP1 hk
  have htot : (wordPos n).length * draftCost K0 w + 2 + Nat.log 2 ((4 * n + 1) * R ^ 30) ≤ 6000000 * P ^ 41 := by
    have h1 : (wordPos n).length * draftCost K0 w ≤ 5440000 * P ^ 41 := by
      calc (wordPos n).length * draftCost K0 w ≤ (136 * P ^ 4) * (40000 * P ^ 37) := Nat.mul_le_mul hlen hdc
        _ = 5440000 * P ^ 41 := by ring
    have h2 := h41 31 (by norm_num)
    have h3 := h41 0 (by norm_num)
    simp only [pow_zero] at h3
    omega
  refine htot.trans ?_
  have hPn : P ≤ (2 * w0 + 16) ^ (20 + 8 * K0) * n ^ (20 + 8 * K0) := by
    rw [hP, ← mul_pow]
    apply Nat.pow_le_pow_left
    rw [hw]
    nlinarith
  calc 6000000 * P ^ 41 ≤ 6000000 * ((2 * w0 + 16) ^ (20 + 8 * K0) * n ^ (20 + 8 * K0)) ^ 41 := by gcongr
    _ = 6000000 * (2 * w0 + 16) ^ ((20 + 8 * K0) * 41) * n ^ ((20 + 8 * K0) * 41) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc]

theorem selectSize_le (m n : ℕ) (hn : 1 ≤ n) (hm : m ≤ 136 * n ^ 4) : selectSize m ≤ 70000 * n ^ 4 := by
  have : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  unfold selectSize; omega

/-! ## The theorem -/

/-- **ORD reduces to Collatz prediction by constant-depth threshold circuits of polynomial size.**  There are
constants `C`, `e` such that for every `n ≥ 1` there are `N ≤ C n^e` Boolean functions `out 0, …, out (N − 1)` of the
instance bits, each computed by a circuit of linear threshold gates of depth at most `6` with at most `C n^e` gates,
such that for every line `π` through the vertices `0, …, n − 1` and all `a`, `b` on it, the number `x` with binary
digits `out j (ordEnc π a b)` has exactly `N` binary digits and `F(x) = T^N(x) mod 2` is `1` if `a` precedes `b` and
`0` otherwise. -/
theorem collatz_ord_tc0 :
    ∃ C e : ℕ, ∀ n, 1 ≤ n → ∃ (N : ℕ) (out : ℕ → (OrdVar → Bool) → Bool), N ≤ C * n ^ e ∧
      (∀ j, Thr 6 (C * n ^ e) (out j)) ∧
      ∀ (π : List ℕ), π.Nodup → π.length = n → (∀ v ∈ π, v < n) → ∀ a b, a ∈ π → b ∈ π →
        bitlength (ofBits (fun j => out j (ordEnc π a b)) N) = N ∧
          F (ofBits (fun j => out j (ordEnc π a b)) N) = if precedes π a b then 1 else 0 := by
  obtain ⟨K0, w0, hred⟩ := ord_integer
  obtain ⟨C1, e1, hpoly⟩ := cost_poly K0 w0
  refine ⟨C1 + 70007, e1 + 4, fun n hn => ?_⟩
  obtain ⟨t, A, Δ, hlen, ht, hmain⟩ := hred n hn
  have hn1 : n ^ e1 ≤ n ^ (e1 + 4) := Nat.pow_le_pow_right hn (by omega)
  have hn4 : n ^ 4 ≤ n ^ (e1 + 4) := Nat.pow_le_pow_right hn (by omega)
  have hn0 : 1 ≤ n ^ (e1 + 4) := Nat.one_le_pow _ _ hn
  have htn : t ≤ C1 * n ^ e1 := ht.trans (hpoly n hn)
  have hC1 : C1 * n ^ e1 ≤ C1 * n ^ (e1 + 4) := Nat.mul_le_mul_left _ hn1
  set ts := Δ.zip (srcList n) with hts
  have h0 : ∀ t ∈ ts, Thr 0 0 t.2 := by
    intro t ht
    exact srcList_thr n t.2 (List.of_mem_zip (show (t.1, t.2) ∈ Δ.zip (srcList n) from ht)).2
  have htl : ts.length ≤ 136 * n ^ 4 := by
    rw [hts, List.length_zip, hlen, srcList_length, Nat.min_self]
    exact wordPos_le n hn
  obtain ⟨out, hout, hsel⟩ := Thr.select ts h0 A (t + 6)
  refine ⟨t + 7, out, ?_, fun j => ?_, ?_⟩
  · rw [Nat.add_mul]; omega
  · refine Thr.mono (hout j) le_rfl ?_
    have := selectSize_le ts.length n hn htl
    rw [Nat.add_mul]; omega
  · intro π hnd hl hπ a b ha hb
    obtain ⟨hex, hall⟩ := hmain π hnd hl hπ a b ha hb
    have hv : selSumN Δ (ordBits n π a b) = val ts (ordEnc π a b) := by
      rw [ordBits_src, selSumN_val]
    rw [hv] at hex hall
    obtain ⟨i, hi1, hi2, hi3⟩ := hsel (ordEnc π a b) hex
    rw [hi3]
    exact ⟨bitlength_eq hi1 hi2, hall i hi1 hi2⟩

end Collatz.Adic
