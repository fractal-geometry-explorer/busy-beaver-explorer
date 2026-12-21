import CollatzLHard.Program
import CollatzLHard.Steer

/-!
# The additive terms `B_t` (Step 1 of Proposition 1)

`HistB x β`: the list comes from one history whose additive terms `B_i = G_i / 2^t` are all at most `β`.

* `histB_chunk`: any chunk of `k` steps: `β' + 1 ≤ (3/2)^k (β + 1)`; `histB_run` for a whole program.
* `histB_permitted`: a steering chunk (count bounds `u ≤ 0.6 L`, `L ≥ 25`) halves the bound up to `(3/2)^L`:
  `β' = β/2 + (3/2)^L`.  (The draft's multiplier is `(3^0.6/2)^L`; `1/2` is all that is needed.)
* `histB_hold`: `N` steering chunks give `β/2^N + 2 (3/2)^L`, so a long hold forgets the history.
* `histB_pair`: two records of the list with exponents `a`, `a + d` satisfy `Y = 3^d X + c`, `c ∈ ℤ`,
  `|c| ≤ (1 + 3^d) β`.
-/

namespace Collatz.Adic

open Finset

def HistB {m : ℕ} (x : Fin m → Rec) (β : ℝ) : Prop :=
  ∃ t : ℕ, ∃ G : Fin m → ℕ, Hist x t G ∧ ∀ i, (G i : ℝ) / 2 ^ t ≤ β

/-- Run a program on every record. -/
noncomputable def runList (P : List Chunk) {m : ℕ} (x : Fin m → Rec) : Fin m → Rec := fun i => runRec P (x i)

theorem runList_cons (ch : Chunk) (P : List Chunk) {m : ℕ} (x : Fin m → Rec) :
    runList (ch :: P) x = runList P (chunkList ch.1 ch.2.1 ch.2.2 x) := rfl

theorem runList_append (P Q : List Chunk) {m : ℕ} (x : Fin m → Rec) :
    runList (P ++ Q) x = runList Q (runList P x) := by
  funext i; simp [runList, runRec_append]

theorem histB_mono {m : ℕ} {x : Fin m → Rec} {β β' : ℝ} (h : HistB x β) (hb : β ≤ β') : HistB x β' := by
  obtain ⟨t, G, hH, hG⟩ := h; exact ⟨t, G, hH, fun i => (hG i).trans hb⟩

theorem histB_init {m : ℕ} (α : Fin m → ℤ) : HistB (fun i => ((0 : Z2), α i)) 0 :=
  ⟨0, fun _ => 0, hist_init α, fun i => by simp⟩

theorem histB_nonneg {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (hm : 0 < m) : 0 ≤ β := by
  obtain ⟨t, G, _, hG⟩ := h
  exact le_trans (by positivity) (hG ⟨0, hm⟩)

/-- The per-chunk bound behind both cases. -/
theorem histB_chunk_aux {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (k : ℕ) (s : ℤ) (r : Z2) (θ : ℝ)
    (hθ : ∀ i, (3 : ℝ) ^ un k ((x i).1 + p3 (x i).2 * r) / 2 ^ k ≤ θ) (_hβ : 0 ≤ β) :
    HistB (chunkList k s r x) (θ * β + (3 / 2) ^ k - 1) := by
  obtain ⟨t, G, hH, hG⟩ := h
  obtain ⟨G', hH', hb⟩ := hist_chunk hH k s r
  refine ⟨t + k, G', hH', fun i => ?_⟩
  have h1 := hb i
  set u := un k ((x i).1 + p3 (x i).2 * r)
  have h1' : (G' i : ℝ) + 2 ^ t * 2 ^ k ≤ 3 ^ u * G i + 2 ^ t * 3 ^ k := by exact_mod_cast h1
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have e : (G' i : ℝ) / 2 ^ (t + k) ≤ 3 ^ u / 2 ^ k * (G i / 2 ^ t) + (3 / 2) ^ k - 1 := by
    rw [pow_add, div_pow]
    rw [div_le_iff₀ (by positivity)]
    have : (3 : ℝ) ^ u / 2 ^ k * (G i / 2 ^ t) * (2 ^ t * 2 ^ k) = 3 ^ u * G i := by field_simp
    have h2 : ((3 : ℝ) ^ k / 2 ^ k - 1) * (2 ^ t * 2 ^ k) = 2 ^ t * 3 ^ k - 2 ^ t * 2 ^ k := by field_simp
    nlinarith
  have hθi := hθ i
  have hG0 : (0 : ℝ) ≤ G i / 2 ^ t := by positivity
  calc (G' i : ℝ) / 2 ^ (t + k) ≤ 3 ^ u / 2 ^ k * (G i / 2 ^ t) + (3 / 2) ^ k - 1 := e
    _ ≤ θ * β + (3 / 2) ^ k - 1 := by
        have := mul_le_mul hθi (hG i) hG0 (le_trans (by positivity) hθi)
        linarith

/-- Any chunk: `β' + 1 ≤ (3/2)^k (β + 1)`. -/
theorem histB_chunk {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (hβ : 0 ≤ β) (k : ℕ) (s : ℤ) (r : Z2) :
    HistB (chunkList k s r x) ((3 / 2) ^ k * (β + 1) - 1) := by
  have := histB_chunk_aux h k s r ((3 / 2) ^ k) (fun i => by
    rw [div_pow]
    gcongr
    · norm_num
    · exact un_le k _) hβ
  exact histB_mono this (by ring_nf; rfl)

theorem histB_run : ∀ (P : List Chunk) {m : ℕ} {x : Fin m → Rec} {β : ℝ}, HistB x β → 0 ≤ β →
    HistB (runList P x) ((3 / 2) ^ len P * (β + 1) - 1) := by
  intro P
  induction P with
  | nil =>
    intro m x β h _
    have e : runList [] x = x := rfl
    rw [e]; simpa [len] using h
  | cons ch P ih =>
    intro m x β h hβ
    rw [runList_cons, len_cons]
    have h1 := histB_chunk h hβ ch.1 ch.2.1 ch.2.2
    have hβ1 : 0 ≤ (3 / 2 : ℝ) ^ ch.1 * (β + 1) - 1 := by
      have : (1 : ℝ) ≤ (3 / 2) ^ ch.1 := one_le_pow₀ (by norm_num)
      nlinarith
    have := ih h1 hβ1
    refine histB_mono this (le_of_eq ?_)
    rw [pow_add]; ring

theorem thirtytwo_le (L : ℕ) (hL : 25 ≤ L) : 32 * 27 ^ L ≤ 32 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L _ ih =>
    calc 32 * 27 ^ (L + 1) = 27 * (32 * 27 ^ L) := by ring
      _ ≤ 27 * 32 ^ L := Nat.mul_le_mul_left _ ih
      _ ≤ 32 * 32 ^ L := Nat.mul_le_mul_right _ (by norm_num)
      _ = 32 ^ (L + 1) := by ring

theorem two_mul_three_pow_le {L u : ℕ} (hL : 25 ≤ L) (hu : 5 * u ≤ 3 * L) : 2 * 3 ^ u ≤ 2 ^ L := by
  have h1 : (2 * 3 ^ u) ^ 5 ≤ (2 ^ L) ^ 5 := by
    calc (2 * 3 ^ u) ^ 5 = 32 * 3 ^ (5 * u) := by ring
      _ ≤ 32 * 3 ^ (3 * L) := by gcongr
      _ = 32 * 27 ^ L := by rw [pow_mul]; norm_num
      _ ≤ 32 ^ L := thirtytwo_le L hL
      _ = (2 ^ L) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1

/-- A steering chunk halves the bound up to `(3/2)^L`. -/
theorem histB_permitted {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (hβ : 0 ≤ β) {L : ℕ} (hL : 25 ≤ L)
    (s : ℤ) (r : Z2) (hP : PermittedA (fun i => (x i).1) (fun i => (x i).2) L r) :
    HistB (chunkList L s r x) (β / 2 + (3 / 2) ^ L) := by
  have := histB_chunk_aux h L s r (1 / 2) (fun i => by
    obtain ⟨_, h2⟩ := hP i
    have hu : 5 * un L ((x i).1 + p3 (x i).2 * r) ≤ 3 * L := by
      have : (5 : ℝ) * un L ((x i).1 + p3 (x i).2 * r) ≤ 3 * L := by linarith
      exact_mod_cast this
    have h3 := two_mul_three_pow_le hL hu
    have h3' : (2 : ℝ) * 3 ^ un L ((x i).1 + p3 (x i).2 * r) ≤ 2 ^ L := by exact_mod_cast h3
    rw [div_le_iff₀ (by positivity)]; linarith) hβ
  exact histB_mono this (by linarith)

/-- **The hold.**  `N` steering chunks: `β/2^N + 2 (3/2)^L`. -/
theorem histB_hold {L : ℕ} (hL : 25 ≤ L) {m : ℕ} (x : ℕ → (Fin m → Rec)) (N : ℕ)
    (hstep : ∀ n < N, ∃ r : Z2, PermittedA (fun i => (x n i).1) (fun i => (x n i).2) L r ∧
      x (n + 1) = chunkList L ((L / 2 : ℕ) : ℤ) r (x n))
    {β : ℝ} (h0 : HistB (x 0) β) (hβ : 0 ≤ β) :
    HistB (x N) (β / 2 ^ N + 2 * (3 / 2) ^ L) := by
  induction N with
  | zero => exact histB_mono h0 (by simp; positivity)
  | succ N ih =>
    have hN := ih (fun n hn => hstep n (by omega))
    obtain ⟨r, hr, hx⟩ := hstep N (by omega)
    have hb0 : 0 ≤ β / 2 ^ N + 2 * (3 / 2 : ℝ) ^ L := by positivity
    have := histB_permitted hN hb0 hL ((L / 2 : ℕ) : ℤ) r hr
    rw [hx]
    refine histB_mono this (le_of_eq ?_)
    rw [pow_succ]; field_simp; ring

/-- Relation (5) with the size bound `|c| ≤ (1 + 3^d) β`. -/
theorem histB_pair {m : ℕ} {x : Fin m → Rec} {β : ℝ} (h : HistB x β) (i j : Fin m) (d : ℕ)
    (hd : (x j).2 = (x i).2 + d) :
    ∃ c : ℤ, (x j).1 = 3 ^ d * (x i).1 + c ∧ |(c : ℝ)| ≤ β + 3 ^ d * β := by
  obtain ⟨t, G, hH, hG⟩ := h
  obtain ⟨c, hc, h2⟩ := hist_pair hH i j d hd
  refine ⟨c, hc, (abs_pair_le h2).trans ?_⟩
  have := hG i; have := hG j
  have h3 : (0 : ℝ) ≤ 3 ^ d := by positivity
  nlinarith

end Collatz.Adic
