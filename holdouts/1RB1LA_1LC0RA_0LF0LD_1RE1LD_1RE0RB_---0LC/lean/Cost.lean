import Halving

/-!
# 1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC: step counts on the halving map

`nxtC` is the halving map `nxt` of `Halving.lean` with the number of machine steps of each case: the exact step
count of the rule of `RulesH.lean` the case uses, and 0 for the cases handed to the block map (never met from blank
tape).  `nxtC_sound`: each value is a run of at least that many steps.  `J` does all halving rounds of one block at
once: `rounds` sums the rounds, `4M + 5` steps for a round from a block of `M` ones.

`runC` follows `J` and adds up the counts; `runs_of_reachesT` turns the total into a run of the machine from blank
tape without a halt (the start frame `hv [] 0 0 [1]` is reached after 10 steps, `start10`).
-/

namespace H40644

open TM

namespace Halving

def fbC (f : Fr) : Option (Fr × Nat) := (fb f).map (·, 0)

/-- `nxt0` with step counts. -/
def nxt0C (L : List Nat) (a : Nat) : List Nat → Option (Fr × Nat)
  | [1] => some (.hv (tl L) (hd L) (a + 2) [1], a + 11)
  | [2] => some (.hv L (a + 4) 0 [1], 16)
  | [q + 3] => some (.hv L (a + 4) (q + 1) [1], 4 * q + 20)
  | 1 :: 0 :: T => some (.hv (tl L) (hd L) (a + 2) (1 :: T), a + 11)
  | (q + 2) :: 0 :: T => some (.sw ((q + 2) :: (a + 4) :: L) T, 3 * q + 12)
  | (q + 2) :: (z + 1) :: 0 :: T => some (.sw ((z + 3) :: q :: (a + 4) :: L) T, 3 * q + 3 * z + 14)
  | [q + 2, 1] => some (.hv ((a + 4) :: L) q 1 [1], 3 * q + 19)
  | [q + 2, z + 2] => some (.hv ((a + 4) :: L) q (z + 2) [1], 3 * q + 4 * z + 23)
  | R => fbC (.hv L a 0 R)

/-- `nxtS` with step counts. -/
def nxtSC (A : List Nat) : List Nat → Option (Fr × Nat)
  | [1] => some (.hv (tl A) (hd A) 0 [1], 11)
  | [y + 2] => some (.hv (tl A) (hd A) (y + 1) [1], 4 * y + 15)
  | (y + 1) :: 0 :: T => some (.sw ((y + 2) :: A) T, 3 * y + 7)
  | T => fbC (.sw A T)

/-- `nxt` with step counts. -/
def nxtC : Fr → Option (Fr × Nat)
  | .hv L a (m + 2) R => some (.hv L (a + 1) m ((hd R + 1) :: tl R), 4 * m + 13)
  | .hv L (a + 1) 1 R => some (.hv (tl L) (hd L) a (1 :: 0 :: R), a + 6)
  | .hv L 0 1 R => if hd L = 0 then none else fbC (.hv L 0 1 R)
  | .hv L a 0 R => nxt0C L a R
  | .sw A T => nxtSC A T
  | .bk p => ((next p).map Fr.bk).map (·, 0)

theorem fbC_sound (f f' : Fr) (c : Nat) (h : fbC f = some (f', c)) : ∃ n, c ≤ n ∧ steps n f.cfg = some f'.cfg := by
  unfold fbC at h
  cases hn : fb f with
  | none => rw [hn] at h; cases h
  | some g =>
    rw [hn] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨n, _, hs⟩ := fb_sound _ _ hn
    exact ⟨n, Nat.zero_le _, hs⟩

theorem nxt0C_sound (L : List Nat) (a : Nat) (R : List Nat) (f' : Fr) (c : Nat) (h : nxt0C L a R = some (f', c)) :
    ∃ n, c ≤ n ∧ steps n (Fr.hv L a 0 R).cfg = some f'.cfg := by
  unfold nxt0C at h
  split at h
  · cases h
    have h := h_end_1 a (hd L) (blk (tl L))
    nf; rw [blk_ht L]; nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    have h := h_end_2 a (blk L)
    nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    rename_i q
    have h := h_end_s a q (blk L)
    nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    rename_i T
    have h := h_join a (hd L) (blk (tl L)) (blk T)
    nf; rw [blk_ht L]; nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    rename_i q T
    have h := h_sweep0 a q (blk L) (blk T)
    nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    rename_i q z T
    have h := h_sweep0_pair a q z (blk L) (blk T)
    nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    rename_i q
    have h := h_pair_end1 a q (blk L)
    nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    rename_i q z
    have h := h_pair_end a q z (blk L)
    nf; nf_at h; exact ⟨_, by omega, h⟩
  · exact fbC_sound _ _ _ h

theorem nxtSC_sound (A T : List Nat) (f' : Fr) (c : Nat) (h : nxtSC A T = some (f', c)) :
    ∃ n, c ≤ n ∧ steps n (Fr.sw A T).cfg = some f'.cfg := by
  unfold nxtSC at h
  split at h
  · cases h
    have h := h_rec_1 (hd A) (blk (tl A))
    nf; rw [blk_ht A]; nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    rename_i y
    have h := h_rec_s (hd A) y (blk (tl A))
    nf; rw [blk_ht A]; nf; nf_at h; exact ⟨_, by omega, h⟩
  · cases h
    rename_i y T
    have h := h_sweep1 y (blk A) (blk T)
    nf; nf_at h; exact ⟨_, by omega, h⟩
  · exact fbC_sound _ _ _ h

/-- Every value of `nxtC` is a run of at least the given number of steps. -/
theorem nxtC_sound : ∀ (f f' : Fr) (c : Nat), nxtC f = some (f', c) → ∃ n, c ≤ n ∧ steps n f.cfg = some f'.cfg
  | .hv L a (m + 2) R, f', c, h => by
    simp only [nxtC, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    cases m with
    | zero =>
      have h := h_round_z a (blk L) (rep (hd R) [true] (cons false (blk (tl R))))
      nf; rw [blk_ht R]; nf; nf_at h; exact ⟨_, by omega, h⟩
    | succ m =>
      have h := h_round_s a m (blk L) (rep (hd R) [true] (cons false (blk (tl R))))
      nf; rw [blk_ht R]; nf; nf_at h; exact ⟨_, by omega, h⟩
  | .hv L (a + 1) 1 R, f', c, h => by
    simp only [nxtC, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    cases a with
    | zero =>
      have h := h_odd_1 (hd L) (blk (tl L)) (blk R)
      nf; rw [blk_ht L]; nf; nf_at h; exact ⟨_, by omega, h⟩
    | succ a =>
      have h := h_odd_s a (hd L) (blk (tl L)) (blk R)
      nf; rw [blk_ht L]; nf; nf_at h; exact ⟨_, by omega, h⟩
  | .hv L 0 1 R, f', c, h => by
    simp only [nxtC] at h
    split at h
    · cases h
    · exact fbC_sound _ _ _ h
  | .hv L a 0 R, f', c, h => nxt0C_sound L a R f' c h
  | .sw A T, f', c, h => nxtSC_sound A T f' c h
  | .bk p, f', c, h => by
    simp only [nxtC] at h
    cases hn : next p with
    | none => rw [hn] at h; cases h
    | some p' =>
      rw [hn] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, _, hs⟩ := next_sound _ _ hn
      exact ⟨n, Nat.zero_le _, hs⟩

/-- Steps of `k + 1` halving rounds down to a block of `m` ones: `4M + 5` for a round from `M` ones. -/
def RT (k m : Nat) : Nat := 4 * (k + 1) * m + 4 * (k + 1) * (k + 2) + 5 * (k + 1)

/-- `k + 1` halving rounds in one go. -/
theorem rounds : ∀ (k m : Nat) (L : List Nat) (a : Nat) (R : List Nat), ∃ n, RT k m ≤ n ∧
    steps n (Fr.hv L a (m + 2 * (k + 1)) R).cfg = some (Fr.hv L (a + (k + 1)) m ((hd R + (k + 1)) :: tl R)).cfg
  | 0, m, L, a, R => by
    obtain ⟨n, hn, h⟩ := nxtC_sound (.hv L a (m + 2) R) _ _ rfl
    exact ⟨n, by simp only [RT]; omega, h⟩
  | k + 1, m, L, a, R => by
    have e : m + 2 * (k + 1 + 1) = (m + 2 * (k + 1)) + 2 := by omega
    obtain ⟨n1, hn1, h1⟩ := nxtC_sound (.hv L a (m + 2 * (k + 1 + 1)) R) _ _ (by rw [e]; rfl)
    obtain ⟨n2, hn2, h2⟩ := rounds k m L (a + 1) ((hd R + 1) :: tl R)
    have e2 : a + 1 + (k + 1) = a + (k + 1 + 1) := by omega
    have e3 : hd ((hd R + 1) :: tl R) + (k + 1) = hd R + (k + 1 + 1) := by simp only [hd]; omega
    simp only [e2, e3] at h2
    refine ⟨n1 + n2, ?_, steps_seq trans h1 h2⟩
    simp only [RT] at hn2 ⊢
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hn2 ⊢
    omega

/-- The map with all halving rounds of one block in one step. -/
def J (f : Fr) : Option (Fr × Nat) :=
  match f with
  | .hv L a (m + 2) R => some (.hv L (a + (m / 2 + 1)) (m % 2) ((hd R + (m / 2 + 1)) :: tl R), RT (m / 2) (m % 2))
  | _ => nxtC f

theorem J_sound (f f' : Fr) (c : Nat) (h : J f = some (f', c)) : ∃ n, c ≤ n ∧ steps n f.cfg = some f'.cfg := by
  unfold J at h
  split at h
  · rename_i L a m R
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have e : m.succ.succ = m % 2 + 2 * (m / 2 + 1) := by omega
    rw [e]
    exact rounds (m / 2) (m % 2) L a R
  · exact nxtC_sound _ _ _ h

/-- `k` steps of `J` from `x`, adding up the counts to `T`. -/
def runC : Nat → Fr → Nat → Option (Fr × Nat)
  | 0, x, T => some (x, T)
  | k + 1, x, T => match J x with
    | none => none
    | some (y, c) => runC k y (T + c)

theorem runC_sound : ∀ k x T x' T', runC k x T = some (x', T') → ∃ n, T' ≤ T + n ∧ steps n x.cfg = some x'.cfg
  | 0, x, T, x', T', h => by
    simp only [runC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨0, by omega, rfl⟩
  | k + 1, x, T, x', T', h => by
    simp only [runC] at h
    cases hx : J x with
    | none => rw [hx] at h; cases h
    | some yc =>
      obtain ⟨y, c⟩ := yc
      rw [hx] at h
      obtain ⟨n1, hn1, h1⟩ := J_sound x y c hx
      obtain ⟨n2, hn2, h2⟩ := runC_sound k y _ x' T' h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

/-- `runC k` from `hv [] 0 0 [1]` (blank tape after 10 steps) is defined and totals at least `T`. -/
def reachesT (k T : Nat) : Bool :=
  match runC k (.hv [] 0 0 [1]) 0 with
  | some (_, T') => decide (T ≤ T')
  | none => false

theorem runs_of_reachesT {k T : Nat} (h : reachesT k T = true) : ∀ s, s ≤ T → ∃ c, steps s init = some c := by
  unfold reachesT at h
  split at h
  · next x T' hr =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨n, hn, hs⟩ := runC_sound k _ 0 x T' hr
    intro s hs'
    have h2 := steps_seq trans start10 hs
    obtain ⟨d, e⟩ : ∃ d, 10 + n = s + d := ⟨10 + n - s, by omega⟩
    rw [e] at h2
    exact steps_le trans h2
  · cases h

/-- Check: 10^5 steps of `J` already pass 10^12 machine steps. -/
theorem no_halt_native : ∀ s, s ≤ 10 ^ 12 → ∃ c, steps s init = some c :=
  runs_of_reachesT (k := 100000) (by native_decide)

end Halving

end H40644
