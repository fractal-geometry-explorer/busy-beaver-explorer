import Lmode

/-!
# Counted chains of sends into the block (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

The block lemmas of `Block.lean`, `Cleanup.lean` and `Endc.lean` as chains `Sends` with the exact number of sends:
`asends` (x A-sends add x), `one_stepN` and **`cleanupN`** (the clean-up with its exact number of E-sends `cnt`),
`travelN` (the pair `2 1` crosses `K` zero digits in `K` E-sends).  Kernel only.
-/

namespace H154101

open TM

theorem Sends.rep_E {j k : Nat} {a b c : Tape} (h1 : Sends (List.replicate j .E) a b)
    (h2 : Sends (List.replicate k .E) b c) : Sends (List.replicate (j + k) .E) a c := by
  rw [← List.replicate_append_replicate]; exact h1.append h2

theorem Sends.rep_split {s : St} {j k : Nat} {a c : Tape} (h : Sends (List.replicate (j + k) s) a c) :
    ∃ b, Sends (List.replicate j s) a b ∧ Sends (List.replicate k s) b c := by
  rw [← List.replicate_append_replicate] at h; exact Sends.split h

/-- `x` A-sends add `x` to the number. -/
theorem asends (n : Nat) (R : Tape) : ∀ x v, v + x < 3 ^ n →
    Sends (List.replicate x .A) (blk (num n v) R) (blk (num n (v + x)) R)
  | 0, v, _ => .nil _
  | x + 1, v, h => by
    refine .cons (fun L => ?_) (by rw [show v + (x + 1) = (v + 1) + x by omega]; exact asends n R x (v + 1) (by omega))
    obtain ⟨k, q, hq, h1⟩ := asend n v L R (by omega)
    exact ⟨k, q, hq, h1⟩

/-- E-sends that one digit of the clean-up takes: 0, 2 (through h) or 1. -/
def dc (u : Nat) : Nat := if u % 3 = 0 then 0 else if u % 3 = 1 then 2 else 1

theorem one_stepN (a n u K : Nat) (R : Tape) (hn : 2 ≤ n) (hu : u < 3 ^ n) :
    Sends (List.replicate (dc u) .E) (B a n u (K + 1) R) (B (a + 1) n (T3 u) K R) := by
  have hp : 3 ^ n = 3 * 3 ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h9 : 3 ≤ 3 ^ (n - 1) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ex : B a n u (K + 1) R = rep a zw (app (wd (u % 3)) (blk (num n (u / 3)) (rep K zw R))) := by
    simp only [B, rep_succ]; rw [blk_num_ext n u _ hu, num_succ, blk_cons]
  have hb : u / 3 + 4 < 3 ^ n := by omega
  rw [ex]
  rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h0 | h0 | h0
  · have : T3 u = u / 3 := by simp [T3, h0]
    have hd : dc u = 0 := by simp [dc, h0]
    rw [this, hd, h0]
    have e : rep a zw (app (wd 0) (blk (num n (u / 3)) (rep K zw R))) = B (a + 1) n (u / 3) K R := by
      simp only [B]; rw [← rep_app_comm]; rfl
    rw [e]; exact .nil _
  · have : T3 u = u / 3 := by simp [T3, h0]
    have hd : dc u = 2 := by simp [dc, h0]
    rw [this, hd, h0]
    have s1 : RB .E (rep a zw (app (wd 1) (blk (num n (u / 3)) (rep K zw R))))
        (rep a zw (app hw (blk (num n (u / 3)) (rep K zw R)))) := by
      intro L
      have h := esend a n (u / 3) .one L (rep K zw R) hb
      simpa [low, lowAfter, gain] using h
    have s2 : RB .E (rep a zw (app hw (blk (num n (u / 3)) (rep K zw R)))) (B (a + 1) n (u / 3) K R) := by
      intro L
      have h := esend a n (u / 3) .half L (rep K zw R) hb
      have e : rep a zw (app zw (blk (num n (u / 3)) (rep K zw R))) = B (a + 1) n (u / 3) K R := by
        simp only [B]; rw [← rep_app_comm]
      simp only [low, lowAfter, gain, Nat.add_zero] at h
      rw [e] at h; exact h
    exact .cons s1 (.cons s2 (.nil _))
  · have : T3 u = u / 3 + 4 := by simp [T3, h0]
    have hd : dc u = 1 := by simp [dc, h0]
    rw [this, hd, h0]
    have s1 : RB .E (rep a zw (app (wd 2) (blk (num n (u / 3)) (rep K zw R)))) (B (a + 1) n (u / 3 + 4) K R) := by
      intro L
      have h := esend a n (u / 3) .two L (rep K zw R) hb
      have e : rep a zw (app zw (blk (num n (u / 3 + 4)) (rep K zw R))) = B (a + 1) n (u / 3 + 4) K R := by
        simp only [B]; rw [← rep_app_comm]
      simp only [low, lowAfter, gain] at h
      rw [e] at h; exact h
    exact .cons s1 (.nil _)

/-- The number of E-sends of the clean-up of `u` (with `fuel` more than the number of steps). -/
def cnt : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, u => if u = 0 ∨ u = 5 then 0 else dc u + cnt f (T3 u)

/-- The number of digits the clean-up takes off before it stops (at 0 or at the pair `2 1`). -/
def stp : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, u => if u = 0 ∨ u = 5 then 0 else 1 + stp f (T3 u)

/-- Where the clean-up stops: 0 (clean) or 5 (the pair). -/
def fate : Nat → Nat → Nat
  | 0, u => u
  | f + 1, u => if u = 0 ∨ u = 5 then u else fate f (T3 u)

/-- **The clean-up, counted.** With fuel above the rank, `cnt` E-sends take the block either to all zeros (`fate` 0)
or to the pair `2 1` after `stp` more zero digits (`fate` 5). -/
theorem cleanupN : ∀ (f u a n K : Nat) (R : Tape), rk u < f → 2 ≤ n → u < 3 ^ n → rk u ≤ K →
    (fate f u = 0 ∧ Sends (List.replicate (cnt f u) .E) (B a n u K R) (rep (a + n + K) zw R)) ∨
    (fate f u = 5 ∧ stp f u ≤ K ∧
      Sends (List.replicate (cnt f u) .E) (B a n u K R) (P (a + stp f u) (n - 2 + (K - stp f u)) R))
  | 0, _, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, u, a, n, K, R, hf, hn, hu, hK => by
    by_cases h0 : u = 0
    · subst h0
      left
      refine ⟨by simp [fate], ?_⟩
      have e1 : cnt (f + 1) 0 = 0 := by simp [cnt]
      have : B a n 0 K R = rep (a + n + K) zw R := by
        simp only [B, blk_num_zero]; rw [rep_add, rep_add]
      rw [e1, this]; exact .nil _
    by_cases h5 : u = 5
    · subst h5
      right
      refine ⟨by simp [fate], by simp [stp], ?_⟩
      have e1 : cnt (f + 1) 5 = 0 := by simp [cnt]
      have e2 : stp (f + 1) 5 = 0 := by simp [stp]
      rw [e1, e2]
      have : B a n 5 K R = P (a + 0) (n - 2 + (K - 0)) R := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have e5 : (5 : Nat) / 3 / 3 = 0 := rfl
        simp only [B, P, num_succ, blk_cons, e5, blk_num_zero, Nat.add_sub_cancel, Nat.add_zero, Nat.sub_zero]
        rw [rep_add]
      rw [this]; exact .nil _
    have hr := rk_lt u h0 h5
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have hs := one_stepN a n u K' R hn hu
    have hT : T3 u < 3 ^ n := (one_step a n u K' R hn hu).2
    have ec : cnt (f + 1) u = dc u + cnt f (T3 u) := by simp [cnt, h0, h5]
    have es : stp (f + 1) u = 1 + stp f (T3 u) := by simp [stp, h0, h5]
    have ef : fate (f + 1) u = fate f (T3 u) := by simp [fate, h0, h5]
    rw [ec, es, ef]
    rcases cleanupN f (T3 u) (a + 1) n K' R (by omega) hn hT (by omega) with ⟨hf0, h⟩ | ⟨hf5, hk, h⟩
    · left
      refine ⟨hf0, ?_⟩
      have e : a + 1 + n + K' = a + n + (K' + 1) := by omega
      rw [← e]; exact hs.rep_E h
    · right
      refine ⟨hf5, by omega, ?_⟩
      have e1 : a + 1 + stp f (T3 u) = a + (1 + stp f (T3 u)) := by omega
      have e2 : n - 2 + (K' - stp f (T3 u)) = n - 2 + (K' + 1 - (1 + stp f (T3 u))) := by omega
      rw [← e1, ← e2]; exact hs.rep_E h

/-- The pair `2 1` crosses `K` zero digits in `K` E-sends. -/
theorem travelN (R : Tape) : ∀ K a, Sends (List.replicate K .E) (P a K R) (P (a + K) 0 R)
  | 0, a => .nil _
  | K + 1, a => by
    have h := travelN R K (a + 1)
    rw [show a + 1 + K = a + (K + 1) by omega] at h
    exact .cons (travel a K R) h

end H154101
