import Shift

/-! # Every stop behind the last doubling block, for every length

After a round's last doubling block (`1010` or `0010`, which send an even count `c` on), the cascade crosses blocks
`0 a 0` (`000`, or `010` when the token ahead of it was `100`/`1010` and `0` was left over: `Shift.lean`). Each
passes `⌊n / 2⌋` of its `n` visits on (`Blk.z0`, `z1`, `w0`, `w2`), and the cascade stops on the first block that
gets one visit (`Blk.z0 0`, clean, or `Blk.w1`, the dirty stop `010 → 110`).

`chain_stop`: with `2 ^ j ≤ c < 2 ^ (j + 1)` visits the cascade crosses `j` such blocks and stops on the next one;
block `i` is left `100` exactly when `c / 2 ^ i` is odd. `zout_zero_iff`: all `j` blocks are left `000` exactly
when `c = 2 ^ j`, and that is when the next round cannot meet `011` at a dirty stop (`fin_r0`, `dirty_next`: the
halt at `F − 1` needs the last token other than `000` before the stop to be `100`). So the README's count condition
("a dirty stop is dangerous exactly when the count sent by the last doubling block is not a power of 2") is now a
theorem about the cascade, for every number of blocks; `k = j + 1 = 2` is always safe because `c` is even. -/

namespace H173741

open TM

/-- The cells of a chain of blocks `0 a 0`. -/
def zc : List Bool → List Bool
  | [] => []
  | a :: as => false :: a :: false :: zc as

/-- What `n` visits leave in the chain: block `i` is `100` when `n / 2 ^ i` is odd, else `000`. -/
def zout : Nat → List Bool → List Bool
  | _, [] => []
  | n, _ :: as => (n % 2 == 1) :: false :: false :: zout (n / 2) as

theorem app_app (v w : List Bool) (X : Tape) : app (v ++ w) X = app v (app w X) := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [app, ih]

/-- One block `0 a 0` with `n ≥ 2` visits passes `⌊n / 2⌋` on. -/
theorem blk_chain (a : Bool) (n : Nat) (h : 2 ≤ n) :
    Blk n [false, a, false] [n % 2 == 1, false, false] (n / 2) := by
  cases a
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e1 : 2 * (k' + 1) = 2 * k' + 2 := by omega
      have e2 : (2 * k' + 2) / 2 = k' + 1 := by omega
      rw [e1, e2]; simpa using Blk.z1 k'
    · have e2 : (2 * k + 1) / 2 = k := by omega
      rw [e2]; simpa using Blk.z0 k
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e1 : 2 * (k' + 1) = 2 * k' + 2 := by omega
      have e2 : (2 * k' + 2) / 2 = k' + 1 := by omega
      rw [e1, e2]; simpa using Blk.w0 k'
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e1 : 2 * (k' + 1) + 1 = 2 * k' + 3 := by omega
      have e2 : (2 * k' + 3) / 2 = k' + 1 := by omega
      rw [e1, e2]; simpa using Blk.w2 k'

/-- The last block, with one visit: `000 → 100` (clean stop) or `010 → 110` (dirty stop). -/
theorem blk_stop (a : Bool) : Blk 1 [false, a, false] [true, a, false] 0 := by
  cases a
  · simpa using Blk.z0 0
  · exact Blk.w1

/-- The chain theorem: `2 ^ j ≤ c < 2 ^ (j + 1)` visits cross the `j` blocks and stop on the next block `0 b 0`. -/
theorem chain_stop (b : Bool) (t : Tape) : ∀ (as : List Bool) (c : Nat),
    2 ^ as.length ≤ c → c < 2 ^ (as.length + 1) →
    Casc c (app (zc as ++ [false, b, false]) t) (app (zout c as ++ [true, b, false]) t) (3 * as.length) []
  | [], c, h1, h2 => by
    simp at h1 h2
    have : c = 1 := by omega
    subst this
    simpa [zc, zout] using (Casc.fin (t := t) (blk_stop b))
  | a :: as, c, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    have hp : 2 ^ (as.length + 1) = 2 * 2 ^ as.length := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (as.length + 1 + 1) = 2 * 2 ^ (as.length + 1) := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ as.length := Nat.one_le_two_pow
    have ih := chain_stop b t as (c / 2) (by omega) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, c / 2 = m + 1 := ⟨c / 2 - 1, by omega⟩
    have hb := blk_chain a c (by omega)
    rw [hm] at hb ih
    have := Casc.fwd hb ih
    simp only [List.map_nil, List.length_cons, List.length_nil] at this
    have e : 3 + 3 * as.length = 3 * (as.length + 1) := by omega
    rw [e] at this
    simpa [zc, zout, hm, app_app, app] using this

/-- All blocks of the chain are left `000` exactly when `c = 2 ^ j`. -/
theorem zout_zero_iff : ∀ (as : List Bool) (n : Nat),
    2 ^ as.length ≤ n → n < 2 ^ (as.length + 1) →
    ((zout n as).all (fun b => !b) = true ↔ n = 2 ^ as.length)
  | [], n, h1, h2 => by
    simp only [List.length_nil, Nat.pow_zero, Nat.zero_add, Nat.pow_one] at h1 h2
    simp only [zout, List.all_nil, List.length_nil, Nat.pow_zero, true_iff]; omega
  | _ :: as, n, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    have hp : 2 ^ (as.length + 1) = 2 * 2 ^ as.length := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (as.length + 1 + 1) = 2 * 2 ^ (as.length + 1) := by rw [Nat.pow_succ]; omega
    have ih := zout_zero_iff as (n / 2) (by omega) (by omega)
    simp only [zout, List.all_cons, Bool.and_eq_true, ih, List.length_cons, hp]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rw [hp2, hp] at h2; rw [hp] at h1; clear ih hp hp2; generalize 2 ^ as.length = P at *
    simp only [true_and]; constructor <;> intro h <;> omega

/-- `k = 2` (one block between the last doubling block and the stop): the count is even and in `[2, 4)`, so `2`. -/
theorem one_block_safe (a : Bool) (c : Nat) (he : c % 2 = 0) (h1 : 2 ≤ c) (h2 : c < 4) :
    zout c [a] = [false, false, false] := by
  have : c = 2 := by omega
  subst this; rfl

end H173741
