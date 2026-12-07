import DeepMindMap

/-!
# DeepMind's map for 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA (BMO problem 8) in whole rounds

`DM.P b k c` is `0^∞ 1111 0^b F> (111)^k 0 1^c 011 0^∞`.  A *round* starts at `P x 0 c` (x zeros, c ones).
Inside a round the map repeats `P (b+2) k (c+2) → P (b+1) (k+1) c` (`inner`); the round ends in one of four ways:

* `c ≥ 2x`: `P x 0 c` ends at `P (3x+3) 0 (c-2x+2)` (`round_up`, `round_zero`);
* `c = 2h ≤ 2x-4`: `P x 0 c` ends at `P (x-h-2) 0 (3h+5)` (`round_down_even`);
* `c = 2h+1 ≤ 2x-3`: `P x 0 c` ends at `P (x-h-2) 0 (3h+8)` (`round_down_odd`);
* `c = 2x-2` or `c = 2x-1`: the map stops, i.e. the machine halts (`round_halt_even`, `round_halt_odd`), except
  for `(3, 4)` and `(2, 3)`.

In all three moves the total `S = x + c` grows by 3 or 5, and `u = x/S` follows the expanding interval map
`u ↦ 3u` (u < 1/3), `u ↦ (3u-1)/2` (u > 1/3): the machine halts when the orbit lands on the exact split point
`3x ∈ {S+1, S+2}` (see the README).  All proofs are by the kernel; the round map itself is iterated in
`hunt/hunt.c` (`/mnt/project-files/decode-first-20261207/m12891/`).
-/

set_option autoImplicit false

namespace H12891

open DM

/-- `n` steps of `DM.next` from `s` (none once the map stops). -/
def iter : Nat → DM.State → Option DM.State
  | 0, s => some s
  | n + 1, s => (DM.next s).bind (iter n)

theorem iter_add (m n : Nat) (s : DM.State) :
    iter (m + n) s = (iter m s).bind (iter n) := by
  induction m generalizing s with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm, iter, iter]
    cases DM.next s with
    | none => rfl
    | some t => exact ih t

theorem iter_one (s t : DM.State) (h : DM.next s = some t) : iter 1 s = some t := by
  simp [iter, h]

/-- The inner loop: `j` turns of `P (b+2) k (c+2) → P (b+1) (k+1) c`. -/
theorem inner (j b k c : Nat) : iter j (.P (b + 1 + j) k (c + 2 * j)) = some (.P (b + 1) (k + j) c) := by
  induction j generalizing k with
  | zero => simp [iter]
  | succ j ih =>
    have h1 : DM.next (.P (b + 1 + (j + 1)) k (c + 2 * (j + 1))) = some (.P (b + 1 + j) (k + 1) (c + 2 * j)) := by
      have e1 : b + 1 + (j + 1) = (b + j) + 2 := by omega
      have e2 : c + 2 * (j + 1) = (c + 2 * j) + 2 := by omega
      rw [e1, e2]; simp [DM.next]; omega
    rw [iter, h1, Option.bind_some, ih]
    rw [Nat.add_assoc k 1 j, Nat.add_comm 1 j]

/-- A round from `P 0 0 c`. -/
theorem round_zero (c : Nat) : iter 1 (.P 0 0 c) = some (.P 3 0 (c + 2)) := by
  simp [iter, DM.next]

/-- A round with `c ≥ 2x` and `x ≥ 1`: `P x 0 (2x + e)` ends at `P (3x+3) 0 (e+2)`. -/
theorem round_up (j e : Nat) : iter (j + 2) (.P (j + 1) 0 (2 * (j + 1) + e)) = some (.P (3 * (j + 1) + 3) 0 (e + 2)) := by
  have h0 := inner j 0 0 (e + 2)
  rw [show 0 + 1 + j = j + 1 by omega, show e + 2 + 2 * j = 2 * (j + 1) + e by omega, show (0 : Nat) + j = j by omega] at h0
  rw [iter_add, h0, Option.bind_some]
  simp [iter, DM.next]

/-- A round with `c = 2h` even and `x = a + h + 2`: it ends at `P a 0 (3h+5)`. -/
theorem round_down_even (a h : Nat) : iter (h + 1) (.P (a + h + 2) 0 (2 * h)) = some (.P a 0 (3 * h + 5)) := by
  have h0 := inner h (a + 1) 0 0
  rw [show a + 1 + 1 + h = a + h + 2 by omega, show 0 + 2 * h = 2 * h by omega, show (0 : Nat) + h = h by omega] at h0
  rw [iter_add, h0, Option.bind_some]
  simp [iter, DM.next]

/-- A round with `c = 2h+1` odd and `x = a + h + 2`: it ends at `P a 0 (3h+8)`. -/
theorem round_down_odd (a h : Nat) : iter (h + 1) (.P (a + h + 2) 0 (2 * h + 1)) = some (.P a 0 (3 * h + 8)) := by
  have h0 := inner h (a + 1) 0 1
  rw [show a + 1 + 1 + h = a + h + 2 by omega, show 1 + 2 * h = 2 * h + 1 by omega, show (0 : Nat) + h = h by omega] at h0
  rw [iter_add, h0, Option.bind_some]
  simp [iter, DM.next]

/-- `c = 2x - 2`: with `x = h + 1`, `h ≠ 2`, the round stops (the machine halts). -/
theorem round_halt_even (h : Nat) (hh : h ≠ 2) : iter (h + 1) (.P (h + 1) 0 (2 * h)) = none := by
  have h0 := inner h 0 0 0
  rw [show 0 + 1 + h = h + 1 by omega, show 0 + 2 * h = 2 * h by omega, show (0 : Nat) + h = h by omega] at h0
  rw [iter_add, h0, Option.bind_some]
  simp [iter, DM.next, hh]

/-- `c = 2x - 1`: with `x = h + 1`, `h ≠ 1`, the round stops (the machine halts). -/
theorem round_halt_odd (h : Nat) (hh : h ≠ 1) : iter (h + 1) (.P (h + 1) 0 (2 * h + 1)) = none := by
  have h0 := inner h 0 0 1
  rw [show 0 + 1 + h = h + 1 by omega, show 1 + 2 * h = 2 * h + 1 by omega, show (0 : Nat) + h = h by omega] at h0
  rw [iter_add, h0, Option.bind_some]
  simp [iter, DM.next, hh]

end H12891
