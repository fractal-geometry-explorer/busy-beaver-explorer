import Machine
import ChainRules
import Chain
import Overflow
import Cascade
import ReChain

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: an overflow resets the top run of the chain

At every overflow logged to 5.4·10^279 steps (472 tapes, `py/preov.py`) the far end of the chain is one long run of
digits 1, the *top run*, `k` digits with `k ≥` (number of the overflow) + 11 (`py/toprun.py`). The overflow call
passes through it to the blank end, and the break comes back through it (`Cascade.lean`, `Overflow.lean`).

This file adds what the run looks like afterwards and how much it can then take: **the `k` digits 1 come back as
`k` digits 0 of the protocol the break answered in, and that run absorbs every number of calls below `2^k` in its
new protocol without a single call reaching the tape beyond it.** One theorem per kind of top run:

* `reset_d2`: `k` d2 digits 1 in front of the blank end (`far_end_d2`) become `k` d1 digits 0 (Q1), and
  `reset_d2_gen` the same in front of any far side that answers the A-call in B;
* `reset_d1`: `k` d1 digits 1 whose far side answers an A-call in C (`brk_d1`) become `k` d2 digits 0 (Q2);
* `reset_d0`: `k` d0 digits 1 in front of the end `1 0` (`break_digits`) become `k` broken digits `0010` (Q0d).

So the room of the chain after an overflow is at least the room of its top run, `2^k − 1` calls into it, and `k`
grows with the number of overflows. What is not here: that the regions between the engine and the top run pass
few enough calls on to it before the next long P2 (README, "The overflow resets the top run").
-/

namespace H122751

open TM

/-- `k` zero digits of one table kind. -/
theorem tabsorb_zeros (f : Bool → TReg) (hc : ∀ b n, (f b).carry n = (b.toNat + n) / 2) :
    ∀ k n, n < 2 ^ k → ∃ rs', tabsorb (List.replicate k (f false)) n = some rs' := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    exact ⟨[], by simp [tabsorb]⟩
  | succ k ih =>
    intro n hn
    have hc0 : (f false).carry n = n / 2 := by rw [hc]; simp
    obtain ⟨rs2, h2⟩ := ih (n / 2) (by rw [Nat.pow_succ] at hn; omega)
    refine ⟨(f false).upd n :: rs2, ?_⟩
    simp only [List.replicate, tabsorb, hc0, h2, Option.map_some]

theorem twf_rep (r : TReg) (h : r.ty = r.nx) : ∀ k, TWF (List.replicate k r) := by
  intro k
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => trivial
    | succ k => exact ⟨h, ih⟩

/-- A run of `k` zero digits of one kind absorbs any `n < 2^k` calls, the tape beyond it untouched. -/
theorem zeros_room (f : Bool → TReg) (t : Nat) (hc : ∀ b n, (f b).carry n = (b.toNat + n) / 2)
    (hty : (f false).ty = t) (hnx : (f false).nx = t) (k n : Nat) (hn : n < 2 ^ k) (L : Tape) :
    ∃ rs', Pn (QT t) n (tencs (List.replicate k (f false)) L) (tencs rs' L) := by
  obtain ⟨rs', h⟩ := tabsorb_zeros f hc k n hn
  refine ⟨rs', tchain_n _ t (twf_rep _ (hty.trans hnx.symm) k) ?_ n rs' L h⟩
  intro r hr
  cases k with
  | zero => simp at hr
  | succ k =>
    simp only [List.replicate, List.head?, Option.mem_def, Option.some.injEq] at hr
    subst hr; exact hty

theorem tencs_d1f (k : Nat) (L : Tape) : tencs (List.replicate k (TReg.t11 false)) L = rep wd1f k L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate, tencs]; rw [ih]; rfl

theorem tencs_d2f (k : Nat) (L : Tape) : tencs (List.replicate k (TReg.t17 false)) L = rep wd2f k L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate, tencs]; rw [ih]; rfl

theorem tencs_brk (k : Nat) (L : Tape) : tencs (List.replicate k (TReg.t6 false)) L = brks k L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate, tencs]; rw [ih]; rfl

/-- **A top run of `k` d2 digits 1 at the blank end**: the overflow's A-call comes back in B with the run turned
into `k` d1 digits 0 and the end into a 1, and that run then takes any `n < 2^k` Q1 calls without one reaching the
end. -/
theorem reset_d2 (Z : Tape) (k : Nat) :
    Call (rep wd2t k (cons false Z)) .A (rep wd1f k (cons true Z)) .B ∧
    ∀ n, n < 2 ^ k → ∃ rs', Pn Q1 n (rep wd1f k (cons true Z)) (tencs rs' (cons true Z)) := by
  refine ⟨far_end_d2 Z k, fun n hn => ?_⟩
  obtain ⟨rs', h⟩ := zeros_room TReg.t11 1 (by intro b n; rfl) rfl rfl k n hn (cons true Z)
  rw [tencs_d1f] at h
  exact ⟨rs', h⟩

/-- `reset_d2` for any far side that answers the A-call in B (in the run also the region `101` or `1101` just
beyond the top run, after its own break). -/
theorem reset_d2_gen (X X' : Tape) (h : Call X .A X' .B) (k : Nat) :
    Call (rep wd2t k X) .A (rep wd1f k X') .B ∧
    ∀ n, n < 2 ^ k → ∃ rs', Pn Q1 n (rep wd1f k X') (tencs rs' X') := by
  refine ⟨brk_d2 X X' h k, fun n hn => ?_⟩
  obtain ⟨rs', h2⟩ := zeros_room TReg.t11 1 (by intro b n; rfl) rfl rfl k n hn X'
  rw [tencs_d1f] at h2
  exact ⟨rs', h2⟩

/-- **A top run of `k` d1 digits 1** whose far side answers the overflow's A-call in C: the run passes the C back,
turned into `k` d2 digits 0, and then takes any `n < 2^k` Q2 calls without one reaching the far side. -/
theorem reset_d1 (X X' : Tape) (h : Call X .A X' .C) (k : Nat) :
    Call (rep wd1t k X) .A (rep wd2f k X') .C ∧
    ∀ n, n < 2 ^ k → ∃ rs', Pn Q2 n (rep wd2f k X') (tencs rs' X') := by
  refine ⟨brk_d1 X X' h k, fun n hn => ?_⟩
  obtain ⟨rs', h2⟩ := zeros_room TReg.t17 2 (by intro b n; rfl) rfl rfl k n hn X'
  rw [tencs_d2f] at h2
  exact ⟨rs', h2⟩

/-- **A top run of `k` d0 digits 1 in front of the end `1 0`**: the overflow's C-call comes back in D with the
run turned into `k` broken digits `0010`, the end into `1010`, and the run then takes any `n < 2^k` Q0d calls
without one reaching the end. -/
theorem reset_d0 (Z : Tape) (k : Nat) :
    Call (dones k (wo (wz Z))) .C (brks k (wd0t Z)) .D ∧
    ∀ n, n < 2 ^ k → ∃ rs', Pn Q0d n (brks k (wd0t Z)) (tencs rs' (wd0t Z)) := by
  refine ⟨break_digits Z k, fun n hn => ?_⟩
  obtain ⟨rs', h⟩ := zeros_room TReg.t6 3 (by intro b n; rfl) rfl rfl k n hn (wd0t Z)
  rw [tencs_brk] at h
  exact ⟨rs', h⟩

end H122751
