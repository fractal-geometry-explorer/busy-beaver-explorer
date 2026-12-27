import Reduction
import AnyModulus

/-!
# No modulus can show that 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD never halts

The run from blank tape is the orbit of `P 3 0` (`Reduction.lean`).  `halts_every_modulus`: for every `m ≥ 1` there is
a round start `P u v` with `u ≡ 3` and `v ≡ 0 (mod m)` from which the machine halts.  So a proof that the machine
never halts cannot rest on remainders alone, for any modulus.  Nothing here is about the run from blank tape itself,
which stays open.
-/

namespace H151747
open TM

def fam (J : Bool) : K := if J then .q else .p

theorem halts_of_halting {J : Bool} {x y : Int} (h : SubTriple.Halting J x y) :
    ∀ u v : Nat, x = u → y = v → Halts trans (enc (fam J) u v) := by
  induction h with
  | stop hu hv h =>
    intro u v e1 e2
    exact round_halt _ u v (by omega) (by simp only [next]; rw [if_pos (by omega)])
  | @s J x y hu hv h h' ih =>
    intro u v e1 e2
    have hn : next (fam J, u, v) = some (fam J, 3 * u + (if fam J = .p then 2 else 3), v - u - 1) := by
      simp only [next]; rw [if_neg (by omega), if_pos (by omega)]
    refine halts_of_reaches (round _ u v (by omega) hn) (ih _ _ ?_ (by omega))
    cases J <;> simp [fam, SubTriple.e] <;> omega
  | @b J x y hu hv h h' ih =>
    intro u v e1 e2
    have hn : next (fam J, u, v) = some (fam (!J), 3 * v + (if fam J = .p then 3 else 5), u - v - 2) := by
      simp only [next]; rw [if_neg (by omega), if_neg (by omega)]
      cases J <;> rfl
    refine halts_of_reaches (round _ u v (by omega) hn) (ih _ _ ?_ (by omega))
    cases J <;> simp [fam, SubTriple.e] <;> omega

/-- **For every modulus** some round start with the remainders of the machine's own first one halts. -/
theorem halts_every_modulus (m : Nat) (hm : 0 < m) :
    ∃ u v : Nat, u % m = 3 % m ∧ v % m = 0 % m ∧ Halts trans (enc .p u v) := by
  obtain ⟨a, b, h⟩ := SubTriple.every_modulus_30 hm
  have hg := h.ge
  refine ⟨(3 + m * a).toNat, (0 + m * b).toNat, ?_, ?_, halts_of_halting h _ _ (by omega) (by omega)⟩
  · apply Int.ofNat.inj
    show (((3 + (m : Int) * a).toNat % m : Nat) : Int) = ((3 % m : Nat) : Int)
    rw [Int.natCast_emod, Int.toNat_of_nonneg (by omega), Int.add_mul_emod_self_left]; rfl
  · apply Int.ofNat.inj
    show (((0 + (m : Int) * b).toNat % m : Nat) : Int) = ((0 % m : Nat) : Int)
    rw [Int.natCast_emod, Int.toNat_of_nonneg (by omega), Int.add_mul_emod_self_left]; rfl

end H151747
