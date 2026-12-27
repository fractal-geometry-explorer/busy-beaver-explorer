import Map
import AnyModulus

/-!
# No modulus can show that 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA never halts

The run from blank tape is the orbit of `K2 74 30` (`Map.lean`).  `halts_every_modulus`: for every `m ≥ 1` there is a
round start `K2 a c` with `a ≡ 74` and `c ≡ 30 (mod m)`, `a` and `c` even, from which the machine halts.  So a proof
that the machine never halts cannot rest on remainders alone, for any modulus.  Nothing here is about the run from
blank tape itself, which stays open.
-/

namespace H35366
open TM

/-- 0 or 1: the parity of the second block, by family. -/
def par (J : Bool) : Nat := if J then 1 else 0

theorem halts_of_halting {J : Bool} {x y : Int} (h : SubTriple.Halting J x y) :
    ∀ u v : Nat, x = u → y = v → Halts trans (K2 (2 * v) (2 * u + par J)) := by
  induction h with
  | @stop J x y hu hv h =>
    intro u v e1 e2
    have hn : mapc (2 * v) (2 * u + par J) = .halt := by
      cases J <;> simp only [SubTriple.cH, par, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> unfold mapc <;>
        repeat' split
      all_goals first | rfl | (exfalso; omega)
    obtain ⟨n, c', h1, h2⟩ := round_halt hn
    exact ⟨n, c', h1, h2⟩
  | @s J x y hu hv h' ih =>
    intro u v e1 e2
    have hg := h'.ge
    have hn : mapc (2 * v) (2 * u + par J) = .ok (2 * (y - x + SubTriple.cD J).toNat)
        (2 * (3 * x + SubTriple.cK J).toNat + par J) := by
      cases J <;> simp only [SubTriple.cD, SubTriple.cK, par, Bool.false_eq_true, ite_false, ite_true] at hg ⊢ <;>
        unfold mapc <;> repeat' split
      all_goals first | (exfalso; omega) | (congr 1 <;> omega)
    obtain ⟨n, _, h1⟩ := round_ok hn
    obtain ⟨n', c', h2, h3⟩ :=
      ih (3 * x + SubTriple.cK J).toNat (y - x + SubTriple.cD J).toNat (by omega) (by omega)
    exact ⟨n + n', c', steps_seq trans h1 h2, h3⟩
  | @b J x y hu hv h' ih =>
    intro u v e1 e2
    have hg := h'.ge
    have hn : mapc (2 * v) (2 * u + par J) = .ok (2 * (x - y + SubTriple.cD' J).toNat)
        (2 * (3 * y + SubTriple.cK' J).toNat + par (!J)) := by
      cases J <;> simp only [SubTriple.cD', SubTriple.cK', par, Bool.false_eq_true, ite_false, ite_true, Bool.not_true,
        Bool.not_false] at hg ⊢ <;> unfold mapc <;> repeat' split
      all_goals first | (exfalso; omega) | (congr 1 <;> omega)
    obtain ⟨n, _, h1⟩ := round_ok hn
    obtain ⟨n', c', h2, h3⟩ :=
      ih (3 * y + SubTriple.cK' J).toNat (x - y + SubTriple.cD' J).toNat (by omega) (by omega)
    exact ⟨n + n', c', steps_seq trans h1 h2, h3⟩

/-- **For every modulus** some round start with the remainders of the machine's own first one halts. -/
theorem halts_every_modulus (m : Nat) (hm : 0 < m) :
    ∃ a c : Nat, a % m = 74 % m ∧ c % m = 30 % m ∧ a % 2 = 0 ∧ c % 2 = 0 ∧ Halts trans (K2 a c) := by
  obtain ⟨a, b, h⟩ := SubTriple.every_modulus hm
  have hg := h.ge
  refine ⟨2 * (37 + m * b).toNat, 2 * (15 + m * a).toNat + par false, ?_, ?_, by omega, by simp [par],
    halts_of_halting h _ _ (by omega) (by omega)⟩
  · apply Int.ofNat.inj
    show ((2 * (37 + (m : Int) * b).toNat % m : Nat) : Int) = ((74 % m : Nat) : Int)
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg (by omega),
      show ((2 : Nat) : Int) * (37 + m * b) = 74 + m * (2 * b) by grind, Int.add_mul_emod_self_left]; rfl
  · apply Int.ofNat.inj
    show ((2 * (15 + (m : Int) * a).toNat % m : Nat) : Int) = ((30 % m : Nat) : Int)
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg (by omega),
      show ((2 : Nat) : Int) * (15 + m * a) = 30 + m * (2 * a) by grind, Int.add_mul_emod_self_left]; rfl

end H35366
