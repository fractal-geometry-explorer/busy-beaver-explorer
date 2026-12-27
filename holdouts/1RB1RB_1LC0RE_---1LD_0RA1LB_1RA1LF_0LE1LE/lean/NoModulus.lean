import Round
import AnyModulus

/-!
# No modulus can show that 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE never halts

The run from blank tape is the orbit of `R1 3 1` (`Round.lean`).  `halts_every_modulus`: for every `m ≥ 1` there is
a round start `R1 i j` with `i ≡ 3` and `j ≡ 1 (mod m)` from which the machine halts.  So a proof that the machine
never halts cannot rest on remainders alone, for any modulus.  Nothing here is about the run from blank tape itself,
which stays open.  The map of `AnyModulus.lean` is this machine's with `(u, v) = (j, i)`.
-/

namespace H159080
open TM

theorem halts_of_halting {J : Bool} {x y : Int} (h : SubTriple.Halting J x y) :
    ∀ i j : Nat, x = j → y = i → Halts trans (Rc i j J) := by
  induction h with
  | @stop J x y hu hv h =>
    intro i j e1 e2
    have hr := round_ok i j J ⟨by omega, by omega, fun _ => by omega⟩
    have hn : next i j J = none := by simp only [next]; rw [if_pos (by omega)]
    simpa only [RoundOk, hn] using hr
  | @s J x y hu hv h h' ih =>
    intro i j e1 e2
    have hg := h'.ge
    have hr := round_ok i j J ⟨by omega, by omega, fun _ => by omega⟩
    have hn : next i j J = some (i - j - 1, (if J = true then 3 * j + 3 else 3 * j + 2), J) := by
      simp only [next]; rw [if_neg (by omega), if_pos (by omega)]
      cases J <;> rfl
    simp only [RoundOk, hn] at hr
    obtain ⟨⟨n, _, hs⟩, _⟩ := hr
    refine halts_of_reach ⟨n, hs⟩ (ih _ _ ?_ (by omega))
    cases J <;> simp [SubTriple.e] <;> omega
  | @b J x y hu hv h h' ih =>
    intro i j e1 e2
    have hg := h'.ge
    have hr := round_ok i j J ⟨by omega, by omega, fun _ => by omega⟩
    have hn : next i j J = some (j - i - 2, (if J = true then 3 * i + 5 else 3 * i + 3), !J) := by
      simp only [next]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      cases J <;> rfl
    simp only [RoundOk, hn] at hr
    obtain ⟨⟨n, _, hs⟩, _⟩ := hr
    refine halts_of_reach ⟨n, hs⟩ (ih _ _ ?_ (by omega))
    cases J <;> simp [SubTriple.e] <;> omega

/-- **For every modulus** some round start with the remainders of the machine's own first one halts. -/
theorem halts_every_modulus (m : Nat) (hm : 0 < m) :
    ∃ i j : Nat, i % m = 3 % m ∧ j % m = 1 % m ∧ Halts trans (Rc i j false) := by
  obtain ⟨a, b, h⟩ := SubTriple.every_modulus_13 hm
  have hg := h.ge
  refine ⟨(3 + m * b).toNat, (1 + m * a).toNat, ?_, ?_, halts_of_halting h _ _ (by omega) (by omega)⟩
  · apply Int.ofNat.inj
    show (((3 + (m : Int) * b).toNat % m : Nat) : Int) = ((3 % m : Nat) : Int)
    rw [Int.natCast_emod, Int.toNat_of_nonneg (by omega), Int.add_mul_emod_self_left]; rfl
  · apply Int.ofNat.inj
    show (((1 + (m : Int) * a).toNat % m : Nat) : Int) = ((1 % m : Nat) : Int)
    rw [Int.natCast_emod, Int.toNat_of_nonneg (by omega), Int.add_mul_emod_self_left]; rfl

end H159080
