import SymCheck
import Machine

/-! # Runs of the symbolic checker, chained

`Reach c d`: for every value of the variables, at least one step leads from `c` to `d`.  A long checker run is
cut at visits of the left end in state B into pieces that the kernel can evaluate one by one (`KEnd*.lean`,
`KStart.lean`), and the pieces are chained with `Reach.trans`. -/

namespace H36670

open TM TM.Sym

def Reach (c d : MC St) : Prop := ∀ x, ∃ n, 1 ≤ n ∧ steps n (c.den x) = some (d.den x)

theorem Reach.trans {c d e : MC St} (h1 : Reach c d) (h2 : Reach d e) : Reach c e := by
  intro x
  obtain ⟨n1, hn1, s1⟩ := h1 x
  obtain ⟨n2, -, s2⟩ := h2 x
  exact ⟨n1 + n2, by omega, steps_seq H36670.trans s1 s2⟩

theorem reach_of_auto {R : List Tok} {f : Nat} {c : MC St} (h : auto trans .B R f false c = true) :
    Reach c ⟨[], R, .B⟩ :=
  fun x => auto_reach trans .B R f c h x

end H36670
