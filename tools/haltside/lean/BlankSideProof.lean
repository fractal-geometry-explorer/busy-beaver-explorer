import BlankSideCerts

/-! # Every machine of `BlankSideCerts.lean` can halt only at the named end of its tape -/

namespace BlankSide

theorem certs_ok : certs.all Cert.ok = true := by native_decide

theorem all_halt_near_end : ∀ c ∈ certs, HaltsNearEnd c.text c.near c.left c.right :=
  fun c hc => c.sound (List.all_eq_true.1 certs_ok c hc)

#print axioms all_halt_near_end

end BlankSide
