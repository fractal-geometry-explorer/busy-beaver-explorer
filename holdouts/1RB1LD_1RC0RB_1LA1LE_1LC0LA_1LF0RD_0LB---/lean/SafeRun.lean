import Safe

/-! The theorem of `Safe.lean` from a later stage, by compiled code.  Hand-written. -/

namespace H70273

/-- **A halt needs an unsafe list**, more than `2^1456` steps after the start. -/
theorem halt_needs_unsafe_native (h : HaltsFromBlank) :
    ∃ t L n e, 2 ^ 1456 < t ∧ End L n e ∧ steps t init = some (Fr.a L n [e]).cfg ∧ ¬ Safe L n :=
  unsafe_after (k := 94506) (by native_decide) h

end H70273
