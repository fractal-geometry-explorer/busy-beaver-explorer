import Count

/-!
# The long run of the trip game, as compiled definitions

Compiled with the machine (`check_big.sh`), so that `LongA.lean`, `LongB.lean`, `LongC.lean` and `LongE.lean` evaluate it
with native code.
-/

namespace H156554

/-- The number of trip rules played. -/
def rulesN : Nat := 4000000000

/-- The number of machine steps they are to cover. -/
def longN : Nat := 10000000000

/-- `rulesN` rules from `t` count at least `longN` steps, with no stop and no event. -/
def longOk (t : Trip) : Bool := okGo rulesN longN t

theorem long_of {c : TM.Cfg St} {t : Trip} (hc : Reaches c t.cfg) (h : longOk t = true) :
    (∃ d, steps longN c = some d) ∧ ∀ m, m < rulesN → ∃ t', nexts m t = some t' ∧ ¬ t'.Meets := by
  unfold longOk at h
  generalize longN = N at h ⊢
  generalize rulesN = n at h ⊢
  exact no_halt_of_go hc h

end H156554
