import Far

/-!
# 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA: no halt in the first `10^13,280,000` steps

37.7 million proved rounds of the real run (`Far.lean`), by `native_decide` with compiled code (`check_far.sh`, 27 minutes): 100 rounds one by one,
then twelve jumps of each of the sizes `48 · 2^t`, `t < 16`.  A round reads one binary digit of the length and makes it 3/2 times longer, so the
length ends with 6.64 million decimal digits.
-/

namespace H179721
namespace Rd

theorem no_halt_far : ∃ c, steps (10 ^ 13280000) init = some c :=
  no_halt_of_far (e := 6640000) (k := 100) (ts := (List.range 16).flatMap (List.replicate 12)) (by decide) (by decide) (by native_decide)

end Rd
end H179721

#print axioms H179721.Rd.no_halt_far
