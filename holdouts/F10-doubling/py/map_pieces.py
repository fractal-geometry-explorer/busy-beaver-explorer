"""Write lean/MapStates.lean, lean/MapPiece0.lean ... and lean/MapLong.lean from the saved states of cpp/map_states.cpp.

usage: python3 map_pieces.py STATES N EVERY E [FILES]
  STATES  output of `map_states N ROUNDS EVERY`; the first state with at least 10^E steps is the last one used
  FILES   how many piece files (default 4), to be checked at the same time
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "lean")
states, n, every, e = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
files = int(sys.argv[5]) if len(sys.argv) > 5 else 4

rows = [(0, 0, 0, [3, 1])]
for line in open(states):
    w = [int(x) for x in line.split()]
    assert w[0] == rows[-1][0] + every
    rows.append((w[0], w[1], w[2], w[3:]))
    if w[2] * 2 ** 41 >= 10 ** e:
        break
assert rows[-1][2] * 2 ** 41 >= 10 ** e, "the states stop before 10^%d steps" % e
k = len(rows) - 1
files = min(files, k)
NOTE = "Written by `py/map_pieces.py`."

with open(os.path.join(LEAN, "MapStates.lean"), "w") as f:
    f.write("import MapRun\n\n/-! # Saved states of the long run of the common map\n\n"
            "State `i` is `run %d (%d * i) s0`. The states come from `cpp/map_states.cpp`; each piece is run again in Lean.\n%s -/\n\n"
            "namespace F10\n\ndef saved : List S := [\n" % (n, every, NOTE))
    f.write(",\n".join("  ⟨%d, [%s], %d⟩" % (t, ", ".join(map(str, l)), u) for _, t, u, l in rows))
    f.write("]\n\nend F10\n")

# the pieces get slower as the numbers grow, so they are dealt out in turn
for j in range(files):
    with open(os.path.join(LEAN, "MapPiece%d.lean" % j), "w") as f:
        f.write("import MapStates\n\n/-! Pieces %d, %d, ... of the long run, by `native_decide`. %s -/\n\nnamespace F10\n" % (j, j + files, NOTE))
        for i in range(j, k, files):
            f.write("\ntheorem piece%d : piece %d %d saved %d = true := by native_decide\n" % (i, n, every, i))
        f.write("\nend F10\n")

with open(os.path.join(LEAN, "MapLong.lean"), "w") as f:
    f.write("".join("import MapPiece%d\n" % j for j in range(files)))
    f.write("""
/-! # Neither machine of the F10 pair halts in its first 10^%d steps

The %d pieces of the run of the common map (`MapPiece*.lean`, `native_decide`) put together. %s -/

namespace F10

theorem all_pieces : ∀ i, i < %d → piece %d %d saved i = true
""" % (e, k, NOTE, k, n, every))
    for i in range(k):
        f.write("  | %d, _ => piece%d\n" % (i, i))
    f.write("""  | _ + %d, h => absurd h (by omega)

theorem units_enough : 10 ^ %d ≤ (saved.getLast (by simp [saved])).u * U := by unfold U; decide

/-- **`1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` and `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` both run for more than 10^%d steps.** -/
theorem long_run : (∃ c, TM.steps H78424.trans (10 ^ %d) (TM.blankCfg .A) = some c) ∧
    (∃ c, TM.steps H25221.trans (10 ^ %d) (TM.blankCfg .A) = some c) := by
  obtain ⟨s, hs, hr⟩ := pieces %d %d saved s0 rfl %d all_pieces
  refine run_ok %d (%d * %d) (10 ^ %d) ?_
  rw [hr]
  have e : s = saved.getLast (by simp [saved]) := (Option.some.inj hs).symm
  rw [e]
  exact units_enough

end F10

#print axioms F10.long_run
""" % (k, e, e, e, e, n, every, k, n, every, k, e))
print("%d pieces of %d rounds, %d files, 10^%d steps" % (k, every, files, e))
