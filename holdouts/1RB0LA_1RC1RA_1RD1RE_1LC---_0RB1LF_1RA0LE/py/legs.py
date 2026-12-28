"""Write lean/Leg1.lean ... and lean/Long.lean: a long run of the block machine, cut into legs that Lean checks one by one.

  gcc -O2 -o legs c/legs.c && ./legs 8000000000 9 > legs.txt && python3 py/legs.py 8000000000 legs.txt

The C program only suggests the configurations at the ends of the legs; Lean computes every leg itself."""
import os
import sys

LEAN = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "lean")


def main():
    moves, rows = int(sys.argv[1]), [line.strip().split(" ", 1) for line in open(sys.argv[2])]
    total = 3 + sum(int(t) for t, _ in rows)
    before = "start"
    for i, (t, x) in enumerate(rows, 1):
        with open(os.path.join(LEAN, f"Leg{i}.lean"), "w") as f:
            f.write(f"""import {'Replay' if i == 1 else f'Leg{i - 1}Data'}
import Leg{i}Data

/-! Leg {i} of the long run (written by `py/legs.py`, checked by `check_long.sh`). -/

namespace H124869

theorem leg{i} : run {moves} {before} 0 = (true, x{i}, {t}) := by native_decide

end H124869
""")
        with open(os.path.join(LEAN, f"Leg{i}Data.lean"), "w") as f:
            f.write(f"""import Replay

/-! The configuration at the end of leg {i} (written by `py/legs.py`). -/

namespace H124869

def x{i} : X :=
  {x}

end H124869
""")
        before = f"x{i}"
    n = len(rows)
    with open(os.path.join(LEAN, "Long.lean"), "w") as f:
        f.write("\n".join(f"import Leg{i}" for i in range(1, n + 1)) + f"""

/-!
# No halt within {total:,} steps

Written by `py/legs.py`.  {n} legs of {moves:,} moves of the block machine (`Replay.lean`); each leg is evaluated by compiled code
(`native_decide`), that the block machine is the Turing machine is proved by the kernel.
-/

namespace H124869

open TM

theorem leg_steps {{n t : Nat}} {{x y : X}} (h : run n x 0 = (true, y, t)) : steps t x.cfg = some y.cfg := (run_sound n h).2

/-- After {total:,} steps from blank tape the machine is still running. -/
theorem blank_runs_long : ∃ c, steps {total} init = some c :=
  ⟨x{n}.cfg, steps_congr trans (by decide) (steps_seq trans start_cfg """)
        f.write("".join(f"(steps_seq trans (leg_steps leg{i}) " if i < n else f"(leg_steps leg{i}" for i in range(1, n + 1)) + ")" * (n + 1))
        f.write("""⟩

#print axioms blank_runs_long

end H124869
""")


if __name__ == "__main__":
    main()
