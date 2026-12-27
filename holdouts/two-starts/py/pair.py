"""Prove that two holdouts are one table with two starts, and write the Lean file.

usage: python3 pair.py M N RENAMING MIRROR NAME OUT.lean     (a line of pairs.txt, then the name of the Lean namespace)

N's table is renamed (and mirrored) into the names of M. `tools/py/syncpair.py find --sat` (needs python-sat) looks for two small
automata that describe the tapes of M's run well enough to show that the two tables always come back together; its Lean
file is completed with N's own table and the transfer `TM.halts_rename` or `TM.halts_mirror`.
"""
import json
import os
import subprocess
import sys
import tempfile

REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")
sys.path.insert(0, os.path.join(REPO, "tools", "py"))
import syncpair as sp  # noqa: E402

S = "ABCDEF"


def pull(n, q, mir):
    """The table n with state q[i] renamed to S[i], left and right exchanged if mir."""
    rows, inv, out = n.split("_"), {c: S[i] for i, c in enumerate(q)}, []
    for c in q:
        r, t = rows[S.index(c)], ""
        for x in (0, 3):
            p = r[x:x + 3]
            t += p if p[0] == "-" else p[0] + ({"L": "R", "R": "L"}[p[1]] if mir else p[1]) + inv[p[2]]
        out.append(t)
    return "_".join(out)


def main():
    a, b, q, m, name, out = sys.argv[1:]
    m = int(m)
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "cert.json")
        subprocess.run([sys.executable, os.path.join(REPO, "tools", "py", "syncpair.py"), "find", a, pull(b, q, m), f,
                        "--sat"], check=True)
        with open(f) as g:
            cert = json.load(g)
    t = sp.lean_file(cert, "TwoStarts." + name)
    t = t.replace("import TM.Sync\n", "import TM.Sync\nimport TM.SameTable\n", 1)
    arms = "\n".join(f"  | .{S[k]} => .{q[k]}" for k in range(6))
    how = "renamed" + (", and left and right exchanged" if m else "")
    end = f"end TwoStarts.{name}"
    t = t.replace(end, sp.table(b, "transN", f"The table of the holdout {b}.") + f"""

/-- The state of that holdout which each state of `transY` stands for. -/
def nm : St → St
{arms}

/-- `transY` is the table of that holdout with the states {how}. -/
theorem same (q : St) (b : Bool) :
    transN (nm q) b = (transY q b).map (fun t => (t.1, t.2.1{'.flip' if m else ''}, nm t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- **{a} halts from blank tape if and only if
the table of {b}, started in state {q[0]} (not A), halts from blank tape.** -/
theorem one_table : Halts transX (blankCfg .A) ↔ Halts transN (blankCfg .{q[0]}) :=
  halts_iff.trans (halts_{'mirror' if m else 'rename'} transY transN nm same .A).symm

{end}""")
    with open(out, "w") as g:
        g.write(t + "\n")


if __name__ == "__main__":
    main()
