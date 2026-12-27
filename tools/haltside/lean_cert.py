"""Write lean/Untouched.lean for machines of holdouts/HALT_SIDE.md: a certificate that the machine can only halt on untouched
tape, checked by the kernel against tools/lean/TM/Untouched.lean.  Also adds the file to the machine's lean/check.sh.

usage: python3 tools/haltside/lean_cert.py TM...
"""
import collections
import os
import re
import sys

from check import closure

HOLD = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "holdouts")
FILE = """import Machine
import TM.Untouched

/-! # {tm} can only halt on untouched tape

Written by `tools/haltside/lean_cert.py`.  `halt_untouched`: if the run from blank tape halts, then at the halt the cell
under the head and all cells to its {side} have never been visited (`none` on the marked tape of `TM.Untouched`).
The certificate has {size} situations with {n} cells on each side; the kernel checks it. -/

namespace {ns}

open TM TM.Untouched

namespace Untouched

{defs}

def cert : Cert St where
  m := {m}
  side d := d == {flag}
  grams d := if d then gramsR else gramsL
  conf q h := match q, h with
{conf}

set_option maxRecDepth 100000 in
theorem cert_ok : ∀ q, cert.check trans q = true := by
  intro q; cases q <;> decide +kernel

theorem cert_start : cert.start .A = true := by decide +kernel

end Untouched

theorem halt_untouched {{n : Nat}} {{c : Config}} (hs : steps n init = some c) (hh : step c = none) :
    ∃ d, msteps trans n (minit .A) = some d ∧ forget d = c ∧ d.r 0 = none ∧ ∀ i, d.{lr} i = none := by
  obtain ⟨d, h1, h2, h3, h4⟩ := Cert.halt_from_blank Untouched.cert_ok Untouched.cert_start hs hh
  rcases h4 with ⟨a, h⟩ | ⟨a, h⟩
{cases}

end {ns}
"""


def code(w):
    return sum("01_".index(c) << 2 * i for i, c in enumerate(w))


def tree(d):
    """A balanced search tree; d: key -> set of numbers."""
    ks = sorted(d)

    def go(a, b):
        if a == b:
            return ".e"
        k = (a + b) // 2
        return f"(.n {go(a, k)} {ks[k]} [{', '.join(map(str, sorted(d[ks[k]])))}] {go(k + 1, b)})"

    return go(0, len(ks))


def wrap(name, term):
    lines, cur = [], f"def {name} : Tree :="
    for tok in re.sub(r"\n", " ", term).split(" "):
        if len(cur) + len(tok) > 118:
            lines.append(cur)
            cur = " "
        cur += " " + tok
    return "\n".join(lines + [cur])


def write(tm):
    row = re.search(r"^\| `" + tm + r"` \| (\S+) \| (\d+) \|", open(os.path.join(HOLD, "HALT_SIDE.md")).read(), re.M)
    side, n = row[1], int(row[2])
    sides, conf, ext = closure(tm, n)
    assert sides == side and side in "LR", (tm, sides, side)
    defs, by = [], collections.defaultdict(lambda: collections.defaultdict(set))
    for name, e in zip(("gramsL", "gramsR"), ext):
        defs.append(wrap(name, tree({code(k): {code(y) for y in v} for k, v in e.items()})))
    for l, q, h, r in conf:
        by[q, code(h)][code(l)].add(code(r))
    cases = []
    for (q, h), d in sorted(by.items()):
        name = f"conf{chr(65 + q)}{h}"
        defs.append(wrap(name, tree(d)))
        cases.append(f"    | .{chr(65 + q)}, {h} => {name}")
    folder = os.path.join(HOLD, tm, "lean")
    ns = re.search(r"^namespace (\S+)", open(os.path.join(folder, "Machine.lean")).read(), re.M)[1]
    good, bad = "exact ⟨d, h1, h2, h3, h⟩", "exact absurd a (by decide)"
    text = FILE.format(tm=tm, side={"L": "left", "R": "right"}[side], size=f"{len(conf):,}", n=n, ns=ns, m=n - 1,
                       defs="\n\n".join(defs), flag="true" if side == "R" else "false",
                       conf="\n".join(cases + ["    | _, _ => .e"]), lr=side.lower(),
                       cases="\n".join("  · " + (good if side == s else bad) for s in "RL"))
    open(os.path.join(folder, "Untouched.lean"), "w").write(text)
    sh = os.path.join(folder, "check.sh")
    s = open(sh).read()
    if "Untouched.lean" not in s:
        s, k = re.subn(r"^(\S*tools/lean/check\.sh \. .*?)\s*$", r"\1 Untouched.lean", s, flags=re.M)
        assert k == 1, (sh, k)
        open(sh, "w").write(s if s.endswith("\n") else s + "\n")
    print(tm, side, n, len(conf), len(text))


if __name__ == "__main__":
    for tm in sys.argv[1:]:
        write(tm)
