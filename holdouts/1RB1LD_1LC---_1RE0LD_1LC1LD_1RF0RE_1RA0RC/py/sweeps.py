"""Whole sweeps of 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC that stay in the low levels, proved in Lean for every
length of the long blocks (`tools/py/bbtools/symtm.py`).

usage: c/leftsnaps-like snapshots on stdin (lines "step D lo cells", e.g. from `raysim STEPS 1`), then
    python3 py/sweeps.py FIRST COUNT < snaps.txt       writes lean/Sweeps.lean for the sweeps FIRST .. FIRST+COUNT-1

A sweep runs from the head's arrival at a new left cell in D to the next such arrival.  For each sweep the script
takes the tape at its start, finds the stretches of alternating cells of length >= 40 in the part of the tape the
sweep can touch, and writes each as `(w)^(n_i + c_i)` with w its first four cells and a fresh variable n_i (the
cells left over stay literal).  It runs the machine symbolically from `0^inf D> tape R` (R the unknown rest of the
tape) to the next arrival at a new left cell in D; when the run reaches R, the window is widened, up to the third
long stretch; a sweep that goes further (a carry into the irregular high part) is not stated.  Every stated sweep
is a theorem for all values of the n_i, i.e. for every length of the long blocks with the same residues mod 4.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Blank, Config, TouchContext, NeedSplit, prove, rules_file, run  # noqa: E402

M = "1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC"
NS = "H5380"
MINLEN = 40
VARS = "abcdefgh"


def alt_stretches(s, lo, hi):
    """Maximal alternating stretches of s[lo:hi] of length >= MINLEN, as (start, end) half-open."""
    out, i = [], lo
    while i < hi:
        j = i
        while j + 1 < hi and s[j + 1] != s[j]:
            j += 1
        if j + 1 - i >= MINLEN:
            out.append((i, j + 1))
        i = j + 1
    return out


def statement(s, nblocks, c0=2):  # -> (tokens up to the last long block, the literal cells after it, variables)
    """The symbolic start tape for the first nblocks long stretches of s (s[0] is the head's cell)."""
    st = alt_stretches(s, 0, len(s))[:nblocks]
    if len(st) < nblocks:
        return None, None, None
    end_window = st[-1][1] + 60 if nblocks < len(alt_stretches(s, 0, len(s))) else len(s)
    end_window = min(end_window, len(s))
    toks, pos, names = [], 0, []
    for k, (a, b) in enumerate(st):
        toks += list(s[pos:a])
        q, r = divmod(b - a, 4)
        v = VARS[k]
        names.append(v)
        toks.append(f"({s[a:a + 4]})^{v}+{min(c0, q)}")   # the run has n_i = q - c0; the theorem holds for every n_i
        toks += list(s[a + 4 * q:b])
        pos = b
    return toks, list(s[pos:end_window]), names


def sweep_theorem(name, s, doc_prefix):
    m = Machine.parse(M)
    for nb, c0 in [(nb, c0) for nb in (1, 2, 3) for c0 in (2, 4, 8, 16)]:
        toks, tail, names = statement(s, nb, c0)
        if toks is None:
            return None

        def attempt(t):
            start = f"0^inf D> {' '.join(toks + tail[:t])} R"
            try:
                fin = run(m, Config.parse(start), lambda x: x.state == 3 and len(x.left) == 1
                          and isinstance(x.left[0], Blank) and not x.steps.is_zero(), max_moves=20000)
            except (TouchContext, NeedSplit):
                return None
            return start, fin

        if attempt(len(tail)) is None:
            continue
        lo_, hi_ = 0, len(tail)          # the fewest literal cells after the last block that the sweep needs
        while lo_ < hi_:
            mid = (lo_ + hi_) // 2
            if attempt(mid) is None:
                lo_ = mid + 1
            else:
                hi_ = mid
        start, fin = attempt(lo_)
        doc = (f"{doc_prefix} Its {len(names)} long block{'s' if len(names) > 1 else ''} of alternating cells "
               f"{'are' if len(names) > 1 else 'is'} written with the count{'s' if len(names) > 1 else ''} "
               f"{', '.join(names)} (four cells a unit, plus a constant); the theorem holds for all of them.")
        thm, _ = prove(M, name, start, repr(fin), doc=doc, count_first=True, max_seg=20, max_moves=20000)
        return thm, nb, fin.steps
    return None


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    snaps = []
    for line in sys.stdin:
        p = line.split()
        if len(p) == 4 and p[1] == "D":
            snaps.append((int(p[0]), p[3]))
    thms, made = [], []
    for k in range(first, first + count):
        step, s = snaps[k - 1]
        name = f"sweep_{k % 32}"
        doc = (f"The sweep that starts the way sweep {k} of the run from blank tape starts (step {step:,}; sweeps "
               f"repeat their low levels with period 32, this is class {k % 32}).")
        r = sweep_theorem(name, s, doc)
        if r is None:
            print(f"sweep {k} (class {k % 32}): goes beyond the third long block, not stated")
            continue
        thm, nb, n = r
        print(f"sweep {k} (class {k % 32}): stated with {nb} long block(s), {n} steps")
        thms.append(thm)
        made.append(k % 32)
    doc = f"""# Whole sweeps of 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC in the low levels

The sweeps of classes {', '.join(map(str, made))} (sweep number mod 32) of one period of the low levels, each for
every length of the long blocks of alternating cells it crosses (the variables; the cells left over by a block's
length mod 4 are literal), and every tape beyond what it touches (`R`).  A sweep starts with the head in D on a new
cell at the left end and ends at the next such moment.  The other classes are the carries: their sweeps go into the
irregular high part of the tape.

Generated by `py/sweeps.py` from symbolic runs (`tools/py/bbtools/symtm.py`); every proof is `rfl` steps, the
crossing lemmas `TM.cross_r`/`TM.cross_l` and `omega`, checked by Lean's kernel."""
    with open(os.path.join(HERE, "..", "lean", "Sweeps.lean"), "w") as f:
        f.write(rules_file("Machine", NS, thms, doc))


if __name__ == "__main__":
    main()
