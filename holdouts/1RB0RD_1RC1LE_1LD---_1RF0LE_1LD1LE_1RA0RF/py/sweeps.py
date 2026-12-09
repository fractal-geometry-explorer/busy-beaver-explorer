"""Whole sweeps that stay in the low levels, proved in Lean for every length of the long blocks
(`tools/py/bbtools/symtm.py`).  The same script sits in the folders of 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD and
1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF (it picks its machine from the folder name); it is the script of
1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC with the machine, the state that extends the tape on the left, the period
and the number of long blocks as parameters.

usage: snapshots on stdin (lines "step D lo cells", one per sweep from sweep 1, as `c/raysim.cpp TM STEPS 1` prints
them; the D is the raysim's name of the state), then
    python3 py/sweeps.py FIRST COUNT < snaps.txt       writes lean/Sweeps.lean (or Sweeps1.lean, ... if larger than 1 MB) for the sweeps FIRST .. FIRST+COUNT-1

A sweep runs from the head's arrival at a new left cell (in state C for 1RB1LC_..., E for 1RB0RD_...) to the next
such arrival.  For each sweep the script takes the tape at its start, finds the stretches of alternating cells of
length >= 40, and writes each as `(w)^(n_i + c_i)` with w its first four cells and a fresh variable n_i (the cells
left over stay literal).  It runs the machine symbolically from `0^inf X> tape R` (R the unknown rest of the tape)
to the next arrival at a new left cell; when the run reaches R, the window is widened, up to NB long stretches; a
sweep that goes further (a carry into the higher levels) is not stated.  Every stated sweep is a theorem for all
values of the n_i, i.e. for every length of the long blocks with the same residues mod 4.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Blank, Config, TouchContext, NeedSplit, prove, rules_file, run  # noqa: E402

MACHINES = {  # machine: (namespace, its name of M's state D = the state that reaches a new left cell, period, max blocks)
    "1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD": ("H78071", "C", 32, 4),
    "1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF": ("H173888", "E", 32, 2),
}
M = os.path.basename(os.path.dirname(HERE))
if M not in MACHINES:
    M = os.environ["SWEEPS_M"]
NS, LEFTST, PER, NB = MACHINES[M]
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
    for nb, c0 in [(nb, c0) for nb in range(1, NB + 1) for c0 in (2, 4, 8, 16)]:
        toks, tail, names = statement(s, nb, c0)
        if toks is None:
            return None

        def attempt(t):
            start = f"0^inf {LEFTST}> {' '.join(toks + tail[:t])} R"
            try:
                fin = run(m, Config.parse(start), lambda x: x.state == 'ABCDEF'.index(LEFTST) and len(x.left) == 1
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
        name = f"sweep_{k % PER}"
        doc = (f"The sweep that starts the way sweep {k} of the run from blank tape starts (step {step:,}; sweeps "
               f"repeat their low levels with period {PER}, this is class {k % PER}).")
        r = sweep_theorem(name, s, doc)
        if r is None:
            print(f"sweep {k} (class {k % PER}): goes beyond long block {NB}, not stated")
            continue
        thm, nb, n = r
        print(f"sweep {k} (class {k % PER}): stated with {nb} long block(s), {n} steps")
        thms.append(thm)
        made.append(k % PER)
    doc = f"""# Whole sweeps of {M} in the low levels

The sweeps of classes {', '.join(map(str, made))} (sweep number mod {PER}) of one period of the low levels, each for
every length of the long blocks of alternating cells it crosses (the variables; the cells left over by a block's
length mod 4 are literal), and every tape beyond what it touches (`R`).  A sweep starts with the head in {LEFTST} on a new
cell at the left end and ends at the next such moment.  The other classes are the carries: their sweeps go past the
last long block stated, into the higher levels.

Generated by `py/sweeps.py` from symbolic runs (`tools/py/bbtools/symtm.py`); every proof is `rfl` steps, the
crossing lemmas `TM.cross_r`/`TM.cross_l` and `omega`, checked by Lean's kernel."""
    chunks, cur = [], []                 # keep every file under 1 MB: Sweeps.lean, or Sweeps1.lean, Sweeps2.lean, ...
    for t in thms:
        if cur and sum(map(len, cur)) + len(t) > 800_000:
            chunks.append(cur)
            cur = []
        cur.append(t)
    chunks.append(cur)
    names = ["Sweeps.lean"] if len(chunks) == 1 else [f"Sweeps{i + 1}.lean" for i in range(len(chunks))]
    for name, ch in zip(names, chunks):
        part = "" if len(chunks) == 1 else f"\n\n(Part {names.index(name) + 1} of {len(chunks)}: {name}.)"
        with open(os.path.join(HERE, "..", "lean", name), "w") as f:
            f.write(rules_file("Machine", NS, ch, doc + part))
    print("wrote", " ".join(names))


if __name__ == "__main__":
    main()
