"""Check reset_sim.py against direct simulation on random digit lists [1, d2, ..., dk, 1].

Compiles dsim.c (a plain C simulator of the machine) into a temporary directory, runs one reset directly from
each random list, and compares the digit list at the next left-end visit with reset_sim.reset_runs.  Lists whose
model run uses a case marked untested in reset_sim.py are counted apart (the model is not claimed for them; some
of them halt).

usage: python3 reset_check.py SEED COUNT MAXDIGIT MAXLEN [EVENT,...]
       python3 reset_check.py 1 300 8 5                      # all lists
       python3 reset_check.py 3 60 10 8 P-on-P-resume-P,P-on-P-resume-Pm,P-on-P-on-P   # only lists using these
"""
import collections
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from reset_sim import reset_runs, Odd, UNTESTED  # noqa: E402

TMP = tempfile.mkdtemp()
BIN = os.path.join(TMP, "dsim")
subprocess.run(["gcc", "-O2", "-o", BIN, os.path.join(HERE, "dsim.c")], check=True)


def tape(ds):
    return "11" + "011" + "".join("0011" + "011" * (d - 1) for d in ds[1:])


def direct(ds, limit=10 ** 10):
    o = subprocess.run([BIN, str(limit)], input=tape(ds), capture_output=True, text=True).stdout.split()
    if o[0] in ("HALT", "LIMIT", "OOB"):
        return o[0], o[1:]
    lax = re.match(r"((?:011)*)", o[1][5:]).group(1)
    if lax:   # x's before the first digit: D is at the left end but the tape is not in digit form
        return int(o[0]), ["x^%d" % (len(lax) // 3)]
    return int(o[0]), [1] + [1 + len(g) // 3 for g in re.findall(r"0011((?:011)*)", o[1][5:])]


def model(ds):
    r, ph, ev = reset_runs([[d, 1] for d in ds[1:-1]])
    out = []
    for d, k in r:
        out += [d] * k
    return out, {e[0] for e in ev}


def main():
    seed, count, maxd, maxl = map(int, sys.argv[1:5])
    want = set(sys.argv[5].split(",")) if len(sys.argv) > 5 else None
    random.seed(seed)
    st = collections.Counter()
    n = tries = 0
    while n < count and tries < 10 ** 6:
        tries += 1
        ds = [1] + [random.randint(2, maxd) for _ in range(random.randint(1, maxl))] + [1]
        try:
            m, kinds = model(ds)
        except Odd:
            m, kinds = None, {"untested"}
        if want and not (kinds & want) or want and kinds & (UNTESTED | {"untested"}):
            continue
        n += 1
        steps, d = direct(ds)
        if kinds & (UNTESTED | {"untested"}):
            st["untested case" + (" (halts)" if steps == "HALT" else "")] += 1
            continue
        if d == m:
            st["match"] += 1
        else:
            st["MISMATCH"] += 1
            print("MISMATCH", ds, "model", m, "direct", steps, d, sorted(kinds))
        for k in kinds:
            st["  used " + k] += 1
    for k in sorted(st):
        print(k, st[k])
    return st["MISMATCH"] == 0


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
