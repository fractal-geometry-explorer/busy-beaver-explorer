"""Write lean/Cross1.lean and lean/Cross2.lean (two halves, each under 1 MB; lean/Cross.lean imports both): the starts of a rebuild and the crossings of its reading, proved along the symbolic run of
tools/py/bbtools/symtm.py.  See ReadWalk.lean for the automaton they make up (and py/model14.py's notes).

K1 configuration: `L enc(T) 1 enc(A) 0 D> H V` (the junction `1`, A aligned with the gap), Jt: junction `10`.
Headers 0110101 a 1 b 1 named by the flags ab.  s(00) = 11 01 11, s(10) = 11 11 11 (three digits of V).

usage: python3 gen_cross.py            writes the two files and py/cross_manifest.json
       python3 gen_cross.py NAME...    only these lemmas, to stdout
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove

M = "1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE"
H = {"00": "0110101 0101", "01": "0110101 0111", "10": "0110101 1101", "11": "0110101 1111"}
S = {"00": "11 01 11", "10": "11 11 11"}
D = {0: "000", 1: "100"}
DV = {0: "11", 1: "01"}
SPECS = []
# starts (V = 0: n digits 11 and the end mark)
SPECS.append(("st_eat1", f"L 0 D> {H['11']} (11)^n 1 0^inf", f"L 1 0 D> {H['00']} (01)^n 1 0^inf"))
SPECS.append(("st_eat0", f"L 000 (100)^k 0 D> {H['10']} (11)^n 1 0^inf", f"L 1 (000)^k 000 0 D> {H['00']} (01)^n 1 0^inf"))
SPECS.append(("st_copy0", f"L 000 (100)^k 0 D> {H['00']} (11)^n 1 0^inf", f"L 10 (000)^k 0 D> {H['10']} (01)^n 01 1 0^inf"))
SPECS.append(("st_copy1", f"L 100 (000)^z 000 (100)^k 0 D> {H['01']} (11)^n 1 0^inf", f"L 10 (000)^z 100 (000)^k 0 D> {H['11']} (01)^n 01 1 0^inf"))
for f in ("00", "10"):
    for x in (0, 1):
        SPECS.append((f"cr_odd_{f}_{x}", f"L 100 (000)^z 000 (100)^j {D[x]} 1 (100100)^i 100 0 D> {H[f]} R",
                      f"L 10 (000)^z 100 (000)^j 0 D> {H['0' + str(x)]} {DV[x]} (010101)^i {S[f]} R"))
    SPECS.append((f"cr_a_{f}", f"L 100 000 1 (100100)^i 0 D> {H[f]} R", f"L 1 0 D> {H['10']} (010101)^i {S[f]} R"))
    SPECS.append((f"cr_b_{f}", f"L 100 (000)^z 000 000 1 (100100)^i 100100 0 D> {H[f]} R",
                  f"L 1 (000)^z 100 0 D> {H['10']} 11 (010101)^i 0101 {S[f]} R"))
    for y in (0, 1):
        SPECS.append((f"cr_cd_{f}_{y}", f"L 100 (000)^z 000 (100)^j {D[y]} 100 1 (100100)^i 0 D> {H[f]} R",
                      f"L 10 (000)^z 100 (000)^j 0 D> {H['1' + str(1 - y)]} 11 (010101)^i {S[f]} R"))
SPECS.append(("cr_b0_00", f"L 100 (000)^z 000 000 1 0 D> {H['00']} R", f"L 1 (000)^z 100 0 D> {H['10']} 01 11 11 R"))
SPECS.append(("cr_b0_10_odd", f"L 100 (000)^z 000 000 1 0 D> {H['10']} 01 R", f"L 1 (000)^z 100 0 D> {H['10']} 01 01 01 11 R"))
SPECS.append(("cr_b0_10_even", f"L 100 (000)^z 000 000 1 0 D> {H['10']} (11)^m+1 01 R", f"L 1 (000)^z 100 0 D> {H['10']} 01 01 01 (01)^m+1 11 R"))

import re
from bbtools.symtm import ProofError


def subst(spec, var, case):
    """case 0: drop the runs of var (constant offsets expanded); case 1: var -> var+1"""
    def rep(m):
        body, v, k = m.group(1), m.group(2), int(m.group(3) or 0)
        if v != var: return m.group(0)
        if case == 0: return " ".join([body] * k)
        return f"({body})^{var}+{k + 1}"
    out = re.sub(r"\(([01]+)\)\^([a-z])(?:\+(\d+))?", rep, spec)
    return " ".join(out.split())


def prove_split(name, s, e, cases=(), depth=0):
    """[(name, cases, lean text)], splitting on NeedSplit"""
    try:
        t, fr = prove(M, name, s, e, doc=f"`{s}` --> `{e}`", rotate=True, max_seg=30, count_first=True)
        return [(name, cases, t)]
    except ProofError as err:
        m = re.search(r"NeedSplit: \(([01]+)\)\^([a-z])", str(err))
        if not m or depth > 4: raise
        var = m.group(2)
        out = []
        for c in (0, 1):
            out += prove_split(f"{name}_{var}{'0S'[c]}", subst(s, var, c), subst(e, var, c), cases + ((var, c),), depth + 1)
        return out


if __name__ == "__main__":
    import json
    want = set(sys.argv[1:])
    out = []; man = []
    for name, s, e in SPECS:
        if want and name not in want: continue
        s = " ".join(s.split()); e = " ".join(e.split())
        for nm, cs, t in prove_split(name, s, e):
            out.append(t); man.append((name, nm, cs))
            print(f"-- {nm}: proved", file=sys.stderr)
    head = ("import Machine\n\n/-! Starts and crossings of the reading, written by py/gen_cross.py (used by ReadWalk.lean "
            "through Cross.lean). -/\n\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n\nnamespace H14216\n\nopen TM\n\n")
    body = lambda ts: head + "".join(t + "\n" for t in ts) + "end H14216\n"
    if want: print(body(out))
    else:
        half = sum(map(len, out)) // 2; acc = 0; k = 0
        while acc < half: acc += len(out[k]); k += 1
        for i, part in ((1, out[:k]), (2, out[k:])):
            open(os.path.join(HERE, "..", "lean", f"Cross{i}.lean"), "w").write(body(part))
    json.dump(man, open(os.path.join(HERE, "cross_manifest.json" if not want else "/tmp/cross_manifest_part.json"), "w"))
