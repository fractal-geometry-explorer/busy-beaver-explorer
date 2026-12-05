"""Writes ../lean/OneRules1.lean ... OneRulesN.lean (each under 1 MB) and ../lean/OneRules.lean, which imports them: the runs of the y = 1 (mod 3) regime and of the block phases (python3 gen_one.py).

Words: W = 110, V = 100, a level enc a b = W^a 11 V^b, a block B v m = 1011 W^v 11 V^m.  Every rule below is a
symbolic run proved by bbtools.symtm for all values of its variables.

* `ye0`..`ye2`, `ye1z`: a phase on the new front `p + 1` (after `oneCounter`) ends against the twin levels
  `(2, 0) (4, X)` and starts the second bouncer `S2`.
* `b21`, `b12`, `b12z`: one pass of the second bouncer (`S2` and `S1` alternate; the first W-run shrinks by 2).
* `bend`: the bouncer ends and the copy stage `Cp` starts.
* `cpx`: the copy stage's pass ends in state A at the first level, whatever follows (a carry).
* `cpC`, `cpBv`, `cpBz`: the carry comes back; signal C gives the next copy stage, Bv/Bz give `Cq`.
* `cqG2`, `cqG6`, `cq5_*`, `cq9_*`, `cq13_*`: `Cq` turns into a block front `cfg 0 (lv 0 y (blocks))`.
* `ab0`..`ab2`, `pz*`, `pf*`: a phase that ends on a block absorbs it into the front (and the small blocks
  `B 10 0`, `B 10 4` together with the block after them).
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../../tools/py"))
sys.path.insert(0, HERE)
from bbtools.symtm import prove, rules_file
from gen_tail import fix

M = "1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---"


def W(e): return f"(110)^{e}"
def V(e): return f"(100)^{e}"
def S2(a, b, c, d, T='T'): return f"0^inf C> 0 1 0 1 1 1 1 {W(a)} 1 1 1 1 {W(b)} 1 0 0 1 0 0 {W(c)} 1 1 {V(d)} {T}"
def S1(a, b, c, d, T='T'): return f"0^inf C> 0 1 0 1 1 1 1 {W(a)} 1 1 1 1 {W(b)} 1 1 1 1 1 1 1 0 0 {W(c)} 1 1 {V(d)} {T}"
def Cp(n, w, R): return f"0^inf C> 0 1 0 {W(n)} 1 0 0 1 0 0 {W(w)} 1 0 0 1 0 0 {R}"
def Cq(n, w1, R): return f"0^inf C> 0 1 0 {W(n)} 1 0 0 1 0 0 {W(w1)} 1 0 1 1 1 1 {R}"
def enc(a, b, R): return f"{W(a)} 1 1 {V(b)} {R}"
def B(v, m, R): return f"1 0 1 1 {W(v)} 1 1 {V(m)} {R}"
def lv(x, y, R): return f"{W(x)} 1 1 1 0 0 {V(y)} {R}"
def cfg0(T): return f"0^inf C> 0 1 0 1 1 1 1 {T}"
def twin(X, T): return f"{W(2)} 1 1 1 1 0 {W(3)} 1 1 {V(X)} {T}"
def front(x, r, T): return f"{W(x)} 1 1 1 0 0 {'1 0 0 ' * r}{T}"
LX = "0^inf 1 0 (010)^n 0 1 0 0 0 1 0 0 1 0 1 (001)^w+1 0 0 0 1 0 0 1 0"

RULES = []
for r, (b, c, d) in enumerate([(2, 10, 'X+34'), (4, 16, 'X+28'), (6, 22, 'X+22')]):
    RULES.append((f'ye{r}', cfg0(lv('x+4', r, twin('X+40', 'T'))), S2('x+4', b, c, d),
                  f"The phase on the new front ends with r = {r} against the twin levels; the second bouncer starts."))
RULES.append(('ye1z', cfg0(lv(0, 1, twin('X+40', 'T'))), S2(0, 4, 16, 'X+28'), "The same for the front 1."))
RULES.append(('b21', S2('a+4', 'b+2', 'c+2', 'd+8'), S1('a+2', 'b+4', 'c+10', 'd'), "Second bouncer, S2 to S1."))
RULES.append(('b12', S1('a+4', 'b+2', 'c+2', 'd+10'), S2('a+2', 'b+6', 'c+12', 'd'), "Second bouncer, S1 to S2."))
RULES.append(('b12z', S1(2, 'b+2', 'c+2', 'd+10'), S2(0, 'b+6', 'c+12', 'd'), "Second bouncer, the last S1."))
RULES.append(('bend', S2(0, 'b+2', 'c+2', 'd+20'), Cp(0, 'b+4', enc('c+6', 'd+16', 'T')),
              "The second bouncer ends: the copy stage starts."))
RULES.append(('cpx', Cp('n', 'w+2', 'R'), LX + ' A> R', "The copy stage's pass reaches the first level in state A."))
RULES.append(('cpC', LX + ' C> 1 F', Cp('n+2', 'w+2', '1 F'), "Signal C back: the next copy stage."))
RULES.append(('cpBv', LX + ' B> 1 0 (100)^m+1 F', Cq('n+2', 'w+1', enc(2, 'm', 'F')), "Signal Bv back."))
RULES.append(('cpBz', LX + ' B> 0 0 (100)^m+6 F', Cq('n+2', 'w+1', enc(6, 'm+1', 'F')), "Signal Bz back."))
for v0 in (2, 6):
    RULES.append((f'cqG{v0}', Cq('n+2', 'w+15', enc(v0, 'm+12', 'F')),
                  cfg0(lv(0, 'n+2', B(10, 'w+6', B(v0 + 4, 'm+9', 'F')))), "Cq becomes a block front."))
    RULES.append((f'cq5_{v0}', Cq('n+2', 5, enc(v0, 'm+12', 'F')), cfg0(lv(0, 'n+2', B(v0 + 18, 'm+3', 'F'))),
                  "Cq of width 6 becomes a block front."))
    RULES.append((f'cq9_{v0}', Cq('n+2', 9, enc(v0, 'm+12', 'F')), cfg0(lv(0, 'n+2', B(10, 0, B(v0 + 4, 'm+9', 'F')))),
                  "Cq of width 10 becomes a block front."))
    RULES.append((f'cq13_{v0}', Cq('n+2', 13, enc(v0, 'm+12', 'F')), cfg0(lv(0, 'n+2', B(10, 4, B(v0 + 4, 'm+9', 'F')))),
                  "Cq of width 14 becomes a block front."))
for r in range(3):
    RULES.append((f'ab{r}', cfg0(front('x+2', r, B('v+2', 'm+8', 'R'))), cfg0(lv('x+v+16', f'm+{r}', 'R')),
                  f"A phase end with r = {r} on a block: the block is absorbed into the front."))
    RULES.append((f'pz{r}', cfg0(front('x+2', r, B(10, 0, B('v+2', 'm+12', 'R')))), cfg0(lv('x+v+30', f'm+{2 + r}', 'R')),
                  f"The same on the block B 10 0 and the block after it, r = {r}."))
    RULES.append((f'pf{r}', cfg0(front('x+2', r, B(10, 4, B('v+2', 'm+12', 'R')))), cfg0(lv('x+v+34', f'm+{3 + r}', 'R')),
                  f"The same on the block B 10 4 and the block after it, r = {r}."))


def main(only=None):
    thms = []
    for name, st, en, doc in RULES:
        if only and name not in only:
            continue
        txt, fin = prove(M, name, st, en, doc=doc, rotate=True, count_first=True, max_seg=40, max_moves=400000)
        thms.append(fix(txt)); print(name, fin.steps, file=sys.stderr)
    # files under GitHub's recommended 1 MB: OneRules1.lean, OneRules2.lean, ... and OneRules.lean importing them
    parts, cur, size = [], [], 0
    for t in thms:
        if cur and size + len(t) > 800_000:
            parts.append(cur); cur, size = [], 0
        cur.append(t); size += len(t)
    parts.append(cur)
    for i, ts in enumerate(parts, 1):
        with open(os.path.join(HERE, f'../lean/OneRules{i}.lean'), 'w') as f:
            f.write(rules_file("Machine", "H112769", ts,
                               f"The y = 1 regime and the block phases (part {i} of {len(parts)}), generated by py/gen_one.py"))
    with open(os.path.join(HERE, '../lean/OneRules.lean'), 'w') as f:
        f.write("".join(f"import OneRules{i}\n" for i in range(1, len(parts) + 1)) +
                "\n/-! The y = 1 regime and the block phases, generated by py/gen_one.py (in parts under 1 MB). -/\n")
    print(len(parts), 'parts', file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv[1:] or None)
