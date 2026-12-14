"""Does every excursion of a Turing machine to the right of a wall end?  Search for a far-end potential.

Configuration: W u q> v E. W is a wall on the left: the excursion ends when the head moves onto it (or the
machine halts). On the right, E is either a second wall (--bounded: the run also ends when the head moves
onto it, the tape length is fixed) or blank tape (default: the head may extend the word).

The proof shape (prove_far_staged in srsrank.py) needs Phi >= 0 that never increases and drops on every
step touching the last cell before E. In the blank case an infinite run would extend the word only
finitely often (each extension touches the end), and a run of least final size that never again touches
its last cell is a run of a smaller configuration: a contradiction. In the bounded case this is
DeepMind's induction on the length (PR 108, termINT16).

usage: python3 tm_excursion.py TNF k [--bounded] [--per P] [--dual] [--exhaust N]
  --per P     let the weights also see the distance to the end mod P
  --dual      if some end-touching step cannot be made strict, print the LP's Farkas certificate:
              a weighted cycle of local steps whose potential change is forced to be 0
  --exhaust N run every configuration with at most N cells and report runs that do not end
"""
import argparse, os, sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srsrank import Prob, prove_far_staged


def parse(tnf):
    T = {}
    for qi, g in enumerate(tnf.split("_")):
        for y in (0, 1):
            s = g[3 * y:3 * y + 3]
            if s[2] in "ABCDEF":
                T[("ABCDEF"[qi], y)] = (int(s[0]), s[1], s[2])
    return T


def rules(T, bounded):
    R, names = [], []
    for (q, a), (b, d, q2) in sorted(T.items()):
        ends = [False] if bounded or a == 1 else [False, True]    # True: the head reads blank (E)
        for e in ends:
            rd = ['E'] if e else [a]
            tag = f"{q}{a}{'e' if e else ''}"
            if d == 'R':
                R.append((q, [], rd, q2, [b], ['E'] if e else [])); names.append(tag)
            else:
                for x in (0, 1):
                    R.append((q, [x], rd, q2, [], [x, b] + (['E'] if e else []))); names.append(f"{tag}/{x}")
    return R, names


def exhaust(T, N, bounded):
    bad = 0
    for n in range(1, N + 1):
        worst = 0
        for bits in range(1 << n):
            w = [(bits >> i) & 1 for i in range(n)]
            for p in range(n + 1 if not bounded else n):
                for q in "ABCDEF":
                    tape, pos, s, t = w[:], p, q, 0
                    while pos >= 0 and (pos < len(tape) or not bounded) and t < 10 ** 5:
                        if pos == len(tape):
                            tape.append(0)
                        if (s, tape[pos]) not in T:
                            break
                        b, d, s = T[(s, tape[pos])]
                        tape[pos] = b
                        pos += 1 if d == 'R' else -1
                        t += 1
                    bad += t >= 10 ** 5
                    worst = max(worst, t)
        print(f"  {n} cells: longest run {worst} steps; runs over 10^5 steps so far: {bad}")


def dual(p, names, target):
    vars_ = {}
    for _, d, _e in p.inst:
        for v in d:
            vars_.setdefault(v, len(vars_))
    A = lil_matrix((len(vars_), len(p.inst)))
    for j, (_, d, _e) in enumerate(p.inst):
        for v, c in d.items():
            A[vars_[v], j] += c
    res = linprog(np.ones(len(p.inst)), A_ub=-A.tocsr(), b_ub=np.zeros(len(vars_)),
                  A_eq=np.eye(1, len(p.inst), target), b_eq=[1], bounds=[(0, None)] * len(p.inst), method='highs')
    if res.status != 0:
        print("no certificate (the step can be made strict alone)")
        return
    print(f"Farkas certificate for {names[p.inst[target][0]]}: {sum(res.x > 1e-9)} local steps")
    for j in np.argsort(-res.x):
        if res.x[j] < 1e-9:
            break
        ri, d, e = p.inst[j]
        before = [v for v, c in d.items() if c < 0 and v[0] == 'H'][0]
        print(f"  {res.x[j]:.3f}  {names[ri]:6s} {'touches the end' if e else '':16s} from {before}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tnf"); ap.add_argument("k", type=int)
    ap.add_argument("--bounded", action="store_true"); ap.add_argument("--per", type=int, default=1)
    ap.add_argument("--dual", action="store_true"); ap.add_argument("--exhaust", type=int, default=0)
    a = ap.parse_args()
    T = parse(a.tnf)
    if a.exhaust:
        exhaust(T, a.exhaust, a.bounded)
    R, names = rules(T, a.bounded)
    p = Prob(list("ABCDEF"), [0, 1], 'W', 'E', R, a.k, a.per)
    print(f"{'bounded' if a.bounded else 'blank'} right end, k = {a.k}, period {a.per}: "
          f"{len(R)} rules, {len(p.inst)} instances")
    st = prove_far_staged(p)
    if st is None and a.dual and getattr(p, '_left', None):
        dual(p, names, p._left[0])


if __name__ == "__main__":
    main()
