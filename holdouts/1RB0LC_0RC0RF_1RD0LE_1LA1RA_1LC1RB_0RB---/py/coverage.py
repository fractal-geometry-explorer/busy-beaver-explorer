"""How much of the run from blank tape is made of the shift rules of lean/Rules.lean?

usage: python3 coverage.py [STEPS [START]]      (default 10^7 steps from state A)

START = D gives the run of the same-table partner 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC, seen in the mirror
(`lean/Mirror.lean`).

Runs the machine step by step.  Whenever the head stands at the start of one copy of a rule (state, head cell and the
word next to it), the copy's steps are counted as covered by that rule and skipped; the skip is the machine's own run,
so the count is exact.  Where two rules apply, the one with the longer word is taken.
Prints the share of steps covered, by rule.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
import rules  # noqa: E402
from bbtools.machine import Machine  # noqa: E402


def one_copy(m, a):
    """(state, direction, cells read relative to the head, steps of one copy) for a rule's start string."""
    toks = a.split()
    i = [k for k, t in enumerate(toks) if t.endswith(">")][0]
    st = toks[i][0]
    cell = toks[i + 1]
    if toks[i + 2].startswith("("):          # L S> a (w)^n R : rightwards
        w = toks[i + 2][1:toks[i + 2].index(")")]
        pat, off, end = cell + w, 0, len(w)
    else:                                    # L (w)^n S> a R : leftwards
        w = toks[i - 1][1:toks[i - 1].index(")")]
        pat, off, end = w + cell, -len(w), -len(w)
    tape = {off + k: int(c) for k, c in enumerate(pat)}
    pos, s, k = 0, st, 0
    while not (pos == end and s == st and k > 0):
        t = m.table["ABCDEF".index(s)][tape[pos]]
        tape[pos], pos, s, k = t[0], pos + t[1], "ABCDEF"[t[2]], k + 1
    return st, off, tuple(int(c) for c in pat), k


def main():
    limit = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7
    m = Machine.parse(rules.M)
    by_state = {}
    for name, a, _, _ in rules.all_rules():
        st, off, pat, k = one_copy(m, a)
        by_state.setdefault("ABCDEF".index(st), []).append((name, off, pat, k))
    for v in by_state.values():
        v.sort(key=lambda r: -len(r[2]))     # the longest word first: (110) before (10)
    N = 1 << 21
    tape = bytearray(2 * N)
    pos, st, t = N, "ABCDEF".index(sys.argv[2]) if len(sys.argv) > 2 else 0, 0
    cov = {}
    tab = m.table
    while t < limit:
        hit = None
        for name, off, pat, k in by_state.get(st, ()):
            if tuple(tape[pos + off:pos + off + len(pat)]) == pat:
                hit = (name, k)
                break
        n = hit[1] if hit else 1
        if hit:
            cov[hit[0]] = cov.get(hit[0], 0) + n
        for _ in range(n):
            tr = tab[st][tape[pos]]
            if tr is None:
                print("halt at step", t + 1)
                return
            tape[pos] = tr[0]
            pos += tr[1]
            st = tr[2]
            t += 1
    tot = sum(cov.values())
    print(f"{t} steps, {tot} in rule copies ({100 * tot / t:.2f}%)")
    for name, c in sorted(cov.items(), key=lambda x: -x[1]):
        print(f"  {name:22s} {c:12d}  {100 * c / t:6.2f}%")
    print("  rules never used:", ", ".join(n for n, *_ in rules.all_rules() if n not in cov) or "none")


if __name__ == "__main__":
    main()
