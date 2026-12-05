"""The closed language of J in the form the Coq proof (../coq/Eqv_R04.v) checks, written as Coq.

An abstract configuration is (state, head, the 3 cells left of the head, the 3 cells right of it), nearest first,
blank beyond the written part.  Every 4-cell window of each side, read outward, is in the list Lg or Rg.
The fixed point is computed from J's start and then checked exactly as `check` in Coq does.

usage: python3 coqcert.py check | coq
"""
import sys
from cert import J

Z4 = (0, 0, 0, 0)


def solve():
    Lg, Rg = {Z4, (2, 0, 0, 0)}, {Z4}
    start = (1, 0, (2, 0, 0), (0, 0, 0))
    S = {start}
    while True:
        size = (len(Lg), len(Rg), len(S))
        for (q, s, lw, rw) in list(S):
            t = J.get((q, s))
            if t is None:
                continue
            w, d, q2 = t
            if d == 1:
                Lg.add((w,) + lw)
                for g in [g for g in Rg if g[:3] == rw]:
                    S.add((q2, g[0], ((w,) + lw)[:3], g[1:]))
            else:
                Rg.add((w,) + rw)
                for g in [g for g in Lg if g[:3] == lw]:
                    S.add((q2, g[0], g[1:], ((w,) + rw)[:3]))
        if (len(Lg), len(Rg), len(S)) == size:
            return sorted(Lg), sorted(Rg), sorted(S)


def check(Lg, Rg, S):
    Ls, Rs, Ss = set(Lg), set(Rg), set(S)
    assert Z4 in Ls and Z4 in Rs and (1, 0, (2, 0, 0), (0, 0, 0)) in Ss
    for (q, s, lw, rw) in S:
        t = J.get((q, s))
        if t is None:
            assert (q, s) == (0, 1)
            continue
        w, d, q2 = t
        if d == 1:
            assert (w,) + lw in Ls
            assert all((q2, g[0], ((w,) + lw)[:3], g[1:]) in Ss for g in Rg if g[:3] == rw)
        else:
            assert (w,) + rw in Rs
            assert all((q2, g[0], g[1:], ((w,) + rw)[:3]) in Ss for g in Lg if g[:3] == lw)


def coq(Lg, Rg, S):
    def l(x):
        return "[" + ";".join(map(str, x)) + "]"
    out = ["Definition Lg : list (list nat) := [" + "; ".join(l(g) for g in Lg) + "].",
           "Definition Rg : list (list nat) := [" + "; ".join(l(g) for g in Rg) + "].",
           "Definition S : list (list nat) := ["]
    keys = [l((q, s) + lw + rw) for (q, s, lw, rw) in S]
    for i in range(0, len(keys), 6):
        out.append("  " + "; ".join(keys[i:i + 6]) + (";" if i + 6 < len(keys) else ""))
    out.append("]%nat.")
    return "\n".join(out)


if __name__ == "__main__":
    Lg, Rg, S = solve()
    check(Lg, Rg, S)
    if sys.argv[1:] == ["coq"]:
        print(coq(Lg, Rg, S))
    else:
        print("Lg %d windows, Rg %d windows, %d abstract configurations; closed" % (len(Lg), len(Rg), len(S)))
