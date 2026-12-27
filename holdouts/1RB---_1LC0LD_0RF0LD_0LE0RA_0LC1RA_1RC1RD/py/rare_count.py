"""How often a start leaves the map, by counting.  lean/Rare.lean proves (`rare_tail`): among any 8^j values of n in a row from N on,
at most a share (12 k + 100)/N leaves the map within j passes, from tail X_k, Y_k, Z_k (k > 0) or 1 (k = 0, `rare`).

    python3 rare_count.py           # tail 1: every n below 40,000, followed until 2^40 times larger
    python3 rare_count.py tails     # long tails, whole blocks of 8^4 starts near the edge, against the bound
"""
import sys

from emap import step


def leaves(n, passes=None, stop=None, f="1", k=0):
    """True if the walk leaves the map within `passes` passes (or before n reaches `stop`)"""
    i = 0
    while passes is None or i < passes:
        if stop and n >= stop:
            return False
        o = step(f, k, n)
        if o is None:
            return True
        f, k, n = o
        i += 1
    return False


def small(top=40000):
    hits = [n for n in range(2, top) if leaves(n, stop=max(n, 64) << 40)]
    print(f"tail 1, n from 2 to {top - 1}: {len(hits)} leave the map: {hits}")


def tails(j=4):
    for f in "XYZ":
        for k in (1, 5, 20, 100, 400, 2000):
            w = 12 * k + 100
            row = []
            for m in (1, 2, 4, 16):
                c = sum(leaves(w * m + t, passes=j, f=f, k=k) for t in range(8**j))
                assert c * m <= 8**j, (f, k, m, c)
                row.append(f"{c} (bound {8**j // m})")
            print(f"{f}_{k}, blocks of {8**j} from {w} * 1, 2, 4, 16: " + ", ".join(row))


if __name__ == "__main__":
    (tails if sys.argv[1:] == ["tails"] else small)()
