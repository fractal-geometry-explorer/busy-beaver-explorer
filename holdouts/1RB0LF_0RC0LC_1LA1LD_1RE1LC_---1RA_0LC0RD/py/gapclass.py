"""The remainder mod 22 that every gap between two walls keeps (lean/Classes.lean), and which ones a halt needs.

python3 py/gapclass.py halting CC SUM          CC: the compiled c/crowdclosure.cpp.  The remainder triples of the
                                               halting groups of four walls with gaps adding up to at most SUM blocks
python3 py/gapclass.py run CC SUM DUMP FIRST LOGVISITS     how often the run of py/jumprun.py meets these triples
"""

import collections, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import WALLS, WIDX, from_string

OFF = [0, 2, -5, 2, -3, -3, -8, -8, -8, -15]  # off in lean/Classes.lean


def gap_class(left, blocks, right):
    """digits of the two walls and the blocks of w between them"""
    return (len(WALLS[left]) + 7 * blocks - OFF[right] + OFF[left]) % 22


def halting(cc, most):
    """remainder triples (left to right) of the halting groups, with the number of groups"""
    jobs = [[cc, "4", str(s), "0", "1", "1000000"] for s in range(most + 1)]
    with ThreadPoolExecutor(os.cpu_count()) as ex:
        outs = list(ex.map(lambda j: subprocess.run(j, capture_output=True, text=True, check=True).stdout, jobs))
    res = collections.Counter()
    for m in re.finditer(r"digits (\d{4}) gaps (\d+) (\d+) (\d+)", "".join(outs)):
        d, g = [int(x) for x in m[1]], [int(m[i]) for i in (2, 3, 4)]
        res[tuple(gap_class(d[i], g[i], d[i + 1]) for i in range(3))] += 1
    return res


def run(danger, dump, first, logv):
    import jumprun

    a = jumprun.Acc(from_string(jumprun.lines(dump, first)[first]), first)
    last, made, met, births, triples = None, 0, [], collections.Counter(), collections.Counter()
    while a.p < 10**logv:
        a.step()
        if any(x not in WIDX for x in a.lit[1:]):
            continue  # a merge or birth is under way
        d = [WIDX[x] for x in a.lit[1:]]  # nearest wall first
        now = [gap_class(d[k + 1], a.n[k + 1], d[k]) for k in range(len(d) - 2, -1, -1)]
        if now == last:
            continue
        if last is not None and len(now) == len(last) + 1 and now[:-1] == last:
            births[now[-1]] += 1
        new = collections.Counter(zip(now, now[1:], now[2:]))
        for t in (new - triples).elements():
            made += 1
            if t in danger:
                met.append(t)
        last, triples = now, new
    print(f"{a.p:.1e} visits, {len(a.lit) - 1} walls; new walls by remainder of their gap: {dict(sorted(births.items()))}")
    print(f"{made} new triples, {len(met)} of them on the list; expected by chance {made * len(danger) / 22**3:.1f}")
    print(*met)


if __name__ == "__main__":
    danger = halting(sys.argv[2], int(sys.argv[3]))
    print(f"{sum(danger.values())} halting groups, {len(danger)} of {22**3} remainder triples")
    if sys.argv[1] == "run":
        run(danger, sys.argv[4], int(sys.argv[5]), int(sys.argv[6]))
    else:
        for t, n in sorted(danger.items()):
            print(*t, n)
