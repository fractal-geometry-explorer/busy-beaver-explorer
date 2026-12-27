"""The left end of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB under the round map (27 December 2026).

After a completed leftward sweep the tape starts with 0 1 1 0 when the first piece had a = 0 mod 4, and with
0 1 1 0 1 0 1 0 when it had a = 2 mod 4; after that it is what left_sweep makes of the pieces in the bulk.

  python3 py/ends.py            exhaustive: start the automaton of py/bulkinv.py with these two prefixes, run the
                                cut-off rightward sweep on it, and list what it finishes by position: the first piece
                                (the left-end junk) and every piece after it
  python3 py/ends.py run [N]    every leftward-sweep tape of the run up to N steps (default 4*10^7) is accepted by the
                                automaton from these prefixes, up to how many cells before its right end

Claim (exhaustive over the abstraction of py/bulkinv.py): if the pieces in the bulk are in I0, the rightward sweep that
starts at the left end finishes one junk piece (0, 0) that is not counted, and then only pieces in I0 or with a odd.
Trust: our Python; not in Lean.  It does not show that the prefixes always come; `run` checks them on the run.
"""
import sys, collections
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import bulkinv as B

B.chain("LE0", [0, 1, 1, 0], "P0")
B.chain("LE2", [0, 1, 1, 0, 1, 0, 1, 0], "P2")
STARTS = ("LE0.0", "LE2.0")


def exhaustive(cap=4):
    """explore (automaton state, sweep state, number of finished pieces capped at cap) from both starts"""
    init = [((g, (), 0, 0), 0) for g in STARTS]
    seen = set(init); todo = list(init)
    first, bad, later = collections.Counter(), collections.Counter(), collections.Counter()
    while todo:
        (g, buf, a, k), idx = todo.pop()
        r = B.step_rs(buf, a, k)
        if r is not None:
            nb, na, nk, fin = r
            succ = [((g, nb, na, nk), fin)]
        else:
            succ = [((g2, buf + (c,), a, k), None) for c, g2 in B.gen[g]]
        for nxt, fin in succ:
            ni = idx
            if fin is not None:
                ni = min(idx + 1, cap)
                if idx == 0:
                    first[fin] += 1
                elif B.ok_piece(*fin) or (not isinstance(fin[0], tuple) and fin[0] % 2 == 1):
                    later[min(idx + 1, cap)] += 1
                else:
                    bad[(idx, fin)] += 1
            if (nxt, ni) not in seen:
                seen.add((nxt, ni)); todo.append((nxt, ni))
    print(f"product states: {len(seen)}")
    print(f"first piece finished from the left end: {dict(first)}")
    print(f"pieces finished after it that are outside I0 with a even: {sum(bad.values())}")
    assert set(first) == {(0, 0)} and not bad
    print("OK: from both left-end prefixes, every piece after the junk piece is in I0 or has a odd")


def accepted_upto(cells):
    cur = set(STARTS)
    for i, c in enumerate(cells):
        cur = {g2 for g in cur for cell, g2 in B.gen[g] if cell == c}
        if not cur:
            return i
    return len(cells)


def run(steps):
    from pairmap import completed_sweeps
    n, worst = 0, 0
    for side, t in completed_sweeps(steps):
        if side != 'L' or len(t) < 1000:
            continue
        n += 1
        cells = [int(c) for c in t]
        miss = len(cells) - accepted_upto(cells)
        worst = max(worst, miss)
    print(f"{n} leftward-sweep tapes of 1,000 cells or more up to {steps} steps: each is accepted from a left-end prefix"
          f" up to at most {worst} cells before its right end")
    assert worst < 400


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'run':
        run(int(float(sys.argv[2])) if len(sys.argv) > 2 else 40_000_000)
    else:
        exhaustive()
