"""Check the tail rule (py/tailinc.py) against a run, window by window.

usage:  gcc -O2 -o tailwin holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/c/tailwin.c
        ./tailwin MACHINE 20000000000 250000000 150000 > win.txt
        python3 holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/py/tailcheck.py win.txt

In each window it finds the count site of the tail: a pair of F positions P, P+2
(the two places where F turns at the right end of the middle counter): among the pairs visited equally often,
the one whose right side reads as the most digits. At each visit of P+2 the cells right of the head
start with a fixed stretch, then the tail. It reads the tail as digits (. X a b) and markers 0101 (|) from the
alignment that reads the most cells, and checks that between two visits the digits change by one, two or three applications of `inc`
(the same number all through a window), with the cells beyond them unchanged. In some windows the first one or two
digits are a phase that cycles on its own; there it checks that the digits after them change only by zero, one or
two applications of `inc`. Prints one line per window."""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tailinc import inc_marked as inc, DIGIT  # noqa: E402


def windows(fn):
    cur = None
    for line in open(fn):
        if line.startswith("W"):
            if cur:
                yield cur
            cur = (int(line.split()[1]), [])
        elif line.startswith("HALT"):
            print(line.strip())
        else:
            k, h, lo, tape = line.split()
            cur[1].append((int(k), int(h), int(lo), tape))
    if cur and cur[1]:
        yield cur


def power(w, k):
    for _ in range(k):
        w = inc(w)
    return w


def cut(x, y):
    """x equals y up to digits 0 appended at the right end."""
    return x.rstrip(".") == y.rstrip(".")


def fits(seq, rests, k, skip):
    ok = 0
    for a, b, ra, rb in zip(seq, seq[1:], rests, rests[1:]):
        if ra == rb and any(cut(power(a[skip:] + ".", j), b[skip:]) for j in ((k,) if not skip else (0, 1, 2))):
            ok += 1
    return ok


def parse(r, st):
    """Digits ('.', 'X', 'b', 'a') and markers ('|' for 0101) from cell st on; stops at the first cell that does not parse."""
    out, i = [], st
    while i + 3 <= len(r):
        if r[i:i + 3] in DIGIT and not (r[i:i + 4] == "0101" and r[i + 4:i + 7] not in DIGIT and r[i + 4:i + 8] != "0101"
                                            and i + 4 < len(r)):
            out.append(DIGIT[r[i:i + 3]]); i += 3
        elif r[i:i + 4] == "0101" and out:
            out.append("|"); i += 4
        else:
            break
    return "".join(out), i


def site(recs, P):
    """The digits read at the visits of P+2: (start, end) of the stretch of cells read as digits, and the right sides."""
    rights = [tape[h - lo:] for _, h, lo, tape in recs if h == P + 2]
    cp = 0
    while all(len(x) > cp for x in rights) and len({x[cp] for x in rights}) == 1:
        cp += 1
    best = None
    for off in range(3):
        st = cp + off
        parsed = [parse(r, st)[0] for r in rights]
        if all(parsed):
            score = min(len(x.split("|")[0]) for x in parsed)   # digits before the first marker
            if best is None or score > best[2]:
                best = (st, None, score)
    return best, rights


def analyse(recs):
    cnt = collections.Counter(h for _, h, _, _ in recs)
    pairs = [p for p in cnt if cnt[p] >= 8 and cnt.get(p + 2, 0) >= 8 and abs(cnt[p] - cnt[p + 2]) <= 2]
    if not pairs:
        return None
    # the count site of the tail: the pair whose right side reads as the most digits (then the rightmost)
    P = max(pairs, key=lambda p: ((site(recs, p)[0] or (0, 0, -1))[2], p))
    best, rights = site(recs, P)
    if best is None:
        return None
    st = best[0]
    seq, rests = [], []
    for r in rights:
        d, e = parse(r, st)
        seq.append(d); rests.append(r[e:].rstrip("0"))
    score = {(k, 0): fits(seq, rests, k, 0) for k in (1, 2, 3)}
    for skip in (1, 2):
        score[(0, skip)] = fits(seq, rests, 0, skip)
    (k, skip), ok = max(score.items(), key=lambda x: x[1])
    return dict(P=P, reads=len(seq) - 1, ok=ok, k=k, skip=skip, digits=len(seq[0].replace('|', '')) * 3, rest=bool(rests[0]), sample=seq[0])


def main():
    tot = good = 0
    for ws, recs in windows(sys.argv[1]):
        r = analyse(recs)
        if r is None:
            print(f"{ws:>14} no count site found")
            continue
        rule = f"{r['skip']} phase cells + inc^0..2" if r["skip"] else f"inc^{r['k']}"
        print(f"{ws:>14} site {r['P']:>4}: {r['ok']:>4}/{r['reads']:<4} reads fit {rule:<22} "
              f"{r['digits'] // 3:>2} digits{' + more cells' if r['rest'] else ''}  {r['sample']}")
        tot += 1
        good += r["ok"] == r["reads"]
    print(f"{good} of {tot} windows fit at every read")


if __name__ == "__main__":
    main()
