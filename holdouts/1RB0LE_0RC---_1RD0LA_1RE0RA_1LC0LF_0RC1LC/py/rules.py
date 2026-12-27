#!/usr/bin/env python3
"""The bounce of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC as a hand-written rule table.

Unlike bsim.py, which learns its windows from the machine, every rule here is written out with its
parameters.  `check` runs the table next to the machine and reports every bounce the table does not
cover; a covered bounce whose prediction differs from the machine stops the run.

The wall at a right-end moment is the list of its blocks of 1s (single 0s between them, the final 11
left out).  Each block is one token:

    block 4a+1  ->  the value a   (so a lone 1 is the value 0)
    block 4S+2  ->  the marker <S>
    other       ->  [length]      (only at the left end and in the first few bounces)

Counting places from the right end, the last token is on a value place, the one before it on a
separator place, and so on.  A wall is regular when every value place holds a value >= 1 and every
separator place holds 0.  The rightmost token that breaks this is the active one, and the bounce is
decided there:

    merge        a 0* 0 c        ->  a+c                   + 0 1    (0 on a value place; a may be a marker)
    shift        a 0 b* c        ->  a+1, 0^(2b-1), c-1    + 0 1    (b >= 1 on a separator place)
    push         x b* c          ->  x 0 1, 0^(2b-1), c-1           (x >= 1; the head goes on to the next
                                                                     break on the left, in the same bounce)
    marker step  x <S>* c        ->  <x>, 0^(2S), c-1      + 0 1    (marker on a separator place)
    end step     W 0 0*          ->  W 1                            (0 on the last place)
    turn         W c 0 <0>*      ->  bounce(W c+1), 0 0             (marker <0> on the last place)
    flip         0 H <S>* 0 V    ->  whole wall, see flip()         (marker on a value place, V regular,
                                                                     the left part H regular as well)
    left bounce  H c 0 <S>* 0 V  ->  see left_bounce()              (the same, but H has a break)

`+ 0 1` is the pair every ordinary bounce appends at the right end.  In a flip every value v with the
separator after it becomes 1 0 followed by v-1 pairs 0 0, and the wall ends in <0>.  In a left bounce the
value before the marker grows by 2, the marker moves on, and the left part H makes one bounce of its own by
merge, shift or marker step: H is a slower wall whose right end is the marker.

Without a separator before the marker the left part bounces twice.  The blank left of the tape is a block of
length 0, so merge and shift also hold at the left end.

After bounce 13 the table covers every bounce of the real run that was checked.  It is not total on all
walls: some walls with several markers next to each other make the machine halt (c/haltwalls.c).

Usage:  rules.py check STEPS      e.g. rules.py check 3e9  (about two minutes)
        rules.py sample SECONDS BOUNCES   let bsim.py run for SECONDS, then check the next BOUNCES bounces
        rules.py show FROM TO     print the walls of bounces FROM..TO with the rule used
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bsim  # noqa: E402

MARK = 1_000_000          # the marker <S> is stored as MARK + S, a block [n] as -n


def tok(b):
    return b // 4 if b % 4 == 1 else (MARK + b // 4 if b % 4 == 2 else -b)


def blk(t):
    return 4 * t + 1 if 0 <= t < MARK else (4 * (t - MARK) + 2 if t >= MARK else -t)


def show(ts):
    return " ".join(str(t) if 0 <= t < MARK else (f"<{t - MARK}>" if t >= MARK else f"[{-t}]") for t in ts)


def active(t, below=None):
    """(index, on a value place?) of the rightmost token that breaks the regular pattern, or (None, None).
    With `below`, only the tokens left of that index are looked at."""
    start = len(t) - 1 if below is None else below - 1
    value_place = (len(t) - 1 - start) % 2 == 0
    for i in range(start, -1, -1):
        x = t[i]
        if value_place:
            if not 1 <= x < MARK:
                return i, True
        elif x != 0:
            return i, False
        value_place = not value_place
    return None, None


def add(a, c):
    """The block a made longer by 4c cells; a = None is the blank left of the tape, a block of length 0."""
    if a is None:
        return -4 * c
    return a + c if a >= 0 else a - 4 * c


def F(v):
    """What a flip makes of the value v and the separator after it."""
    return [1, 0] + [0, 0] * (v - 1)


def flip_right(S, V):
    """What a flip makes of the marker <S> and the regular values V right of it."""
    if S >= 1:
        out = [MARK, 0] + [0, 0] * (S - 1)
    else:                                          # <0> takes the first value: its 1 becomes <1>
        out = F(V[0])
        out[0] = MARK + 1
        V = V[1:]
    return out + [x for v in V for x in F(v)] + [MARK]


def flip(t, i):
    """t[i] is a marker on a value place and everything to its right is regular.  The part left of it may hold
    further markers: it is then flipped by the same rule, one level down."""
    H, S, V = t[:i], t[i] - MARK, t[i + 2::2]
    if i >= 2 and H[-1] == 0 and 0 <= H[-2] < MARK and active(H[:-2] + [1])[0] is not None:
        # H has a break. If that is a marker of its own which sends the head on to be flipped there (or the
        # block [4k] at the left end), the flip goes through both levels.
        c = H[-2]
        if not c and (len(H) < 3 or H[-3] != 0):    # a separator which is not 0: not in the table
            return None
        W = H[:-1] if c else H[:-3]
        if not W or active(W)[0] is None:
            return None
        r = rule(W)
        if r is None or r[0] not in ("flip", "left bounce, flip"):
            return None
        return r[1][:-1] + ([0, 0] if c else [1, 0]) + flip_right(S, V)
    if len(H) % 2 == 0 or H[0] != 0:
        return None
    vals, seps = H[1::2], H[2::2]
    if any(x != 0 for x in seps) or any(not 0 <= v < MARK for v in vals) or any(v == 0 for v in vals[:-1]):
        return None                      # the left part has a break of its own: not in the table yet
    out = [0]
    cancel = bool(vals) and vals[-1] == 0          # H ends in 0 0: that pair goes, a 1 0 comes
    for v in (vals[:-1] if cancel else vals):
        out += F(v)
    out += [1, 0] if cancel else [0, 0]
    return out + flip_right(S, V)


def rule(t, below=None):
    """(name, wall after the bounce) or None when the table has no rule for this wall.
    `below` is used by the push rule: the head goes on to the next break left of that index."""
    i, vp = active(t, below)
    if i is None:                                 # a regular wall without a marker: every value is flipped
        if below is not None or len(t) % 2 or not t or t[0] != 0:
            return None
        return "flip", [0] + [x for v in t[1::2] for x in F(v)] + [MARK]
    n, v = len(t), t[i]
    if below is None:
        if vp and v == 0 and i == n - 1 and i >= 1 and t[i - 1] == 0:
            return "end step", t[:-2] + [1]
        if vp and v == MARK and i == n - 1 and i >= 2 and t[i - 1] == 0 and 1 <= t[i - 2] < MARK:
            r = rule(t[:i - 2] + [t[i - 2] + 1])
            if r is None or r[0] not in LOCAL:
                return None
            return "turn", r[1] + [0, 0]
    if vp and v == 0 and i + 2 < n and 1 <= t[i + 2] < MARK:
        a, c = t[i - 1] if i else None, t[i + 2]
        return "merge", t[:max(i - 1, 0)] + [add(a, c)] + t[i + 3:] + [0, 1]
    if not vp and 1 <= v < MARK and i >= 1 and i + 1 < n and t[i - 1] == 0:
        a, c = t[i - 2] if i >= 2 else None, t[i + 1]
        if 1 <= c < MARK:
            return "shift", t[:max(i - 2, 0)] + [add(a, 1)] + [0] * (2 * v - 1) + [c - 1] + t[i + 2:] + [0, 1]
    if not vp and 1 <= v < MARK and i >= 1 and i + 1 < n and 1 <= t[i - 1] < MARK and 1 <= t[i + 1] < MARK:
        # push: x b* c -> x 0 1, 0^(2b-1), c-1, and the head goes on to the next break on the left
        r = rule(t[:i] + [0, 1] + [0] * (2 * v - 1) + [t[i + 1] - 1] + t[i + 2:], below=i)
        if r is None or r[0] not in LOCAL:
            return None
        return r
    if not vp and v >= MARK and i >= 1 and i + 1 < n:
        x, c = t[i - 1], t[i + 1]
        if 0 <= x < MARK and 1 <= c < MARK:
            return "marker step", t[:i - 1] + [MARK + x] + [0] * (2 * (v - MARK)) + [c - 1] + t[i + 2:] + [0, 1]
    if below is None and i == 0 and vp and v < 0 and v % 4 == 0 and i < n - 1:
        return "flip", [0] * (-v // 2 + 1) + [x for w in t[2::2] for x in F(w)] + [MARK]
    if below is None and i == 0 and not vp and v == -4 and n > 1:
        return "flip", [0, 0, 0, MARK + 1, 0] + [0, 0] * (t[1] - 1) + [x for w in t[3::2] for x in F(w)] + [MARK]
    if below is None and vp and v >= MARK and i < n - 1:
        r = flip(t, i)
        if r is not None:
            return "flip", r
        return left_bounce(t, i)
    return None


LOCAL = ("merge", "shift", "marker step")


def left_bounce(t, i):
    """t[i] is a marker on a value place, the right part V is regular and the left part has a break.
    The value c before the marker grows by 2, the marker moves on, and then the left part makes one
    bounce of its own (without the appended pair)."""
    if i == 0 or 1 <= t[i - 1] < MARK:            # no separator before the marker: the left part bounces twice
        r = rule(t[:i]) if i else ("flip", [0, MARK])
        if r is not None and r[0] == "flip" and active(t[:i])[0] is None:
            left, S, V = r[1][:-1], t[i] - MARK, t[i + 2]     # the left part is flipped, then meets the marker
            if S == 0:
                return "left bounce", left + [-4 * V] + t[i + 3:] + [0, 1]
            if any(x != 1 for x in t[1:i:2]):
                return left_bounce(left + t[i:], len(left)) if left[-2:] == [0, 0] else None
            if S == 1:
                return "left bounce", left + [0, 0, MARK + V] + t[i + 3:] + [0, 1]
            return "left bounce", left + [0, MARK, S - 2] + t[i + 1:] + [0, 1]
        if r is None or r[0] not in LOCAL:
            return None
        t = r[1][:-2] + [0, 0, 0] + t[i:]
        i = len(r[1]) + 1
    if i < 2 or t[i - 1] != 0 or not 0 <= t[i - 2] < MARK:
        return None
    S, V = t[i] - MARK, t[i + 2::2]
    r = rule(t[:i - 2] + [t[i - 2] + 2])
    if r is None or r[0] not in LOCAL + ("left bounce",):
        return None
    left = r[1][:-2]
    if S >= 1:                                    # the right part is flipped on the way back
        if S >= 2:
            right = [MARK, 0] + [0, 0] * (S - 2)
            rest = V
        else:
            right = F(V[0])
            right[0] = MARK + 1
            rest = V[1:]
        for v in rest:
            right += F(v)
        return "left bounce, flip", left + [0, 0, 0] + right + [MARK]
    tail = t[i + 1:] + [0, 1]                     # 0 v1 0 v2 ... and the appended pair
    if V[0] == 1:                                 # <0> takes two values and becomes <v2>
        return "left bounce", left + [0, 0, 0, MARK + tail[3]] + tail[4:]
    return "left bounce", left + [0, 0, MARK, V[0] - 2] + tail[2:]


def machine(t):
    st, nb, steps, _ = bsim.machine([blk(x) for x in t], 64)
    if st != "ok":
        raise SystemExit(f"the machine run ended with: {st}")
    return [tok(b) for b in nb], steps


def compress(t):
    out, i = [], 0
    while i < len(t):
        j = i
        while j + 1 < len(t) and t[j] == 1 and t[j + 1] == 0:
            j += 2
        if j - i >= 6:
            out.append(f"(1 0)^{(j - i) // 2}")
            i = j
        else:
            out.append(show([t[i]]))
            i += 1
    return " ".join(out)


def check(limit=None, t=None, steps=0, bounces=None):
    if t is None:
        steps, blocks = bsim.first_moment()
        t = [tok(b) for b in blocks]
    used, open_cases, first_open = collections.Counter(), collections.Counter(), {}
    n = last_plain = 0
    while (limit is None or steps < limit) and (bounces is None or n < bounces):
        truth, ds = machine(t)
        steps += ds
        n += 1
        r = rule(t)
        if r is None:
            i, vp = active(t)
            if i is not None and vp and t[i] >= MARK and i < len(t) - 1:
                key = "marker on a value place: ... " + show(t[max(0, i - 3):i + 4]) + " ..."
            else:
                key = "other (left end or the first bounces)"
                last_plain = n
            used["no rule"] += 1
            open_cases[key] += 1
            first_open.setdefault(key, n)
        elif r[1] != truth:
            print(f"WRONG at bounce {n} ({r[0]}):\n  wall  {show(t)}\n  table {show(r[1])}\n  true  {show(truth)}")
            raise SystemExit(1)
        else:
            used[r[0]] += 1
        t = truth
    print(f"{n} bounces to step {steps}; every covered bounce equals the machine")
    for k, v in used.most_common():
        print(f"  {v:8d}  {k}")
    print(f"cases without a rule (the last one that is not at the marker: bounce {last_plain}):")
    for k, v in open_cases.most_common():
        print(f"  {v:6d}  first at bounce {first_open[k]:6d}  {k}")


def sample(seconds, bounces):
    """Let bsim.py run for `seconds`, then check the table on the next `bounces` bounces."""
    import time
    steps, blocks = bsim.first_moment()
    sim = bsim.Sim(blocks, steps)
    t0 = time.time()
    while time.time() - t0 < seconds:
        if sim.bounce() != "ok":
            raise SystemExit("bsim stopped")
    print(f"start: bounce {sim.nb}, step {sim.steps:.4e}, {len(sim.tokens())} blocks")
    check(t=[tok(b) for b in sim.tokens()], steps=sim.steps, bounces=bounces)


def show_run(lo, hi):
    steps, blocks = bsim.first_moment()
    t = [tok(b) for b in blocks]
    for n in range(hi + 1):
        if n >= lo:
            r = rule(t)
            print(f"{n:6d} {(r[0] if r else '-'):11s} {compress(t)}")
        t, _ = machine(t)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "check":
        check(float(sys.argv[2]))
    elif len(sys.argv) == 4 and sys.argv[1] == "sample":
        sample(float(sys.argv[2]), int(sys.argv[3]))
    elif len(sys.argv) == 4 and sys.argv[1] == "show":
        show_run(int(sys.argv[2]), int(sys.argv[3]))
    else:
        print(__doc__)
