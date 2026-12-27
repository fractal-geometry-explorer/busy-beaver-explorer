"""One whole epoch of the right side of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC, computed exactly without running it.

The right side is a word of runs with blank tape after the last. The head arrives at its left edge again and again
in the states of a stream (blocks.py); every block hands the head back in C until the visit to the blank end that
ends in B, after which the head comes back in A and rewrites the word (the rebuild). The number of arrivals in
between grows like 2^(number of runs), but each block's behaviour is eventually periodic, so:

1. left to right, the stream at every run start (blocks.through);
2. the last run and the blank tape are run on their stream until the head comes back in A: that takes m arrivals;
3. right to left, block i was waiting after its e-th sending-on, and that took c arrivals from block i-1:
   e and c are computed with big integers from the block's periodic behaviour;
4. the cells of all waiting blocks are now known: the return of the head in A is run on them directly.

`rebuild(runs, stream)` returns (visits, new runs, state the head leaves in on the left), or ('HALT', ...).
Command `check N` compares it with the plain simulation c/stepb.c on N random words (stream B.., as stepb feeds).
Command `iterate RUNS [K]` applies K rebuilds under the stream D.. and prints the words.
Command `closure N` iterates rebuilds on N random words (see cmd_closure).
Command `real` follows the whole machine (left end included, see `epoch`) and compares with the plain run;
`deep K` follows it for K epochs and compares with the tape of the deep run.
usage: python3 rebuild.py check [N] | iterate 5,5,3,3,5,6 [K] | closure [N] | real [K] | deep [K] | randleft [TRIALS EPOCHS SEED]
"""
import random
import sys

import blocks as S

_PROF = {}
_THRU = {}


def profile(stream, r):
    """The block of run r under the stream: (list of (cells waiting, arrivals used) per sending-on, start of the
    period in that list, arrivals per period)."""
    key = (stream, r)
    if key in _PROF:
        return _PROF[key]
    u, v = stream
    b = tuple([1] * r + [0])
    seen, out, i, phase = {}, [], 0, 'idle'
    while True:
        place = i if i < len(u) else len(u) + (i - len(u)) % len(v)
        k = (place, b, phase)
        if k in seen:
            j, i0 = seen[k]
            res = (out, j, i - i0)
            break
        seen[k] = (len(out), i)
        if phase == 'idle':
            x = u[i] if i < len(u) else v[(i - len(u)) % len(v)]
            i += 1
            b, ex, st = S.run_block(b, 'L', ord(x) - 65)
        else:
            b, ex, st = S.run_block(b, 'R', S.C)
        if ex == 'R':
            out.append((b, i))
            phase = 'pend'
        elif ex == 'L' and st == S.C:
            phase = 'idle'
        else:
            raise RuntimeError('block leaves the protocol')
    _PROF[key] = res
    return res


def waiting(stream, r, e):
    """Cells of the block while it waits after its e-th sending-on (e >= 1), and the arrivals it has used."""
    out, j, per_in = profile(stream, r)
    if e <= len(out):
        return out[e - 1]
    per = len(out) - j
    if per == 0:
        raise RuntimeError('block falls silent')
    q, rem = divmod(e - 1 - j, per)
    cells, i = out[j + rem]
    return cells, i + q * per_in


def rebuild(runs, stream=('', 'D')):
    vis, cells, top, _ = situation(runs, stream)
    if cells is None:
        return (vis, None, None)
    t = cells + top + [0] * 4
    pos, st = len(cells) - 1, S.A
    while 0 <= pos:
        tr = S.TR[(st, t[pos])]
        if tr is None:
            return ('HALT', None, None)
        t[pos], d, st = tr[0], tr[1], tr[2]
        pos += d
        if pos >= len(t):
            t.append(0)
    while t and t[-1] == 0:
        t.pop()
    return vis, [len(x) for x in ''.join(map(str, t)).split('0')], chr(65 + st)


def fib_string(m):
    """The m-th (m >= 1) string of digits that starts with 1 and has no two 0s in a row, shortest first and then
    in dictionary order: 1, 10, 11, 101, 110, 111, 1010, ..."""
    a1, a0, k = 1, 1, 1         # a1, a0: ways to go on for k - 1 more digits after a 1, after a 0
    while m > a1:
        m -= a1
        a1, a0, k = a1 + a0, a1, k + 1
    digits = [1]
    for _ in range(k - 1):
        a1, a0 = a0, a1 - a0    # now for one digit fewer
        if digits[-1] == 1 and m <= a0:
            digits.append(0)
        else:
            if digits[-1] == 1:
                m -= a0
            digits.append(1)
    return digits


def situation(runs, stream):
    """The right side at the visit that ends in B: (visits, cells of the waiting blocks, cells of the top after
    the visit, arrivals used at the left edge), or (problem, ...)."""
    streams = [stream]
    for r in runs[:-1]:
        key = (streams[-1], r)
        if key not in _THRU:
            _THRU[key] = S.through(streams[-1], [1] * r + [0])
        o = _THRU[key]
        if o[0] in ('silent', 'violation'):
            return ('STUCK', None, None, None)
        streams.append(o)
    u, v = streams[-1]
    top, visits, m = [1] * runs[-1], '', 0
    while True:
        x = u[m] if m < len(u) else v[(m - len(u)) % len(v)]
        m += 1
        n0 = len(top)
        c, ex, st = S.run_block(top + [0] * 12, 'L', ord(x) - 65)
        c = list(c)
        while c and c[-1] == 0:
            c.pop()
        if ex == 'H':
            return ('HALT', None, None, None)
        if len(c) > n0:
            visits += 'B' if st == S.A else 'D'
        top = c
        if st == S.A:
            break
        if m > 200:
            return ('STUCK', None, None, None)
    cells, e = [], m
    for i in range(len(runs) - 2, -1, -1):
        w, e = waiting(streams[i], runs[i], e)
        cells = list(w) + cells
    return visits, cells, top, e


def epoch(runs, digits=None):
    """One whole epoch of the machine from the tape `0 1 0 W` (head in C on the first 0, W the word `runs`) to the
    next such tape: (visits, new W), or (problem, None).

    The left end alone is a counter: after its n-th sending-on its cells are the n-th string of fib_string after
    the first, written with `1 1` for 1 and `0 0` for 0, and it sends F if the string ends in 0 and D if it ends
    in 1. A first run of 3 or more does nothing on F, so W behaves as under D D D ..; if it used m arrivals in D,
    the counter stands at the string fib_string(m) followed by 1.

    `digits`, if given, is a function (length of the true string) -> list of digits put in the left end instead:
    an experiment (cmd_randleft), not the machine."""
    if runs[0] < 3:
        return 'FIRST RUN 1', None
    vis, cells, top, m = situation(runs, ('', 'D'))
    if cells is None:
        return vis, None
    left = [0] * 6
    true = fib_string(m)
    for d in (true if digits is None else digits(len(true))) + [1]:
        left += [d, d]
    t = left + cells + top + [0] * 4
    pos, st = len(left) + len(cells) - 1, S.A
    for _ in range(len(t) * len(t) + 10 ** 7):
        if st == S.C and t[pos] == 0 and t[pos + 1] == 1 and t[pos + 2] == 0 and not any(t[:pos]):
            break
        tr = S.TR[(st, t[pos])]
        if tr is None:
            return 'HALT', None
        t[pos], d, st = tr[0], tr[1], tr[2]
        pos += d
        if pos >= len(t):
            t.append(0)
        if pos < 1:
            t = [0] * 4 + t
            pos += 4
    else:
        return 'STUCK', None
    while t[-1] == 0:
        t.pop()
    return vis, [len(x) for x in ''.join(map(str, t[pos + 3:])).split('0')]


def cmd_real(k=12):
    """Follow the machine from the tape after its first rebuild (W = one run of 8, step 40) and print W after each
    rebuild; the first lines are compared with the plain run."""
    real = ['14', '13 6', '7 7 1 14', '11 3 9 5 6', '5 5 15 5 3 3 5 5 6', '11 13 5 5 5 5 9 5 3 3 5 6',
            '5 7 1 1 1 1 15 5 5 5 3 3 5 5 5 5 5 9 5 3 3 6', '13 7 1 1 7 5 3 5 1 3 5 5 9 5 5 5 3 3 5 5 5 5 5 9 5 6']
    w, ok = [8], True
    for i in range(k):
        vis, w = epoch(w)
        if w is None:
            print(vis)
            return False
        line = ' '.join(map(str, w))
        if i < len(real):
            ok &= line == real[i]
        print('%2d %-3s %d runs%s: %s' % (i + 1, vis, len(w), '' if i >= len(real) else
                                         (' (as the plain run)' if line == real[i] else ' (DIFFERS)'),
                                         line if len(line) < 150 else line[:70] + ' ... ' + line[-70:]))
    return ok


def cmd_deep(k=32):
    """Follow the machine for k epochs from W = one run of 8 (step 40). Prints one line per epoch and says when the
    word ends in the runs of data/right_word_3.6e4095.txt (the tape of the deep run during its rebuild there)."""
    import os
    import time
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'right_word_3.6e4095.txt')
    data = [int(x) for line in open(path) if not line.startswith('#') for x in line.split()]
    w, t0, met = [8], time.time(), False
    for i in range(1, k + 1):
        vis, w = epoch(w)
        if w is None:
            print(i, vis)
            return False
        same = len(w) >= len(data) and w[-len(data):] == data
        met |= same
        ones = [j for j, r in enumerate(w) if r == 1]
        print('%2d %-3s %7d runs %8d cells, last run %d, %s runs from the last run of 1 to the top, %.0f s%s' % (
            i, vis, len(w), sum(w) + len(w), w[-1], len(w) - 1 - ones[-1] if ones else '-', time.time() - t0,
            '   <- ends in the %d runs of the deep run at 3.6e4095' % len(data) if same else ''), flush=True)
    return met or k < 32


def cmd_randleft(trials=100, epochs=10, seed=1, start=10):
    """Does a halt depend on what the left counter holds? From the real tape after `start` epochs, run `epochs`
    more, but at every rebuild put a random string with no two 0s in a row (and of random length up to twice the
    true one) into the left end instead of the true count. Counts the trials that halt or lose the last run 6."""
    rnd = random.Random(seed)

    def digits(n):
        d = [1]
        for _ in range(rnd.randint(2, 2 * n) - 1):
            d.append(1 if d[-1] == 0 else rnd.choice([0, 1]))
        return d
    w0 = [8]
    for _ in range(start):
        w0 = epoch(w0)[1]
    bad = done = 0
    for _ in range(trials):
        w = list(w0)
        for _ in range(epochs):
            if w[0] < 3:
                break
            vis, w = epoch(w, digits)
            done += 1
            if w is None or w[-1] != 6:
                bad += 1
                break
    print('%d trials, %d epochs with random left-end contents: %d halted or lost the last run 6' % (trials, done, bad))
    return bad == 0


def cmd_check(n=300):
    import conveyor
    rnd, bad, twice = random.Random(1), 0, 0
    for k in range(n):
        runs = [rnd.choice([1, 3, 3, 5, 5, 5, 7, 9, 11]) for _ in range(rnd.randint(2, 9))] + [6]
        a = rebuild(runs, ('', 'B'))
        vis, new = conveyor.stepb(runs)
        if a[0] == 'STUCK':
            continue
        if a[0] in ('DB', 'DDB') and vis == 'DH':
            twice += 1      # two visits within one arrival: stepb.c does not see the second and runs on
            continue
        ok = (a[0] == 'HALT' and vis.endswith('H')) or (a[0] == vis and a[1] == new)
        if not ok:
            bad += 1
            print('MISMATCH', runs, a, vis, new)
    print('%d random words: %d differ from the plain simulation (%d not comparable: two visits within one '
          'arrival, which stepb.c does not separate)' % (n, bad, twice))
    return bad == 0


def step_on_fives(runs, pad=4):
    """One rebuild of the word standing right of an endless row of runs of 5 (stream D..): the row is cut to `pad`
    runs; its image is a run of 2 (the last three cells of a run of 5 whose first cells lie further left) and
    runs of 5 again, which are taken off. Returns (visits, new word) or (problem, None)."""
    res = rebuild([5] * pad + list(runs))
    if res[0] in ('HALT', 'STUCK'):
        return res[0], None
    new = res[1]
    if res[2] != 'A' or new[:pad] != [2] + [5] * (pad - 1):
        return 'EDGE %s %s' % (res[2], new[:pad + 1]), None
    return res[0], new[pad:]


def cmd_iterate(runs, k=6):
    for _ in range(k):
        vis, new = step_on_fives(runs)
        print(vis, ' '.join(map(str, new)) if new else '')
        if new is None:
            break
        runs = new


def cmd_closure(n=2000, seed=3):
    """Random words of odd runs 3..17 with last run 6, right of a row of fives: is the rebuilt word of the same
    kind, and how many rebuilds until only fives are left? Then the same with runs of 1 allowed."""
    rnd = random.Random(seed)
    for alpha in ([3, 5, 7, 9, 11, 13, 15, 17], [1, 3, 5, 7, 9, 11, 13, 15, 17]):
        out = halts = steps = 0
        longest, example = 0, None
        for _ in range(n):
            w = [rnd.choice(alpha) for _ in range(rnd.randint(1, 30))] + [6]
            w0 = list(w)
            for k in range(200):
                vis, new = step_on_fives(w)
                steps += 1
                if new is None:
                    halts += 1
                    example = example or w0
                    break
                if 1 not in alpha and not (new[-1] == 6 and all(r % 2 == 1 and r >= 3 for r in new[:-1])):
                    out += 1
                    break
                w = new
                if all(r == 5 for r in w[:-1]):
                    longest = max(longest, k + 1)
                    break
        print('runs %s: %d words, %d rebuilds; left the language %d times, halted or failed %d times%s; at most '
              '%d rebuilds until only fives are left' % (
                  '1..17' if 1 in alpha else '3..17', n, steps, out, halts,
                  ' (first: %s)' % ' '.join(map(str, example)) if example else '', longest))
    return True


if __name__ == '__main__':
    if sys.argv[1] == 'randleft':
        sys.exit(0 if cmd_randleft(*[int(a) for a in sys.argv[2:]]) else 1)
    if sys.argv[1] == 'deep':
        sys.exit(0 if cmd_deep(*[int(a) for a in sys.argv[2:]]) else 1)
    if sys.argv[1] == 'real':
        sys.exit(0 if cmd_real(*[int(a) for a in sys.argv[2:]]) else 1)
    if sys.argv[1] == 'closure':
        cmd_closure(*[int(a) for a in sys.argv[2:]])
        sys.exit(0)
    if sys.argv[1] == 'check':
        sys.exit(0 if cmd_check(*[int(a) for a in sys.argv[2:]]) else 1)
    cmd_iterate([int(x) for x in sys.argv[2].split(',')], *[int(a) for a in sys.argv[3:]])
