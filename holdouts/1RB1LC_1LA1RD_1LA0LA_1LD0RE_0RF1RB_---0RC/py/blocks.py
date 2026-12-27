"""The tape of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC as a chain of small finite machines.

Between two rebuilds of the right side, cut the tape at the start of each run of 1s. Then (checked here on the real
run, command `protocol`):

* the head crosses every such cut leftward in state C only (until the visit to the blank end that ends in B);
* so the part of the tape left of a cut does nothing but send the head across, again and again, in some state:
  a *stream* of letters B, D, E, F. A block (a run and the 0 after it) turns the stream on its left into the
  stream on its right, and how it does so is a finite computation on the block's cells alone.

Command `streams`: for runs of odd length 3 or more only five streams ever occur, whatever the word:
D D D ..., B B B ..., B E E E ..., F D F D ..., F D D F D D ... . The table printed is the complete automaton
(stream on the left, run length -> stream on the right); it repeats with period 6 in the run length from 7 on.
A run of 1 is different: it turns D.. into FD.., that into DFD.., then FDDFD..: Fibonacci words, the left counter.

Command `digit`: a run of 5 under D-arrivals is a binary digit (proved for all lengths in lean/Conveyor.lean).

Command `word`: the automaton run along the resting word of the tape at 3.6*10^4095 steps (data/).

usage: python3 blocks.py streams [MAXRUN] | digit | protocol [STEPS] | word
"""
import os
import sys

MACHINE = '1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC'
TR = {}
for _s in range(6):
    for _x in range(2):
        _p = MACHINE[_s * 7 + _x * 3:_s * 7 + _x * 3 + 3]
        TR[(_s, _x)] = None if _p[0] == '-' else (int(_p[0]), 1 if _p[1] == 'R' else -1, ord(_p[2]) - 65)
A, B, C, D, E, F = range(6)
FIVE = [('', 'D'), ('', 'B'), ('B', 'E'), ('', 'FD'), ('', 'FDD')]


def run_block(cells, side, st):
    """The head enters the block at its left ('L') or right ('R') end in state st: (cells, side it leaves by, state)."""
    t = list(cells)
    pos = 0 if side == 'L' else len(t) - 1
    for _ in range(100000):
        if not 0 <= pos < len(t):
            return tuple(t), ('L' if pos < 0 else 'R'), st
        r = TR[(st, t[pos])]
        if r is None:
            return tuple(t), 'H', st
        t[pos], d, st = r[0], r[1], r[2]
        pos += d
    raise RuntimeError('block does not hand the head back')


def canon(u, v):
    """An eventually periodic stream u v v v ... in its shortest form."""
    for p in range(1, len(v) + 1):
        if len(v) % p == 0 and v[:p] * (len(v) // p) == v:
            v = v[:p]
            break
    while u and u[-1] == v[-1]:
        u, v = u[:-1], v[-1] + v[:-1]
    return u, v


def through(stream, cells):
    """The stream a block sends on, when the stream (u, v) arrives on its left and every return is in state C.
    Exact: the block is run on the letters until block cells, place in the stream and phase repeat."""
    u, v = stream
    b = tuple(cells)
    seen, out, i, phase = {}, [], 0, 'idle'
    while True:
        place = i if i < len(u) else len(u) + (i - len(u)) % len(v)
        key = (place, b, phase)
        if key in seen:
            j = seen[key]
            if j == len(out):
                return 'silent', ''.join(out)
            return canon(''.join(out[:j]), ''.join(out[j:]))
        seen[key] = len(out)
        if phase == 'idle':
            x = u[i] if i < len(u) else v[(i - len(u)) % len(v)]
            i += 1
            b, ex, st = run_block(b, 'L', ord(x) - 65)
        else:
            b, ex, st = run_block(b, 'R', C)
        if ex == 'R':
            out.append(chr(65 + st))
            phase = 'pend'
        elif ex == 'L' and st == C:
            phase = 'idle'
        else:
            return 'violation', ex + chr(65 + st)


def show(s):
    return s[0] + '(' + s[1] + ')' if s[0] not in ('silent', 'violation') else str(s)


def cmd_streams(maxrun=43):
    print('run  ' + ' '.join(show(s).ljust(6) for s in FIVE))
    closed, rows = True, {}
    for r in range(3, maxrun + 1, 2):
        row = [through(st, [1] * r + [0]) for st in FIVE]
        rows[r] = row
        closed &= all(o in FIVE for o in row)
        print('%3d  ' % r + ' '.join(show(o).ljust(6) for o in row))
    periodic = all(rows[r] == rows[r + 6] for r in range(7, maxrun - 5, 2))
    print('odd runs 3..%d keep the five streams: %s; table has period 6 from run 7 on: %s' % (maxrun, closed, periodic))
    s = ('', 'D')
    print('runs of 1 from D..:', end=' ')
    for _ in range(7):
        s = through(s, [1, 0])
        print(show(s), end=' ')
    print()
    return closed and periodic


def cmd_digit():
    for cells in ([1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1]):
        c, ex, st = run_block(cells, 'L', D)
        print(''.join(map(str, cells)), 'D arrives ->', ''.join(map(str, c)), 'head leaves', ex, chr(65 + st))
    for st0 in (C, A):
        c, ex, st = run_block([0, 1, 1, 0, 1, 1], 'R', st0)
        print('011011', chr(65 + st0), 'comes back ->', ''.join(map(str, c)), 'head leaves', ex, chr(65 + st))


def cmd_protocol(steps=2100000):
    """The real run from blank tape: at every rebuild take the run starts as cuts, record all crossings until the
    next visit that ends in B, and check them against the two claims."""
    tape, pos, st = {}, 0, A
    lo = hi = 0
    cuts, trace, pend, last = {}, {}, False, None
    epochs = bad_left = checked = bad_stream = 0
    for step in range(steps):
        x = tape.get(pos, 0)
        if pos > hi:
            if not pend:
                last, pend = st, True
                if last == B and cuts:   # the epoch ends: check its crossings
                    order = sorted(cuts)
                    for a, b in zip(order, order[1:]):
                        s_in, s_out, r = ''.join(trace[a]), ''.join(trace[b]), cuts[a]
                        for cand in FIVE:
                            full = cand[0] + cand[1] * (len(s_in) // len(cand[1]) + 2)
                            if len(s_in) >= 6 and full.startswith(s_in) and r >= 3:
                                o = through(cand, [1] * r + [0])
                                pred = o[0] + o[1] * (len(s_out) // len(o[1]) + 2)
                                checked += 1
                                bad_stream += not pred.startswith(s_out)
                    epochs += 1
                    cuts = {}
            hi = pos
        lo = min(lo, pos)
        if pend and pos == lo and st == C and x == 0 and tape.get(pos + 1, 0) == 1 and tape.get(pos + 2, 0) == 0:
            pend = False
            if last == B:               # a rebuild: W starts at pos + 3
                cuts, trace, i = {}, {}, pos + 3
                while i <= hi:
                    j = i
                    while tape.get(j, 0) == 1:
                        j += 1
                    cuts[i] = j - i
                    trace[i] = []
                    i = j + 1
        w, d, s2 = TR[(st, x)]
        tape[pos] = w
        if cuts and not (pend and last == B):
            if d > 0 and pos + 1 in cuts:
                trace[pos + 1].append(chr(65 + s2))
            elif d < 0 and pos in cuts and s2 != C:
                bad_left += 1
        pos += d
        st = s2
    print('%d steps, %d whole epochs between rebuilds' % (steps, epochs))
    print('leftward crossings of a run start in a state other than C: %d' % bad_left)
    print('blocks (runs of 3 or more) with one of the five streams on the left: %d, stream on the right as '
          'the table says in all but %d' % (checked, bad_stream))
    return bad_left == 0 and bad_stream == 0 and checked > 0


def cmd_word():
    """Follow the streams along the real resting word, from each of the five as the stream on its left."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'right_word_3.6e4095.txt')
    runs = [int(x) for line in open(path) if not line.startswith('#') for x in line.split()]
    memo, tops, outside = {}, set(), set()
    for start in FIVE:
        st, away = start, 0
        for r in runs[:-1]:
            if (st, r) not in memo:
                memo[(st, r)] = through(st, [1] * r + [0])
            st = memo[(st, r)]
            if st not in FIVE:
                away += 1
                outside.add(show(st))
        tops.add(show(st))
        print('from %-6s: %d of %d run starts with a stream outside the five; at the top: %s'
              % (show(start), away, len(runs) - 1, show(st)))
    print('streams outside the five:', ' '.join(sorted(outside)))
    return tops == {'(D)'}


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'streams'
    arg = [int(a) for a in sys.argv[2:]]
    ok = {'streams': cmd_streams, 'digit': cmd_digit, 'protocol': cmd_protocol, 'word': cmd_word}[cmd](*arg)
    sys.exit(0 if ok is None or ok else 1)
