#!/usr/bin/env python3
"""The pair-list map of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB, fitted and checked against the machine.

After a completed rightward sweep the tape is a list of pieces  1^a 00 (10)^k  (a even, k >= 1), written (a, k).
After a completed leftward sweep it is a list of runs of ones of odd length separated by single 0s.

  left_sweep   pieces -> runs    reads a mod 4
  right_sweep  runs -> pieces    reads the cells two at a time with four local rules; a run of r ones is eaten
                                 three cells at a time, so the outcome depends on r mod 3

Both are exact away from the two ends of the tape (see PAIR_LIST_MAP.md).  check_defect tests the rule for one
pass of a parity defect.  Run this file to check them against a
direct simulation from the blank tape:  python3 pairmap.py [steps]
"""
import re
import sys

T = {('A', 0): (1, 1, 'B'), ('A', 1): (1, 1, 'E'), ('B', 0): (1, -1, 'C'), ('B', 1): (0, 1, 'A'),
     ('C', 1): (1, -1, 'D'), ('D', 0): (1, -1, 'A'), ('D', 1): (0, -1, 'F'), ('E', 0): (0, -1, 'B'),
     ('E', 1): (0, -1, 'C'), ('F', 0): (1, 1, 'B'), ('F', 1): (0, -1, 'B')}
PIECE = re.compile(r'(1+)00((?:10)*)(?!0)')


def parse_pieces(t):
    """Longest prefix of the string t that is a list of pieces; returns (pieces, rest of t)."""
    out, i = [], 0
    while True:
        m = PIECE.match(t, i)
        if not m:
            return out, t[i:]
        out.append((len(m.group(1)), len(m.group(2)) // 2))
        i = m.end()


def left_sweep(pieces):
    """Pieces (a even, k) -> runs of ones.  A piece with a = 0 mod 4 becomes 1, 1, then a/4 - 1 runs of 3, then a run
    of 2k + 1; with a = 2 mod 4 it gives 2 ones to the run of the piece on its left, then (a - 2)/4 runs of 3, then
    a run of 2k + 1."""
    runs = []
    for i, (a, k) in enumerate(pieces):
        assert a % 2 == 0
        nxt = pieces[i + 1][0] if i + 1 < len(pieces) else 0
        runs += [1, 1] + [3] * (a // 4 - 1) if a % 4 == 0 else [3] * ((a - 2) // 4)
        runs.append(2 * k + 1 + (2 if nxt % 4 == 2 else 0))
    return runs


def right_sweep(cells, a, k):
    """State A arrives at cells[0] with the piece (a, k) being built on its left.  Returns the finished pieces, the
    piece still being built, and the cells not consumed.

      A> 0 1   the piece gains a 10 pair:  k + 1, two cells on
      A> 1 1   bounce off the block of ones:  a + 1, the second cell becomes 0, one cell on
      A> 0 0   bounce:  a + 1, the second cell becomes 1, one cell on
      A> 1 0   the piece is finished as (a, k - 1) and a new piece starts with a = 1
    """
    cells, out, i = list(cells), [], 0
    while i + 1 < len(cells):
        x, y = cells[i], cells[i + 1]
        if (x, y) == (0, 1):
            k, i = k + 1, i + 2
        elif (x, y) == (1, 1):
            a, cells[i + 1], i = a + 1, 0, i + 1
        elif (x, y) == (0, 0):
            a, cells[i + 1], i = a + 1, 1, i + 1
        else:
            assert k >= 1
            out.append((a, k - 1))
            if i + 2 >= len(cells):
                return out, (1, 0), []
            if cells[i + 2] == 1:
                a, k, i = 1, 1, i + 3
            else:
                a, k, cells[i + 2], i = 2, 0, 1, i + 2
    return out, (a, k), cells[i:]


def completed_sweeps(steps):
    """Direct simulation from the blank tape; yields (side, tape string) at the last record of each side before the
    other side makes a record."""
    tape, p, s, lo, hi, last, snap = {}, 0, 'A', 0, 0, None, None
    for _ in range(steps):
        w, d, s2 = T[(s, tape.get(p, 0))]
        tape[p] = w
        p += d
        s = s2
        if p > hi or p < lo:
            side = 'R' if p > hi else 'L'
            lo, hi = min(lo, p), max(hi, p)
            if last and side != last:
                yield last, snap
            last, snap = side, ''.join(str(tape.get(i, 0)) for i in range(lo, hi + 1))


def frontier(t, nruns):
    """Run the machine on the left-format tape t (state A on its first cell) until A first passes nruns runs."""
    tape, p, s, rec = [int(c) for c in t], 0, 'A', 0
    stop = list(re.finditer('1+', t))[nruns - 1].end()
    while True:
        w, d, s2 = T[(s, tape[p])]
        tape[p] = w
        p += d
        s = s2
        if p > rec:
            rec = p
            if p >= stop and s == 'A':
                break
    pieces, rest = parse_pieces(re.sub(r'^(10|0)*', '', ''.join(map(str, tape[:p]))))
    assert rest == ''
    return pieces, tape[p:]


def check(steps=8_000_000, skip=6, tail=20):
    sweeps = [x for x in completed_sweeps(steps) if len(x[1]) > 1500]
    ok = {'L': 0, 'R': 0}
    for (sd, t), (sd2, t2) in zip(sweeps, sweeps[1:]):
        if sd == 'R':
            pieces, rest = parse_pieces(t.strip('0'))
            assert rest == '1' and pieces[-1] == (1, 0), 'tail of a completed rightward sweep'
            assert all(a % 2 == 0 and k >= 1 for a, k in pieces[:-2]) and pieces[-2][0] % 2 == 0, 'even pieces'
            pred = left_sweep(pieces[:-tail])[skip:-1]
            act = [len(x) for x in re.findall('1+', t2)]
            assert ' %s ' % ' '.join(map(str, pred)) in ' %s ' % ' '.join(map(str, act)), 'left sweep'
        else:
            assert re.fullmatch(r'0110(1(11)*0)*0*', t), 'a run of 2, then runs of odd length'
            pieces, cells = frontier(t, 30)
            a, k = pieces[-1]
            out, _, _ = right_sweep(cells[:len(t.rstrip('0')) - 12 - (len(t) - len(cells))], a, k)
            pred = (pieces[:-1] + out)[:-tail]
            act, _ = parse_pieces(t2.strip('0'))
            assert any(pred[3:] == act[o:o + len(pred)][3:] for o in range(4)), 'right sweep'
        ok[sd] += 1
    print(f'{steps:,} steps: left sweep rule exact on {ok["R"]} sweeps, right sweep rule exact on {ok["L"]} sweeps '
          f'(pieces within {tail} of the right end not compared)')


def defect_pass(pieces, limit=10**6):
    """C enters, from the right, a block of three ones placed right of the list of pieces (blank tape on the left).
    Returns ('halt', None) or ('back', i): the head came back out on the right and piece i is the leftmost reached."""
    s = ''.join('1' * a + '00' + '10' * k for a, k in pieces) + '111'
    tape, p, st, low = {i: int(c) for i, c in enumerate(s)}, len(s) - 1, 'C', len(s)
    for _ in range(limit):
        r = tape.get(p, 0)
        if st == 'C' and r == 0:
            return 'halt', None
        w, d, st = T[(st, r)]
        tape[p] = w
        p += d
        low = min(low, p)
        if p >= len(s):
            starts, pos = [], 0
            for a, k in pieces:
                starts.append(pos)
                pos += a + 2 + 2 * k
            return 'back', max(i for i, x in enumerate(starts) if x <= max(low, 0))
    raise RuntimeError('no outcome')


def check_defect(trials=2000, seed=5):
    """One entry of a defect.  A stopper is a piece with a = 0 mod 4 other than (4, 1).  On lists without (2, 1) and
    (6, 1) the head gets at most one piece past the first stopper.  (4, 1) alone does not stop a defect."""
    import random
    rnd = random.Random(seed)
    assert defect_pass([(6, 3)] * 3 + [(4, 1)] + [(6, 3)] * 2) == ('halt', None)
    assert defect_pass([(6, 3)] * 3 + [(4, 2)] + [(6, 3)] * 2) == ('back', 2)
    done = 0
    while done < trials:
        pieces = [(rnd.choice([2, 4, 6, 8, 10, 12]), rnd.randint(1, 6)) for _ in range(rnd.randint(3, 10))]
        stop = [i for i, p in enumerate(pieces) if p[0] % 4 == 0 and p != (4, 1)]
        if not stop or (2, 1) in pieces or (6, 1) in pieces:
            continue
        out, i = defect_pass(pieces)
        assert out == 'back' and i >= stop[-1] - 1
        done += 1
    print(f'defect entry: stopped at the first stopper on {trials} random lists; (4, 1) is not a stopper')


if __name__ == '__main__':
    check_defect()
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 8_000_000)
