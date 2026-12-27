"""Checks the automaton data/tapes151 with a plain cell-by-cell simulation of the machine.

    python3 tape_set_check.py [ALL] [RANDOM] [RUNS] [SEED]

A tape at a trip start is written as a word: 1-7 for a run of that length, a, b, c, d for a run of 8 or more cells with
remainder 0, 1, 2, 3 mod 4.  The automaton reads the word from the right end.  For every accepted word with at most ALL
runs, and for RANDOM accepted words with up to RUNS runs, one trip is run for every choice of the long runs: very long
(4c + 60 cells or more, c runs behind), or 8 to 11 cells where data/ctx2 allows it (at most 6 such runs are varied).
The trip must not halt and must end in an accepted word.  No accepted word ends in 1, 2 or 3.
"""
import os, random, sys
from collections import deque
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
M = '1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---'.split('_')
RULE = [[None if r[3 * c + 2] == '-' else (int(r[3 * c]), 1 if r[3 * c + 1] == 'R' else -1, 'ABCDEF'.index(r[3 * c + 2]))
         for c in (0, 1)] for r in M]
AL = '1234567abcd'
ctx = {l.split()[0] for l in open(os.path.join(here, 'ctx2')) if l.strip()}
lines = open(os.path.join(here, 'tapes151')).read().split('\n')
S, start = map(int, lines[0].split())
acc = [x == '1' for x in lines[1].split()]
step = [dict() for _ in range(S)]
for l in lines[2:]:
    if l:
        a, c, b = l.split(); step[int(a)][c] = int(b)

def accepted(w):
    q = start
    for c in reversed(w):
        q = step[q].get(c)
        if q is None: return False
    return acc[q]

def letter(n): return str(n) if n < 8 else 'abcd'[n % 4]

def trip(lengths):
    """One trip from state A on the leftmost cell; the new list of lengths, or None if the machine halts."""
    tape = [0] * 8; b = 0
    for n in lengths:
        for _ in range(n): tape.append(b); b ^= 1
        b ^= 1
    tape += [0] * 40
    pos, st, left = 8, 0, 8              # every cell before `left` is blank
    while True:
        r = RULE[st][tape[pos]]
        if r is None: return None
        tape[pos], d, st = r
        if d > 0 and pos <= left:
            left = pos if tape[pos] else pos + 1
        elif tape[pos] and pos < left: left = pos
        pos += d
        if pos == len(tape): tape.append(0)
        if st == 0 and tape[pos] == 0 and pos < left + 1 and not any(tape[left:pos]): break
    end = len(tape) - 1
    while end > pos and not tape[end]: end -= 1
    out, i = [], pos
    while i <= end:
        j = i
        while j < end and tape[j + 1] != tape[j]: j += 1
        out.append(j - i + 1); i = j + 1
    return out

def check(w, rng):
    k = len(w); lens = []; may = []
    for i, c in enumerate(w):
        if c.isdigit(): lens.append(int(c)); continue
        base = (4 * (k - 1 - i) + 60) // 4 * 4 + 4 * rng.randrange(6)
        lens.append(base + 'abcd'.index(c))
        z = ''.join('<' if j < 0 else '|' if j >= k else w[j] for j in range(i - 2, i + 3)) + (str(k - 1 - i) if k - 1 - i < 4 else '')
        if i and z in ctx: may.append(i)
    if len(may) > 6: may = rng.sample(may, 6)
    n = 0
    for m in range(1 << len(may)):
        x = list(lens)
        for j, i in enumerate(may):
            if m >> j & 1: x[i] = 8 + 'abcd'.index(w[i])
        o = trip(x); n += 1
        if o is None: print('HALT', x); return n, False
        z = ''.join(map(letter, o))
        if not accepted(z): print('leaves the set:', w, x, '->', z); return n, False
    return n, True

def main():
    A, R, L, seed = [int(x) for x in sys.argv[1:]] + [7, 1500, 24, 1][len(sys.argv) - 1:]
    rng = random.Random(seed)
    assert accepted('6'), 'the tape after the first trip'
    assert not any(c in step[start] for c in '123'), 'a last run of 3 cells or less'
    words = trips = bad = 0
    level = [(start, '')]
    for n in range(1, A + 1):
        level = [(t, c + w) for q, w in level for c, t in step[q].items()]
        for q, w in level:
            if acc[q]:
                k, ok = check(w, rng); words += 1; trips += k; bad += not ok
        print('%d runs: %d tapes so far, %d trips, %d bad' % (n, words, trips, bad), flush=True)
    done = 0
    while done < R:
        q, w, n = start, '', rng.randint(A + 1, L)
        while step[q] and len(w) < L + 30 and not (len(w) >= n and acc[q]):
            c = rng.choice(sorted(step[q])); q = step[q][c]; w = c + w
        if acc[q]:
            k, ok = check(w, rng); done += 1; trips += k; bad += not ok
    print('%d tapes in all, %d trips, %d bad' % (words + done, trips, bad))
    sys.exit(bad > 0)

if __name__ == '__main__': main()
