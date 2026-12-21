"""Simulate local runs on random tails; collect left words (wall..cell left of head) with state and head symbol."""
import random, sys
from collections import Counter
TM = "1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---"
ST = "ABCDEF"
RULES = {}
for qi, part in enumerate(TM.split('_')):
    for s in range(2):
        t = part[3 * s:3 * s + 3]
        if t[0] != '-':
            RULES[(ST[qi], s)] = (int(t[0]), t[1], t[2])

def run(T, cb=None, maxsteps=10**6):
    tape = [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]
    for u in T:
        tape += [0] + [1] * u
    tape += [0] * (2 * len(tape) + 64)
    pos, q = 8, 'B'
    for step in range(maxsteps):
        if pos < 0:
            return ('exit', q, step)
        s = tape[pos]
        if cb:
            cb(tape, pos, q)
        r = RULES.get((q, s))
        if r is None:
            return ('halt', None, step)
        w, mv, q = r
        tape[pos] = w
        pos += 1 if mv == 'R' else -1
        if pos >= len(tape):
            return ('right', q, step)
    return ('fuel', q, maxsteps)

if __name__ == '__main__':
    random.seed(1)
    out = Counter()
    for it in range(20000):
        T = [random.choice([0, 1, 1, 2, 2, 3, 4, 5]) for _ in range(random.randint(0, 12))]
        out[run(T)[:2]] += 1
    print(out)
