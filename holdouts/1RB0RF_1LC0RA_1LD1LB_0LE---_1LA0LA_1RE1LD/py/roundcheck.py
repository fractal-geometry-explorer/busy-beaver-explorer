"""Check py/handsim.py round by round against the direct simulation c/rtrace.c.

usage: ./rtrace MAXSTEPS [STATE] > trace.txt;  python3 roundcheck.py trace.txt [START]
(STATE 0 = A, 2 = C, 4 = E: the table started in that state, START the same letter)
Every round start printed by the direct simulation (step, q, r and the word W) must be one of the rule simulator's
round starts, with the same step number."""
import sys
import handsim
from handsim import step, norm

def word(w):
    return ' '.join('1' if b[0] == 'O' else f'{b[0]}{b[1]}' for b in w)

def main(path, start='A'):
    tr = []
    for l in open(path):
        if 'LEFTEND' in l or 'HALT' in l: continue
        a, b = l.split('|'); n, q, r = map(int, a.split()); tr.append((n, q, r, b.strip()))
    last = tr[-1][0]
    handsim.SINGLE = True
    p0, s = {'A': (3, 39), 'C': (7, 126), 'E': (5, 76)}[start]
    w = [('O',), ('P', p0)]; q, r = 1, 0; mine = {}
    while s <= last:
        mine[s] = (q, r, word(w))
        w, q, r, n, name = step(w, q, r); w = norm(w); s += n
    bad = sum(1 for n, q, r, ww in tr if mine.get(n) != (q, r, ww))
    print(f"{len(tr)} round starts of the direct simulation to step {last}: {bad} not matched "
          f"(the rule simulator has {len(mine)} round starts in that range)")
    return bad

if __name__ == "__main__":
    sys.exit(1 if main(*sys.argv[1:3]) else 0)
