"""After the E walk (LeftWalk.lean: `ewalk`) ends at a digit 1 (F) or 2 (A) and the head turns back right: how does it
cross what the walk left behind (`wins`: 101 per digit 0, 1000 per separator)?  Explicit run from the end of the walk
with units v (the digit and the next unit), then `00` + blocks for a random ws + a marker tail; prints the state each
time the head enters a block from the left, and where the run stops."""
import sys, random
sys.path.insert(0, '.')
import stage_trans_gen as g
TR = g.TR
LW = {0: (0, 1), 1: (1, 1), 2: (1, 0), 's': (1, 0, 1)}
INS = {0: [1, 0, 1], 's': [1, 0, 0, 0]}
def go(q, Rhead, L, ws, tailR):
    R = list(Rhead)
    bounds = []
    blocks = []
    for u in reversed(ws):  # last crossed nearest
        blocks.append(INS[u])
    R2 = R + sum(blocks, []) + tailR
    # boundaries (absolute indices in R2 where each block starts)
    idx = len(R); starts = {}
    for b, u in zip(blocks, reversed(ws)):
        starts[idx] = u; idx += len(b)
    L = list(L); R = R2; pos = 0; seen = []
    for n in range(3000):
        if pos in starts and (not seen or seen[-1][0] != pos):
            seen.append((pos, starts[pos], q))
        if not R: return seen, 'rightend', n
        w, d, q2 = TR[(q, R[0])]
        if d == 'L' and not L: return seen, 'leftend ' + q, n
        R[0] = w
        if d == 'R': L.insert(0, R.pop(0)); pos += 1
        else: R.insert(0, L.pop(0)); pos -= 1
        q = q2
        if q == 'A' and R[:3] == [0, 1, 1]: return seen, 'event-like at %d' % pos, n
    return seen, 'loop', n
random.seed(1)
for end, (q, head) in {'1': ('F', [0, 1, 0, 0, 0]), '2': ('A', [1, 1, 0, 1, 0])}.items():
    for nxt in (1, 2, 's'):
        for trial in range(3):
            ws = [random.choice([0, 's']) for _ in range(5)]
            L = list(LW[nxt]) + [0] + [1, 0]   # next unit then the top
            seen, how, n = go(q, head, L, ws, [0, 1, 1, 0, 1, 0, 1, 1] * 3)
            print(end, nxt, ''.join(map(str, ws)), how, n, [(u, s) for _, u, s in seen])
