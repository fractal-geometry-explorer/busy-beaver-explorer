# real run: per round, the sequence of digit counts n at RecTs (compressed), to see climb / descent shape
from psim import *
S = first_restart(); L0 = [x[:] for x in S.L]
seqs = []
cur = []
def on_rect(S, p):
    n = len(p[0]) + 1
    if not cur or cur[-1] != n: cur.append(n)
for r in range(12):
    cur.clear()
    x = run_round(S, maxm=10**8, on_rect=on_rect)
    # find pattern: up then down?
    ups = [i for i in range(1, len(cur)) if cur[i] > cur[i-1]]
    downs = [i for i in range(1, len(cur)) if cur[i] < cur[i-1]]
    firstdown = downs[0] if downs else None
    late_ups = [cur[i] for i in ups if firstdown is not None and i > firstdown]
    print(r, x, 'peak', max(cur), 'len', len(cur), 'ups after first down:', late_ups[:20], 'seq head', cur[:12], 'tail', cur[-12:])
