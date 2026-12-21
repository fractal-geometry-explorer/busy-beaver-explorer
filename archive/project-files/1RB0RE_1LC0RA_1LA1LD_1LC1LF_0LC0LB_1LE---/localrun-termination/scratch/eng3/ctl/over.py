import random, itertools
from sample import RULES
def run(T):
    X = [1,1]
    for u in T: X += [0] + [1]*u
    tape = [0,1,0,1,0,1,0,1] + X + [0]*(len(X)+80)
    end = 8 + len(X)  # first cell after X
    pos, q = 8, 'B'; mx = -99
    for step in range(10**6):
        if pos < 0: return mx, 'exit'+q
        mx = max(mx, pos - end)
        r = RULES.get((q, tape[pos]))
        if r is None: return mx, 'halt'
        w, mv, q = r; tape[pos] = w; pos += 1 if mv == 'R' else -1
    return mx, 'fuel'
best = {}
for n in range(0, 9):
    for T in itertools.product(range(5), repeat=n):
        mx, o = run(list(T))
        if mx > best.get(o, (-99,))[0]: best[o] = (mx, T)
print(best)
