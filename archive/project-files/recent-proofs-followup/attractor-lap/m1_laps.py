"""Laps of 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC at the level of the fitted marker map (holdouts/.../py/map.py).
Hubs: three-block lists [1, M, n].  For each hub-to-hub stretch: the branch word, and the symbolic replay with
M, n as variables (laptool.Sym).  Usage: python3 m1_laps.py ITERATIONS"""
import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py')
from map import F
import laptool as lt
from laptool import Sym, Form

def label(G):
    k, m = lt.val(G[0]), lt.val(G[1])
    if m >= k + 2: return 'd'
    if len(G) == 2: return 'P' if m == k + 1 else ('o' if (k - m) % 2 else 'e')
    return 'T' if m <= k else 'Q'

def is_hub(G):
    return len(G) == 3 and lt.val(G[0]) == 1

def run(N):
    G = [1, 1, 1]; hubs = []; word = []
    for it in range(N):
        if is_hub(G):
            hubs.append((it, list(G), ''.join(word))); word = []
        word.append(label(G))
        G = F(G)
        if len(G) == 1: print('HALT'); break
    return hubs

def rle(w):
    out = []; i = 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]: j += 1
        out.append(w[i] + (str(j - i) if j - i > 1 else '')); i = j
    return ''.join(out)

def symlap(G):
    """replay from hub G = [1, M, n] with M, n symbolic up to the next hub"""
    S = [1, Sym(G[1], Form(0, {'M': 1})), Sym(G[2], Form(0, {'n': 1}))]
    del lt.LOG[:]
    H = F(S)
    while not is_hub(H):
        H = F(H)
    return H, lt.simplify(lt.LOG)

def guaranteed_reps(G, H, cons, cap=10 ** 4):
    """how many times the symbolic lap repeats from G: iterate f on the concrete values while cons hold"""
    sub = {'M': lt.form(H[1]), 'n': lt.form(H[2])}
    env = {'M': G[1], 'n': G[2]}
    k = 0
    while k < cap and lt.holds(cons, env):
        env = {v: sub[v].ev(env) for v in sub}
        k += 1
    return k

if __name__ == '__main__':
    N = int(float(sys.argv[1]))
    hubs = run(N)
    # words between consecutive hubs (the word stored at hub i is the stretch ending at hub i)
    prev = None; reps = 0; out = []
    for i in range(1, len(hubs)):
        w = rle(hubs[i][2])
        if w == prev: reps += 1
        else:
            if prev is not None: out.append((reps, prev, hubs[i-1-reps][1]))
            prev, reps = w, 1
    out.append((reps, prev, None))
    print('hub-to-hub stretches (repetitions x branch word, d^j = j doublings):')
    for r, w, G in out[-int(sys.argv[2]) if len(sys.argv) > 2 else -40:]:
        print('%4d x %s' % (r, w if len(w) < 120 else w[:120] + '...(%d)' % len(w)))
    # symbolic replay of the last repeated lap
    cand = [h for h in hubs[-400:]]
    for j in range(len(hubs) - 3, 0, -1):
        if rle(hubs[j][2]) == rle(hubs[j + 1][2]) == rle(hubs[j + 2][2]):
            G = hubs[j][1]
            break
    H, cons = symlap(G)
    print('\nsymbolic lap from hub', [1, 'M=%d' % G[1], 'n=%d' % G[2]])
    print('  ->', [lt.form(x) for x in H])
    print('  branch constraints (all forms in M, n):')
    for c in cons: print('    ', c)
    print('  the lap repeats', guaranteed_reps(G, H, cons), 'times from this hub (constraints checked along f^k)')
