"""Which holdouts contain the seven core transitions of lean/Core.lean (up to state names and left/right), and what each
does when `c` reads a 0 (README, section 7).  Run from the repository root; about 20 seconds."""
import itertools, os, re
CORE = [('b', 0, (1, 'R', 'c')), ('b', 1, (0, 'R', 'b')), ('c', 1, (0, 'R', 'a')), ('a', 0, (1, 'R', 'b')),
        ('a', 1, (0, 'L', 'f')), ('f', 0, (1, 'L', 'a')), ('f', 1, (1, 'L', 'f'))]

def tab(m, mir):
    T = {}
    for s, p in enumerate(m.split('_')):
        for r in (0, 1):
            q = p[3 * r:3 * r + 3]
            T[s, r] = None if q[2] == '-' else (int(q[0]), q[1] if not mir else 'LR'[q[1] == 'L'], ord(q[2]) - 65)
    return T

def find(T):
    """role -> state with the most core transitions, and the ones missing"""
    best = (0, None, None)
    for p in itertools.permutations(range(6), 4):
        z = dict(zip('bcaf', p))
        miss = [(s, r) for s, r, (w, d, n) in CORE if T[z[s], r] != (w, d, z[n])]
        if 7 - len(miss) > best[0]:
            best = (7 - len(miss), z, miss)
    return best

def gadget(T, z):
    """c reads 0: explore the cells it needs, until the head leaves them in a core state"""
    role = {v: k for k, v in z.items()}
    def go(tp, p, s, first):
        while True:
            if not first and s in role and (p < 0 or p >= len(tp)):
                return f"leaves {'left' if p < 0 else 'right'} in {role[s]}, wrote {''.join(map(str, tp))}"
            if p < 0: return 'leaves left in ' + chr(65 + s) + ', wrote ' + ''.join(map(str, tp))
            if p >= len(tp): return None
            t = T[s, tp[p]]
            if t is None: return 'HALT'
            tp = tp[:p] + [t[0]] + tp[p + 1:]
            p += 1 if t[1] == 'R' else -1
            s = t[2]; first = False
    def ex(w):
        o = go(list(w), 0, z['c'], True)
        if o is None: return ex(w + (0,)) + ex(w + (1,))
        return [(''.join(map(str, w)), o)]
    return ex((0,))

if __name__ == "__main__":
    for m in sorted(d for d in os.listdir('holdouts') if re.match(r'^[01-][RL-]', d) and d.count('_') == 5):
        for mir in (0, 1):
            T = tab(m, mir); k, z, miss = find(T)
            if k == 7 or (k == 6 and miss == [('a', 1)]):
                print(m, 'mirror image' if mir else '', ' '.join(f"{r}={chr(65 + z[r])}" for r in 'bcaf'), 'missing', miss)
                for w, o in gadget(T, z): print('    c>', w, o)
