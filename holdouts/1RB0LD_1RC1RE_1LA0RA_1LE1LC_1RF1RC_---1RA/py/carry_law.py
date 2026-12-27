"""Which deep carries halt: the list map of lean/StackMap.lean, one operation at a time, on lists that are carried past one
marked group.

usage: python3 carry_law.py blank [STEPS=300000]   the map against the machine from blank tape, every operation
       python3 carry_law.py law                     for each mark and gap: the short tails that halt
       python3 carry_law.py tails                   the halting tails of lean/DeepCarry.lean against single moves
       python3 carry_law.py melts                   the same for lean/Melting.lean: marks 3j, which melt into the gap behind them
"""
import os, sys

TM = '1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA'
T = {(chr(65 + i), s): None if g[3*s] == '-' else (g[3*s], g[3*s+1], g[3*s+2])
     for i, g in enumerate(TM.split('_')) for s in (0, 1)}


def bump(s, n=1): return [s[0] + n] + s[1:] if s else [n - 1]


def nxt(q, L, R):
    """`next` of lean/StackMap.lean; None: halt"""
    if q == 'A': return 'R', bump(L), R
    if q in 'BR' and not R: return 'C', bump(L), R
    if q == 'B':
        d, R = R[0], R[1:]; L = [0] + bump(L)
        return ('R', L, R) if d == 0 else ('B', L, R) if d == 1 else ('R', L, [d - 2] + R)
    if q == 'R':
        d, R = R[0], R[1:]
        if d == 0: return 'E', bump(L), R
        L = bump(L, 2)
        if d == 1: return 'C', L, R
        return ('R', [0] + L, R) if d == 2 else ('B', [0] + L, R) if d == 3 else ('R', [0] + L, [d - 4] + R)
    if q == 'C':
        if not L: return 'A', L, bump(R)
        a = L[0]
        if a == 0: return 'R', [2] if len(L) == 1 else L, bump(R)
        if a == 1: return 'C', L[1:], [0] + bump(R)
        if a == 2: return 'B', bump(L[1:], 3), bump(R)
        return 'B', [0, a - 3] + L[1:], bump(R)
    if not R: return None
    d, R = R[0], R[1:]
    if d == 0: return 'A', bump(L, 2), R
    if d == 1: return 'C', [1] + L if L else [3], R
    return 'B', [0] + L if L else [2], [d - 2] + R


def enc(X): return ''.join('1' * (d + 1) + '0' for d in X)


def conf(q, L, R): return ('B' if q == 'R' else q, enc(L).rstrip('0'), (('' if q == 'R' else '0') + enc(R)).rstrip('0'))


def blank(limit):
    """machine configurations as (state, left half read outwards, right half from the head)"""
    s = ('B', [0], []); c = ('B', '1', ''); n = 1; ops = 0
    while n < limit:
        s = nxt(*s); t = conf(*s); ops += 1; k = 0
        while True:
            q, l, r = c; h = int(r[0]) if r else 0; r = r[1:]; w, d, p = T[(q, h)]; k += 1
            if d == 'R': l = w + l
            else: r = (l[0] if l else '0') + w + r; l = l[1:]
            c = (p, l.rstrip('0'), r.rstrip('0'))
            if c == t: break
            assert k < 12, (n, s)
        n += k
    print(f'the map and the machine agree at every one of {ops} operations, to step {n}')


def halts(L):
    """one sweep and what follows it until the head is back at the right end"""
    s = ('C', L, [])
    while True:
        s = nxt(*s)
        if s is None: return True
        if s[0] == 'C' and not s[2]: return False


def law():
    # for m = 0, 3, 6, 9 the values depend on what stands behind the 80 groups (here a 5)
    print('tape: ... 1^80 m 1^x 0 1^q, numbers of lean/StackMap.lean, q > 4x; halts exactly at these q - 4x (x = 7..14, q - 4x < 60)')
    for m in (0, 2, 3, 4, 5, 6, 7, 8, 9):
        out = {0: set(), 1: set()}
        for x in range(7, 15):
            out[x % 2].add(tuple(e for e in range(1, 60) if halts([1] * (4*x + e) + [0] + [1] * x + [m] + [1] * 80 + [5])))
        print(f'  m = {m}: x even {sorted(out[0])}, x odd {sorted(out[1])}')


def tail(n, x, j):
    """`tail n x j` of lean/DeepCarry.lean"""
    k, r = divmod(5*x + 3*j + 7, 4)
    if n == 0: return 4*x + 2*j + 6 + r % 2
    return 4*x + 2*j + 7 + r % 2 + tail(n - 1, 5*k + (0, 2, 3, 5)[r], 1 if r < 2 else 0)


def tails():
    """`carry_law` and `carry_never`: all tails b <= 125, gaps x < 5, marks m < 9, and three things behind the long gap"""
    found = 0
    for x in range(5):
        for m in (1, 2, 4, 5, 7, 8):
            law = {tail(n, x, m // 3) for n in range(4)} if m % 3 == 2 else set()
            for b in range(126):
                y = 2*(b + 1) // 5 + 1
                for behind in ([5], [0, 1, 1], [2, 2]):
                    assert halts([1] * (b + 1) + [0] + [1] * x + [m] + [1] * y + behind) == (b in law), (x, m, b)
                found += b in law
    print(f'{found} halting tails among 3,780, all as in the law')
    for x, m in ((0, 2), (7, 2), (7, 5)): print(f'  x = {x}, m = {m}: q - 4x =', [tail(n, x, m // 3) + 1 - 4*x for n in range(5)])


def melts():
    """`melt_never` and `melt_law`: a mark 3j, then one or no melting mark 3i + 1, then a mark that does not melt and a long gap"""
    cases = found = 0
    for x in (0, 1, 3):
        for j in (0, 1, 2):
            for y in (0, 1, 2, 5):
                for row in ([], [(1, 2)], [(2, 3)]):
                    for m in (0, 2, 3, 5):
                        i = m // 3
                        P = 4*x + 2*j + 4 + sum(2*a for a, _ in row) + 2*i
                        B = 5*x + 3*j + 5 + y + sum(3*a + 1 + g for a, g in row) + 3*i
                        k, r = divmod(B, 4)
                        law = {P + r % 2} | {P + 1 + r % 2 + tail(n, 5*k + (0, 2, 3, 5)[r], 1 if r < 2 else 0) for n in range(3)}
                        if m % 3: law = set()
                        for b in list(range(P + 8)) + [c + e for c in law if P + 8 <= c < 400 for e in (-1, 0, 1)]:
                            z = k + 2 + 2*max(b - P, 0) // 5 + b // 4
                            L = [1] * (b + 1) + [0] + [1] * x + [3*j] + [1] * y
                            for a, g in row: L += [3*a + 1] + [1] * g
                            assert halts(L + [m] + [1] * z + [5]) == (b in law), (x, j, y, row, m, b)
                            cases += 1; found += b in law
    print(f'{found} halting tails among {cases}, all as in the law')


if __name__ == '__main__':
    if sys.argv[1] == 'blank': blank(int(float(sys.argv[2])) if len(sys.argv) > 2 else 300000)
    elif sys.argv[1] == 'tails': tails()
    elif sys.argv[1] == 'melts': melts()
    else: law()
