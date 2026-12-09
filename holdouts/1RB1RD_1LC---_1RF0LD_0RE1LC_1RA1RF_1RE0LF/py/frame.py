"""The token map `next` of lean/Frame.lean, in Python, with the machine steps of each case (from Macro.lean).
Lists are nearest-first, as in Lean.  `python3 frame.py T` runs the orbit from `start` to T machine steps and
prints the number of orbit steps; it also cross-checks against macro.py at every LS state."""
import sys
def hd(L): return L[0] if L else 0
def tl(L): return L[1:]
def nxt(s):
    """returns (new state, machine steps) or None (halt)."""
    ph, x, L, R = s
    if ph == 'LS':
        m = x
        if m == 0: return ('Ds', 2, L, R), 4
        mm = m - 1
        if mm % 2 == 1:
            k = mm // 2; return ('Fs', 2 * k + 1, [2] + L, R), 4 * k + 8
        k = mm // 2
        return ('LS', hd(tl(L)) + 2, tl(tl(L)), [hd(L)] + [1] * k + R), 2 * k + hd(L) + 9
    if ph == 'Fs':
        cb = x
        if not R: return ('LS', cb + 2, L, []), 4
        z = R[0]
        if z == 0:
            RR = R[1:]
            RR = [cb + 1 + RR[0]] + RR[1:] if RR else []
            return ('Es', hd(L) + 1, tl(L), RR), cb + 2
        if z == 1: return ('Fs', cb + 2, L, R[1:]), 2
        if z == 2: return ('Ds', cb + 3, L, R[1:]), 3
        if z == 3: return None
        return ('LS', cb + 2, L, [z - 4] + R[1:]), 4
    if ph == 'Ds':
        cb = x
        if not R: return ('Es', 0, [cb] + L, []), 1
        z = R[0]
        if z == 0:
            if cb == 0: return ('Fs', hd(L) + 1, tl(L), R), 2
            return ('LS', cb - 1, L, R[1:]), 1
        return ('Es', 0, [cb] + L, [z - 1] + R[1:]), 1
    if ph == 'Es':
        cb = x
        if not R: return ('LS', cb + 1, L, []), 3
        z = R[0]
        if z == 0: return ('Fs', cb + 1, L, R[1:]), 1
        if z == 1: return ('Ds', cb + 2, L, R[1:]), 2
        if z == 2: return None
        return ('LS', cb + 1, L, [z - 3] + R[1:]), 3
if __name__ == '__main__':
    from macro import Macro, INF
    T = int(sys.argv[1]); s = ('LS', 0, [], []); time = 2; n = 0
    m = Macro(); checks = 0
    marks = {10**k for k in range(3, 13)}
    while time < T:
        if s[0] == 'LS':
            assert m.t == time and m.n == s[1] + 1 and m.L == s[2][::-1] and m.R[::-1][:-1] == s[3], (time, s, m.t, m.n)
            checks += 1; m.run_ls()
        r = nxt(s)
        if r is None: print('HALT', s, time); break
        s, d = r; time += d; n += 1
    print('orbit steps', n, 'machine steps', time, 'LS states cross-checked with macro.py', checks)
