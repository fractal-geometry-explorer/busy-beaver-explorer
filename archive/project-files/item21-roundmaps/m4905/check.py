"""Check model.step against the plain machine: from enc(s) the machine reaches enc(step(s)) (translation
invariant comparison, at least one step), or halts when step says so."""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py')
import model
from eng import TR


def strip(L, R):
    return L.lstrip('0'), R.rstrip('0')


def reach(s, s2, maxn=2 * 10 ** 6):
    L, q, R = model.enc(s)
    tape = {}
    for i, c in enumerate(L):
        if c == '1':
            tape[i - len(L)] = 1
    for i, c in enumerate(R):
        if c == '1':
            tape[i] = 1
    h = 0
    ones = len(tape)
    if s2 is not None:
        L2, q2, R2 = model.enc(s2)
        L2, R2 = strip(L2, R2)
        ones2 = L2.count('1') + R2.count('1')
        dl, dr = len(L2), len(R2)
    for n in range(1, maxn):
        b = tape.get(h, 0)
        t = TR[(q, b)]
        if t is None:
            return ('halt', n) if s2 is None else ('HALTED', n)
        w, d, q = t
        if w:
            if not b:
                ones += 1
            tape[h] = 1
        else:
            if b:
                ones -= 1
            tape.pop(h, None)
        h += d
        if s2 is not None and q == q2 and ones == ones2:
            lo = min(tape)
            hi = max(tape)
            if (h - lo if lo < h else 0) != dl or (hi - h + 1 if hi >= h else 0) != dr:
                continue
            Ls = ''.join('1' if tape.get(i) else '0' for i in range(min(lo, h), h)).lstrip('0')
            Rs = ''.join('1' if tape.get(i) else '0' for i in range(h, max(hi, h) + 1)).rstrip('0')
            if Ls == L2 and Rs == R2:
                return ('ok', n)
    return ('timeout', maxn)


def round_model(bl, maxmv=10000):
    s = ('A', tuple(bl))
    labels = []
    for _ in range(maxmv):
        s2, lab = model.step(s)
        labels.append(lab)
        if s2 is None:
            return 'halt', labels
        s = s2
        if s[0] == 'A':
            return list(s[1]), labels
    return 'moves', labels
