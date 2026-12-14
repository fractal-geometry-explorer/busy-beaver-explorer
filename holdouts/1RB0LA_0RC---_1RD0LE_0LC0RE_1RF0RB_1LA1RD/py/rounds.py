"""Exact round-by-round simulator for 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD (14 December 2026).

The run is a sequence of rounds. At the start of round k the tape is

    0^inf 1 0 1 0 1 F> w_k 0^inf          (w_0 = empty, reached at step 14)

A *call* on a word w starts in F with 01 just left of w and ends when the head steps left of those two
cells, in state A, with 00 there. Then 25 steps later the next round starts with w_{k+1} = 10 + Phi(w_k),
where Phi(w) is the word after the call. (Same frame as busycoq SOC_Long49b: "a full round inserts 10
before a single service".)

A call on a word is computed letter by letter. A *letter* is a word l for which one call on l X (X opaque)
runs inside l, except for nested calls that enter X in state F with 01 on their left and are counted;
seg(l) = (l', j, steps) means one call turns l into l' and passes j calls into X. So one call on l r is
l' + Phi^j(r). Letters that cycle under seg are gears and take any number of calls in closed form:
    1010            doubler: unchanged, passes 2 calls per call
    100 -> 010 -> 110 -> 100   radix-3 digit, passes 1, 0, 1 calls (2 per turn: base 3/2)
Other letters (0, and the ports 1011(011)^m 010, 111(011)^m 010, ...) are applied one call at a time.
The right end (no letter fits in the rest) is run directly on the machine.

Usage:
    python3 rounds.py check 21     # compare the first 21 rounds with a plain simulation (word and step)
    python3 rounds.py run 1000 100 # 1000 rounds, report every 100
"""
import sys, math
from functools import lru_cache
sys.setrecursionlimit(100000)

TM = '1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD'
T = {}
for i, g in enumerate(TM.split('_')):
    for b in (0, 1):
        t = g[3*b:3*b+3]
        T[(chr(65+i), b)] = None if t[2] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, t[2])

HALT = 'HALT'

@lru_cache(maxsize=None)
def seg(w):
    """One call on 01 F> w X, X opaque. (w', j, steps), HALT, or None if w is not a letter."""
    full = [0, 1] + [int(c) for c in w]; n = len(w)
    pos = 2; s = 'F'; k = 0; steps = 0
    while True:
        if pos >= n + 2:                      # the head enters X
            if s == 'F' and full[n] == 0 and full[n+1] == 1:
                k += 1; full[n] = 0; full[n+1] = 0; pos = n - 1; s = 'A'   # nested call returns
                if pos < 0: return None
                continue
            return None
        tr = T[(s, full[pos])]
        if tr is None: return HALT
        full[pos] = tr[0]; pos += tr[1]; s = tr[2]; steps += 1
        if steps > 10**6: return None
        if pos < 0:                           # left of the 01: the call returns?
            if s == 'A' and full[0] == 0 and full[1] == 0:
                return (''.join(map(str, full[2:])), k, steps)
            return None

def direct_call(w, maxsteps=10**9):
    """One call on 01 F> w 0^inf by plain simulation: (w', steps)."""
    tape = {-2: 0, -1: 1}
    for i, c in enumerate(w): tape[i] = int(c)
    pos = 0; s = 'F'; n = 0
    while pos >= -2:
        tr = T[(s, tape.get(pos, 0))]
        if tr is None: raise RuntimeError('halt inside a call')
        tape[pos] = tr[0]; pos += tr[1]; s = tr[2]; n += 1
        if n > maxsteps: raise RuntimeError('call too long')
    assert s == 'A' and tape[-2] == 0 and tape[-1] == 0, 'call returned in an unexpected way'
    return ''.join(str(tape.get(i, 0)) for i in range(0, max(tape) + 1)).rstrip('0'), n

@lru_cache(maxsize=None)
def gear(l):
    ph = [l]; ps = []; st = []; cur = l
    for _ in range(8):
        r = seg(cur)
        if not isinstance(r, tuple): return None
        ps.append(r[1]); st.append(r[2]); cur = r[0]
        if cur == l: return tuple(ph), tuple(ps), tuple(st)
        if cur in ph: return None
        ph.append(cur)
    return None

MAXL = 80
class Acc:
    steps = 0
    longest_port = 0

def calls(w, k):
    """Apply k calls to w (blank to the right); exact."""
    out = []
    while k > 0:
        l = None
        for L in range(1, min(MAXL, len(w)) + 1):
            r = seg(w[:L])
            if r == HALT: raise RuntimeError('a call reaches a halting letter: ' + w[:L])
            if isinstance(r, tuple): l = w[:L]; break
        if l is None:                         # the right end
            if len(w.rstrip('0')) > 40: raise RuntimeError('no letter fits: ' + w[:100])
            for _ in range(k):
                w, n = direct_call(w); Acc.steps += n
            out.append(w); return ''.join(out)
        g = gear(l); rest = w[len(l):]
        if g is not None:
            ph, ps, st = g; turns, rem = divmod(k, len(ph))
            j = turns * sum(ps) + sum(ps[:rem])
            Acc.steps += turns * sum(st) + sum(st[:rem])
            out.append(ph[rem]); w = rest; k = j
        else:
            Acc.longest_port = max(Acc.longest_port, len(l))
            l2, j, s0 = seg(l); Acc.steps += s0
            w = l2 + calls(rest, j); k -= 1
    out.append(w)
    return ''.join(out)

def rounds(n):
    """Yield (k, step at which round k starts, w_k)."""
    w = ''; t = 14
    for k in range(n):
        yield k, t, w
        s0 = Acc.steps
        w = '10' + calls(w, 1).rstrip('0')
        t += Acc.steps - s0 + 25

def plain_rounds(maxsteps):
    """Plain simulation: (step, word) at every round start (F with 01 left, not inside another call)."""
    tape = {}; pos = 0; s = 'A'; stack = []; res = []
    for t in range(maxsteps):
        while stack and pos <= stack[-1] - 3: stack.pop()
        if s == 'F' and tape.get(pos-1, 0) == 1 and tape.get(pos-2, 0) == 0:
            if not stack:
                lo = min(tape)
                left = ''.join(str(tape.get(i, 0)) for i in range(lo, pos))
                assert left.lstrip('0') == '10101', left
                res.append((t, ''.join(str(tape.get(i, 0)) for i in range(pos, max(tape) + 1)).rstrip('0')))
            stack.append(pos)
        tr = T[(s, tape.get(pos, 0))]
        if tr is None: raise RuntimeError('halt')
        tape[pos] = tr[0]; pos += tr[1]; s = tr[2]
    return res

if __name__ == '__main__':
    if sys.argv[1] == 'check':
        n = int(sys.argv[2]) if len(sys.argv) > 2 else 15
        plain = plain_rounds(10**7 if n <= 14 else 10**8)
        for (k, t, w), (t2, w2) in zip(rounds(len(plain)), plain):
            assert (t, w) == (t2, w2), (k, t, t2)
        print('rounds 0..%d agree with the plain simulation (step and word)' % (len(plain) - 1))
    else:
        n = int(sys.argv[2]); every = int(sys.argv[3]) if len(sys.argv) > 3 else 100
        last = None
        for k, t, w in rounds(n + 1):
            if k % every == 0 or k == n:
                print('round %d starts at step 10^%.2f, |w| = %d, longest port letter %d'
                      % (k, math.log10(t), len(w), Acc.longest_port), flush=True)
