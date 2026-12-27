"""The layered digit map of Layers.lean (runL on sched3 (2^k)), run forward from width 13, with the long runs of
visits counted rather than listed.

usage: python3 tools/trio/layers.py 80 [--machine 1|2|3] [--invariant] [--no-shrink]
The third machine (default) starts at width 13 (Long4.lean), the first two at width 1 with the visits E^N C^(3N) (Uni.lean).
The tape right of the third block is a list of layers, each k copies of the word 011 and then a block of base-3 digits.
011 turns a look (C) into two visits in E and a visit in E into a look. A block counts visits in E (incB) and is wiped by
looks (lookB); a look that passes the whole block reaches the next layer, a carry out of the top passes an E on. An E
past the last layer writes a new 011, a look there adds a digit 0 to the last block. A pair "2 1" at the bottom of a
block moves up one digit per look; those looks are taken in one leap. The map breaks off where a visit in E meets a
half-cleared digit (a hole) below the top digit of a block; the run prints that width. Layers.lean covers all of this.

A visit in E that meets a hole at the top digit of a block, when the next layer has one 011, turns the hole 0000 into 0110,
which with that 011 reads 011 0011: the block loses its top digit and the next block gains a digit 0 at its bottom (in
Layers.lean: hole_E, w6_U, the marker A). With --no-shrink the run stops there instead (width 74).

With --invariant it also checks, in every width from 37 on, the three facts of the argument in tools/trio/README.md
("Why the layered map goes on"): the long block holds v' = 8(bE(N/2) div 81 + |W3|) when the looks come, is wiped to 0
by them and then holds 8(bE(N) div 81); it passes on E^5 first exactly when the wipe of v' ends at the glider 5; and the
small block gets 5 looks in those widths and otherwise only visits in E."""
import sys, subprocess, re, os, bisect
sys.set_int_max_str_digits(0)
here = os.path.dirname(os.path.abspath(__file__))
def table(script, name):
    txt = subprocess.run([sys.executable, os.path.join(here, script)], capture_output=True, text=True).stdout
    body = txt[txt.index(f'def {name} : Nat'):].split('\n\n')[0]
    out = {}
    for line in body.split('\n')[1:]:
        m = re.match(r'  \| (\d+) => (.*)', line)
        if m:
            v = m.group(2)
            out[int(m.group(1))] = int(v) if v.isdigit() else re.findall(r'\.([A-F])', v)
    return out
W2, f2 = table('digits3.py', 'W'), table('digits3.py', 'f')
W3, f3 = table('block3.py', 'W3'), table('block3.py', 'f3')
def bE(N): return 2 * (2 * N - f2.get(2 * N % 27, 0))
def vst(N): return bE(N // 2) % 81
def sched3_runs(N):
    v = vst(N)
    runs = [('E', len(W3.get(v, []))), ('C', 2 * N // 27 - f3.get(v, 0) + len(W2.get(2 * N % 27, []))), ('E', bE(N) // 81)]
    return [r for r in runs if r[1] > 0]
class Break(Exception): pass
SHRINK = '--no-shrink' not in sys.argv
SHRINKS, WIDTH = [], [0]
H = 'h'
class Block:
    """digits by position (0 = lowest), only the nonzero ones stored; m = number of digits"""
    def __init__(s, m, digits): s.m = m; s.d = {i: v for i, v in digits.items() if v}; s.keys = sorted(s.d)
    def set(s, i, v):
        if v == 0:
            if i in s.d: del s.d[i]; s.keys.remove(i)
        else:
            if i not in s.d: bisect.insort(s.keys, i)
            s.d[i] = v
    def add(s, n, i=0):
        """n visits in E at digit i; returns the number of E's carried out of the top, or ('hole', i, n) where
        n carries reach a hole at digit i"""
        while n:
            if i >= s.m: return n
            d = s.d.get(i, 0)
            if d == H: return ('hole', i, n)
            t = d + n; s.set(i, t % 3); n = t // 3; i += 1
        return 0
    def looks(s, n):
        """n looks; returns the runs passed on to the next layer"""
        out = []
        def emit(sym, c):
            if c <= 0: return
            if out and out[-1][0] == sym: out[-1] = (sym, out[-1][1] + c)
            else: out.append((sym, c))
        while n > 0:
            if not s.keys: emit('C', n); return out
            p = s.keys[0]; d = s.d[p]
            if d == 2 and s.d.get(p + 1) == 1:
                q = s.keys[2] if len(s.keys) > 2 else s.m
                j = min(n, q - p - 2)
                if j > 0:
                    s.set(p, 0); s.set(p + 1, 0); s.set(p + j, 2); s.set(p + j + 1, 1); n -= j; continue
            n -= 1
            if d == 1: s.set(p, H)
            elif d == H: s.set(p, 0)
            else: s.set(p, 0); emit('E', s.add(4, p + 1))
        return out
def through_U(k, runs):
    for _ in range(k):
        new = []
        for sym, c in runs:
            r = ('E', 2 * c) if sym == 'C' else ('C', c)
            if new and new[-1][0] == r[0]: new[-1] = (r[0], new[-1][1] + r[1])
            else: new.append(r)
        runs = new
    return runs
def feed(layers, i, runs):
    for sym, c in runs:
        if i == len(layers):
            if sym == 'C': layers[-1][1].m += c; continue
            layers.append([1, Block(0, {})])
            if c > 1: feed(layers, i, [('E', c - 1)])
            continue
        k, b = layers[i]
        for s, n in through_U(k, [(sym, c)]):
            if s == 'C': out = b.looks(n)
            else:
                r = b.add(n)
                if isinstance(r, tuple):
                    # the first carry turns the hole 0000 into 0110: with the 011 of the next layer that is
                    # 011 0011, so the block loses its top digit and the next block gains a digit 0 at its bottom
                    _, j, left = r
                    if not SHRINK or j != b.m - 1 or i + 1 >= len(layers) or layers[i + 1][0] != 1:
                        raise Break(f'a visit in E meets a hole at digit {j} of a block of {b.m}')
                    b.set(j, 0); b.m -= 1; nb = layers[i + 1][1]
                    nb.d = {q + 1: v for q, v in nb.d.items()}; nb.keys = [q + 1 for q in nb.keys]; nb.m += 1
                    SHRINKS.append((WIDTH[0], i)); r = left - 1
                out = [('E', r)]
            out = [r for r in out if r[1] > 0]
            if out: feed(layers, i + 1, out)
def show(layers):
    return ' | '.join(f'(011)^{k} block of {b.m if b.m < 10**30 else "about 2^%d" % (b.m.bit_length() - 1)}: ' + ' '.join(f'{i}:{b.d[i]}' for i in b.keys[:6]) +
                      (' ...' if len(b.keys) > 6 else '') for k, b in layers)
def value(b): return sum(v * 3 ** i for i, v in b.d.items())
def wipe_end(v):
    """the wipe of a block of value v by looks: 0, or the glider 5 (a pair 2 1)"""
    while v:
        while v % 3 == 0: v //= 3
        if v == 5: return 5
        v = (v - 1) // 3 if v % 3 == 1 else (v + 10) // 3
    return 0
def zero(b): return not b.keys
def check_looks():
    """wrap Block.looks: record each run of looks that is not on a zero block, does not wipe the block, and is not a run of
    5 looks on a block of at most 3 digits with no hole"""
    odd = []
    plain = Block.looks
    def looks(b, n):
        z0, m, holes = zero(b), b.m, any(b.d[i] == H for i in b.keys)
        out = plain(b, n)
        if not (z0 or zero(b) or (m <= 3 and n == 5 and not holes)): odd.append((WIDTH[0], m, n))
        return out
    Block.looks = looks
    return odd
if __name__ == '__main__':
    machine = sys.argv[sys.argv.index('--machine') + 1] if '--machine' in sys.argv else '3'
    if machine == '3':        # Long4.lean: width 13, (011)^6 and d13, visits sched3
        k0, layers = 13, [[6, Block(2675, dict(enumerate([2, 1, 2, 2, 1, 0, 2])))]]
        runs = sched3_runs
    else:                     # Uni.lean: width 1, visits E^N C^(3N)
        k0 = 1
        layers = [[2, Block(5, {})]] if machine == '1' else [[0, Block(2, {})]]
        runs = lambda N: [('E', N), ('C', 3 * N)]
    INV = '--invariant' in sys.argv
    if INV:
        # 5 looks on a block of at most 3 digits with no hole leave a hole only at its top digit (1 to 4 can leave one lower)
        import itertools
        for m in (1, 2, 3):
            for ds in itertools.product(range(3), repeat=m):
                for n in (5,):
                    b = Block(m, dict(enumerate(ds))); b.looks(n)
                    assert all(i == m - 1 for i in b.keys if b.d[i] == H), (ds, n)
        print('5 looks on blocks of 1 to 3 digits: a hole only at the top', flush=True)
        odd = check_looks()
    for k in range(k0, int(sys.argv[1])):
        WIDTH[0] = k; N = 2 ** k
        seen = []
        if INV and machine == '3' and k >= 37:
            v = vst(N); vp = 8 * (bE(N // 2) // 81 + len(W3.get(v, [])))
            assert value(layers[0][1]) + 8 * len(W3.get(v, [])) == vp, k
            feed0 = feed
            def feed(L, i, runs):
                if i == 1: seen.append(runs)
                return feed0(L, i, runs)
        try: feed(layers, 0, runs(N))
        except Break as e: print('breaks off in width', k, ':', e); break
        if INV and machine == '3' and k >= 37:
            feed = feed0
            assert value(layers[0][1]) == 8 * (bE(N) // 81), k
            glider = wipe_end(vp) == 5
            assert len(seen) == 1 and [s for s, _ in seen[0]] == (['E', 'C'] if glider else ['C']), k
            assert not glider or seen[0][0][1] == 5, k
        print(k, show(layers)[:300], flush=True)
    print('blocks shortened at (width, layer):', SHRINKS)
    if INV:
        last = max((w for w, _, _ in odd), default=k0 - 1)
        print(f'every run of looks from width {last + 1} to {k} was on a zero block, wiped its block, or was 5 looks '
              f'on a block of at most 3 digits with no hole; before that: {odd[-5:]}')
