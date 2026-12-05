"""The halving map of lean/Halving.lean in Python (the F10 list map, ported to this machine), and checks.

    python3 py/halving.py check [STEPS]   run the machine STEPS steps (default 10**8) and confirm that consecutive
                                          `hv` frames it passes are the map's, frame by frame
    python3 py/halving.py run [N]         iterate the map (halving rounds of one block in one step) N times (default
                                          10**7) from hv [] 0 0 [1]: fallbacks, halts, wall chains

Frames as in the Lean file: ('hv', L, a, m, R) is  blk(L) reversed, 1^a D> 0 1^m 0 0 0 blk(R);  ('sw', A, T) is
blk(A) reversed, 0 B> blk(T).  Lists of block lengths, nearest the head first, empty blocks allowed.  `nxt` returns
None where the Lean map stops (the machine halts), and ('fb', frame) where the Lean map hands the frame to the block
map (never seen from blank tape).
"""
import sys

M = "1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC"


def hd(l):
    return l[0] if l else 0


def tl(l):
    return l[1:]


def nxt0(L, a, R):
    if R == [1]:
        return ('hv', tl(L), hd(L), a + 2, [1])
    if R == [2]:
        return ('hv', L, a + 4, 0, [1])
    if len(R) == 1 and R[0] >= 3:
        return ('hv', L, a + 4, R[0] - 2, [1])
    if len(R) >= 2 and R[0] == 1 and R[1] == 0:
        return ('hv', tl(L), hd(L), a + 2, [1] + R[2:])
    if len(R) >= 2 and R[0] >= 2 and R[1] == 0:
        return ('sw', [R[0], a + 4] + L, R[2:])
    if len(R) >= 3 and R[0] >= 2 and R[1] >= 1 and R[2] == 0:
        return ('sw', [R[1] + 2, R[0] - 2, a + 4] + L, R[3:])
    if len(R) == 2 and R[0] >= 2 and R[1] >= 1:
        return ('hv', [a + 4] + L, R[0] - 2, R[1], [1])
    return ('fb', ('hv', L, a, 0, R))


def nxtS(A, T):
    if len(T) == 1 and T[0] >= 1:
        return ('hv', tl(A), hd(A), T[0] - 1, [1])
    if len(T) >= 2 and T[0] >= 1 and T[1] == 0:
        return ('sw', [T[0] + 1] + A, T[2:])
    return ('fb', ('sw', A, T))


def nxt(f):
    if f[0] == 'sw':
        return nxtS(f[1], f[2])
    _, L, a, m, R = f
    if m >= 2:
        return ('hv', L, a + 1, m - 2, [hd(R) + 1] + tl(R))
    if m == 1:
        if a >= 1:
            return ('hv', tl(L), hd(L), a - 1, [1, 0] + R)
        return None if hd(L) == 0 else ('fb', f)
    return nxt0(L, a, R)


def fast(f):
    """nxt, with all halving rounds of one block in one step."""
    if f[0] == 'hv' and f[3] >= 2:
        _, L, a, m, R = f
        k = m // 2
        return ('hv', L, a + k, m - 2 * k, [hd(R) + k] + tl(R))
    return nxt(f)


START = ('hv', [], 0, 0, [1])     # step 10 of the run from blank tape


def machine_hv_frames(steps):
    """(step, frame) at each hv frame of the machine's run: state D on a 0 followed by 1^m 0 0 0."""
    t = {}
    for i, g in enumerate(M.split('_')):
        for b in range(2):
            x = g[3 * b:3 * b + 3]
            t[(i, b)] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
    W = 1 << 24
    tape = bytearray(W)
    pos = lo = hi = W // 2
    st = 0

    def blocks(cells):
        out, cur = [], 0
        for c in cells:
            if c:
                cur += 1
            else:
                out.append(cur)
                cur = 0
        out.append(cur)
        return out

    for n in range(steps):
        s = tape[pos]
        if st == 3 and s == 0:
            j = pos + 1
            while tape[j]:
                j += 1
            if tape[j + 1] == 0 and tape[j + 2] == 0 and j <= hi:
                k = lo
                while k < pos and tape[k] == 0:
                    k += 1
                left = blocks(list(tape[k:pos])[::-1]) if k < pos else [0]
                e = hi
                while e > j + 2 and tape[e] == 0:
                    e -= 1
                R = blocks(list(tape[j + 3:e + 1])) if e > j + 2 else []
                yield n, ('hv', left[1:], left[0], j - pos - 1, R)
        tr = t[(st, s)]
        if tr is None:
            yield n, None
            return
        w, d, st = tr
        tape[pos] = w
        pos += d
        lo, hi = min(lo, pos), max(hi, pos)


def norm(f):
    """Drop trailing empty blocks (blk does not see them)."""
    if f is None or f[0] != 'hv':
        return f
    _, L, a, m, R = f
    L, R = list(L), list(R)
    while L and L[-1] == 0:
        L.pop()
    while R and R[-1] == 0:
        R.pop()
    return ('hv', L, a, m, R)


def check(steps):
    f, count = None, 0
    for n, g in machine_hv_frames(steps):
        if g is None:
            sys.exit(f'the machine halted at step {n}')
        if f is None:
            if n != 10 or norm(g) != START:
                sys.exit(f'first hv frame {g} at step {n}, expected {START} at step 10')
        else:
            # run the map (sweep frames in between) until the next hv frame
            h = nxt(f)
            while h is not None and h[0] == 'sw':
                h = nxt(h)
            if h is None or h[0] == 'fb' or norm(h) != norm(g):
                sys.exit(f'step {n}: map gives {h} after {f}, machine {g}')
        f = norm(g)
        count += 1
    print(f'{steps} machine steps: {count} hv frames, each the map\'s image of the one before')


def v2(u):
    k = 0
    while u % 2 == 0:
        u //= 2
        k += 1
    return k


def run(N):
    """Iterate the map; report wall chains (odd steps with no block on the left: hv [] w 1 R; with u = w + 2 each
    chain step takes u to u/2 while u is even, and the map stops at u = 4, so a chain halts iff it starts at a power
    of two) and frames with a = 0 away from the wall."""
    f = START
    chains, inchain, maxv, maxu, pow2 = 0, False, 0, 0, 0
    nonwall_a0 = 0
    expect = 0.0     # sum over chain starts of 1/(u ln 2): the chance of a power of two if u were a random size
    for k in range(1, N + 1):
        if f[0] == 'hv' and f[3] == 1 and not f[1] and f[2] >= 1:
            if not inchain:
                u = f[2] + 2
                chains += 1
                maxv = max(maxv, v2(u))
                maxu = max(maxu, u)
                if u & (u - 1) == 0:
                    pow2 += 1
                expect += 1 / (u * 0.6931471805599453)
            inchain = True
        if f[0] == 'hv' and f[3] == 0:
            inchain = False
        if f[0] == 'hv' and f[2] == 0 and f[1]:
            nonwall_a0 += 1
        g = fast(f)
        if g is None:
            print(f'map step {k}: {str(f)[:200]} -> HALT')
            return
        if g[0] == 'fb':
            print(f'map step {k}: {str(f)[:200]} -> handed to the block map')
            return
        f = g
        if k % (N // 10 or 1) == 0:
            tot = (sum(f[1]) + f[2] + f[3] + sum(f[4])) if f[0] == 'hv' else sum(f[1]) + sum(f[2])
            print(f'map step {k}: cells in blocks {tot}; wall chains {chains} (largest start u {maxu}, most halvings '
                  f'{maxv}, from a power of two {pow2}, expected by chance {expect:.3f}); a = 0 away from the wall {nonwall_a0}', flush=True)
    print('no halt, no fallback')


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    arg = int(float(sys.argv[2])) if len(sys.argv) > 2 else None
    if cmd == 'check':
        check(arg or 10 ** 8)
    else:
        run(arg or 10 ** 7)
