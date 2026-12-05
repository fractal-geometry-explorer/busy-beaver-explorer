"""The list map shared by the F10 doubled pair (`nxt` in lean/Doubling.lean), and a check against both machines.

    python3 listmap.py check [K]    simulate both machines directly and confirm that their first K records
                                    (default 40) are the records the map predicts, in order
    python3 listmap.py run [N]      run the map (halving rounds done in one step) for N records (default 10**5)

Frames are ('rd', l) and ('hv', l, a, m, q, ys), as in the Lean file. A record list l = [b1, ..., bk] lists the
blocks of ones nearest the head first; Y shows it as 0^inf 1^bk 0 ... 1^b1 0 1 D> 0^inf, X with every block doubled
and the end 0 1 1 A> 0^inf.
"""
import sys

X = '1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA'
Y = '1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA'


def lead1(l):
    k = 0
    while k < len(l) and l[k] == 1:
        k += 1
    return k, l[k:]


def bump(l):
    return [1] if not l else [l[0] + 1] + l[1:]


def nxt(f):
    """One step of the map, exactly as `F10.nxt`; None means the machines halt."""
    if f[0] == 'rd':
        k, rest = lead1(f[1])
        if not rest or rest[0] < 2:
            return None
        b, l2 = rest[0] - 2, rest[1:]
        return ('hv', l2[1:], l2[0] if l2 else 0, b, 0, [1] * k)
    _, l, a, m, q, ys = f
    if m >= 2:
        return ('hv', l, a + 1, m - 2, q + 1, ys)
    if m == 0:
        return ('rd', ys[::-1] + [q + 1, a + 2] + bump(l))
    if a == 0:
        return None
    return ('hv', l[1:], l[0] if l else 0, a - 1, 0, [q + 2] + ys)


def fast(f):
    """Like nxt, but all halving rounds of one block in one step."""
    if f[0] == 'hv' and f[3] >= 2:
        _, l, a, m, q, ys = f
        k = m // 2
        f = ('hv', l, a + k, m - 2 * k, q + k, ys)
    return nxt(f)


def next_record(l):
    """The record after rd l, or None if the machines halt first."""
    f = ('rd', l)
    while True:
        f = fast(f)
        if f is None or f[0] == 'rd':
            return f and f[1]


def parse(s):
    t = {}
    for i, g in enumerate(s.split('_')):
        for b in range(2):
            x = g[3 * b:3 * b + 3]
            t[(chr(65 + i), b)] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, x[2])
    return t


def record_tape(l, double):
    """The cells left of the head at record l, nearest first."""
    out = [1, 1, 0] if double else [1, 0]
    for b in l:
        out += [1] * (2 * b if double else b) + [0]
    return out


def machine_records(M, K):
    """Yield (step, left cells nearest first) each time M stands on a fresh cell at the right end in the record
    state with blank to its right."""
    t = parse(M)
    st_rec = 'A' if M == X else 'D'
    tape, pos, st, lo, hi, n = {}, 0, 'A', 0, 0, 0
    while True:
        tr = t[(st, tape.get(pos, 0))]
        if tr is None:
            yield n, None
            return
        w, d, st = tr
        tape[pos] = w
        pos += d
        n += 1
        lo, hi = min(lo, pos), max(hi, pos)
        if pos == hi and st == st_rec:
            cells = [tape.get(i, 0) for i in range(pos - 1, lo - 1, -1)]
            while cells and cells[-1] == 0:
                cells.pop()
            yield n, cells + [0]


def check(K):
    recs, l = [], [3, 1]
    while len(recs) < K and l is not None:
        recs.append(l)
        l = next_record(l)
    for M, double in ((Y, False), (X, True)):
        want = [record_tape(r, double) for r in recs]
        i = 0
        for n, cells in machine_records(M, K):
            if cells is None:
                sys.exit(f'{M} halted at step {n} after {i} records')
            if cells == want[i]:
                i += 1
                if i == len(want):
                    print(f'{M}: records 1..{i} of the map seen in order, the last at step {n}')
                    break
    print('ok')


def run(N):
    l = [3, 1]
    for i in range(1, N + 1):
        l2 = next_record(l)
        if l2 is None:
            print(f'record {i}: {l} -> HALT')
            return
        l = l2
        if i % (N // 10 or 1) == 0:
            print(f'record {i}: {len(l)} blocks, sum {sum(l)}, max {max(l)}, head {l[:8]}')


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    arg = int(sys.argv[2]) if len(sys.argv) > 2 else None
    if cmd == 'check':
        check(arg or 40)
    else:
        run(arg or 10 ** 5)
