#!/usr/bin/env python3
"""The 15 numbers that lean/Passage.lean takes as its hypothesis `WipeFacts`, worked out by pow3.

  wipes15.py small POW3          pow3 against the definition `wc` of lean/Digits.lean, on numbers of up to 3000 digits
  wipes15.py run POW3 FILE K     the 15 entries of `wipeData`; FILE holds the digits of 2^K (pow3 build DIR K), 64543872917 <= K <= 64543873011

An entry (M, k, c, e) says wc M (shown M k) = (c, e), and shown M k = (32 * 2^k + B) / 81 mod 3^M (theorem shown_eq), with the B of
theorem wipe_offsets. Entries and offsets are read from the Lean file."""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))


def wc(m, v):
    """`wc` of lean/Digits.lean, as a loop"""
    c = e = 0
    for m in range(m - 1, -1, -1):
        v, d = divmod(v, 3)
        if d == 1: c += 2
        elif d == 2:
            c += 1; v += 4; e += v // 3 ** m; v %= 3 ** m
    return c, e


class Pow3:
    def __init__(s, exe, path, K):
        s.p = subprocess.Popen([exe, 'serve', path, str(K)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        r = s.p.stdout.readline(); assert r.startswith('ready'), r

    def wipe(s, a, b, lim):
        s.p.stdin.write(f'w {a} {b} 1 4 {lim}\n'); s.p.stdin.flush()
        r = s.p.stdout.readline(); assert not r.startswith('error'), r
        c, e, d = map(int, r.split()); assert d == lim
        return c, e


def data():
    t = open(os.path.join(HERE, 'lean', 'Passage.lean')).read()
    d = t[t.index('def wipeData'):t.index('def WipeFacts')]
    d = [tuple(map(int, x)) for x in re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', d)]
    b = t[t.index('theorem wipe_offsets'):]; b = eval(re.search(r'=\s*(\[[-\d, ]*\]) := by', b).group(1))
    assert len(d) == len(b) == 15
    return list(zip(d, b))


def small(exe):
    n = bad = 0; seen = set(); offs = [(k % 1458, b) for (_, k, _, _), b in data()]
    with tempfile.TemporaryDirectory() as tmp:
        for K in (1500, 3000, 4500):
            subprocess.run([exe, 'build', tmp, str(K)], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            s = Pow3(exe, f'{tmp}/digits.{K}', K)
            for a in range(5, 119):
                k = K + a - 5; full = len_3(2 ** k)
                for r, b in offs:
                    if (32 * 2 ** k + b) % 81: continue
                    for M in (full + 9, full, full - 1, full - 2, full - 5, full - 60):
                        want = wc(M, (32 * 2 ** k + b) // 81 % 3 ** M); got = s.wipe(2 ** a, b, M)
                        n += 1; bad += want != got; seen.add(want[1])
                        if want != got: print('DIFFERS', K, a, b, M, want, got)
    print(f'{n} wipes, visits sent on {sorted(seen)}, {bad} differ'); return bad


def len_3(x):
    n = 0
    while x: x //= 3; n += 1
    return n


def run(exe, path, K):
    s = Pow3(exe, path, K); bad = 0
    for (M, k, c, e), b in data():
        got = s.wipe(2 ** (k + 5 - K), b, M); ok = got == (c, e); bad += not ok
        print(M, k, b, *got, 'ok' if ok else f'DIFFERS from {c} {e}', flush=True)
    print('15 entries,', bad, 'differ'); return bad


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == 'small': sys.exit(small(sys.argv[2]) != 0)
    if len(sys.argv) == 5 and sys.argv[1] == 'run': sys.exit(run(sys.argv[2], sys.argv[3], int(sys.argv[4])) != 0)
    print(__doc__); sys.exit(2)
