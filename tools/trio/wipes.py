#!/usr/bin/env python3
"""The 14 numbers that lean/Passage.lean takes as its hypothesis `Counts`, worked out by pow3.

  wipes.py lean                 the remainders in the Lean file against the whole counts below
  wipes.py small POW3           pow3 against the definition `wc` of lean/Digits.lean, on numbers of up to 3000 digits
  wipes.py run POW3 FILE K      the counts below against pow3; FILE holds the digits of 2^K (pow3 build DIR K), 64543872917 <= K <= 64543873011

An entry (M, k, n, r) of `countData` says (wc M (shown M k)).1 % n = r, and shown M k = (32 * 2^k + B) / 81 mod 3^M (theorem shown_eq), with
the B of theorem wipe_offsets. Entries and offsets are read from the Lean file."""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
# (M, k, looks, visits sent on), from pow3. Lean proves the visits from the leading digits (lean/Lead.lean).
WIPES = [(40722649898, 64543873011, 40722620030, 5), (40722649898, 64543873012, 40722950250, 0), (40722649898, 64543873013, 40722875459, 0),
         (40722649898, 64543873014, 40722864527, 0), (40722649898, 64543873015, 40722624420, 1), (40722649898, 64543873016, 40722686723, 1),
         (40722649898, 64543873017, 40722777346, 5), (40722649898, 64543873018, 40722849598, 0), (40722649898, 64543873019, 40722652962, 1),
         (40722649898, 64543873020, 40722542656, 1), (40722649898, 64543873021, 40722604008, 2), (40722649898, 64543873022, 40722775703, 0),
         (40722649898, 64543873023, 40722721870, 0), (40722649897, 64543873024, 40722828117, 1)]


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
    """[((M, k, looks, visits), B)], after checking that Lean's entries say the same"""
    t = open(os.path.join(HERE, 'lean', 'Passage.lean')).read()
    d = t[t.index('def countData'):t.index('def Counts')]
    d = [tuple(map(int, x)) for x in re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', d)]
    b = t[t.index('theorem wipe_offsets'):]; b = eval(re.search(r'=\s*(\[[-\d, ]*\]) := by', b).group(1))
    assert len(d) == len(b) == len(WIPES) == 14
    for (M, k, n, r), (M2, k2, c, _) in zip(d, WIPES): assert (M, k, r) == (M2, k2, c % n), k
    return list(zip(WIPES, b))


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
    print('14 entries,', bad, 'differ'); return bad


if __name__ == '__main__':
    if sys.argv[1:] == ['lean']: print(len(data()), 'entries of the Lean file agree with the counts'); sys.exit()
    if len(sys.argv) == 3 and sys.argv[1] == 'small': sys.exit(small(sys.argv[2]) != 0)
    if len(sys.argv) == 5 and sys.argv[1] == 'run': sys.exit(run(sys.argv[2], sys.argv[3], int(sys.argv[4])) != 0)
    print(__doc__); sys.exit(2)
