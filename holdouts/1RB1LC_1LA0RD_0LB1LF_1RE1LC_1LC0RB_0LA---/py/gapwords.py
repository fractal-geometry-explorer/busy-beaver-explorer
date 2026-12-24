"""gapwords.py: the event tapes of this machine as words of gaps between 1s, and tests of the no-halt lemma.

An event is the one of py/twoblock.py and ctxround.py (head in state B on a 1 with only 0s to its right); the tape
is read leftwards from the head and written as the list of gaps (numbers of 0s) between consecutive 1s.  A block of
3-cell words is a run of gaps 2, written T; the separators between blocks are the other gaps.  A round is the run
from one event to the next (simulated exactly, by a C program compiled on first use).

    python3 gapwords.py examples           two tapes with long blocks that halt, round by round, and one that does not
    python3 gapwords.py closure LO [SEC]   close the set of skeletons under rounds, block lengths re-chosen freely
                                           (>= LO) at every step, for SEC seconds; reports skeletons that halt
    python3 gapwords.py runs [KMAX MMAX]   true runs (lengths never re-chosen) from every two-block tape of four
                                           shapes of twoblock.py with k < KMAX, m < MMAX (default 41, 81), each run
                                           until the tape is longer than 1,500 cells; counts halts
    python3 gapwords.py tails              how one round changes the far tail, for 24 two-block classes
    python3 gapwords.py family A [A ...]   the three-block tapes 0 0 T^A 1 0 T^b 1 T^c 3 (b <= 60, c <= 44) that halt
                                           within 12 rounds
    python3 gapwords.py census [KMAX MMAX] true runs as in "runs" (default 31, 61, to 900 cells): every tape that
                                           ends in T 3 or T 3 1, by skeleton and size of its first block

Everything here is exact simulation of finite tapes: trusted computation, no proof.
"""
import collections, itertools, os, random, subprocess, sys, tempfile, time

M = '1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---'
C_SRC = r'''
/* ev MACHINE(mirrored already) STATE SYM CAP : lines "WORD" or "WORD ?" (cells beyond WORD unknown).
 * prints: ok STEPS OFF DEPTH WORD | HALT STEPS DEPTH | PEEK STEPS | CAP
 * OFF = start position minus new head position; DEPTH = deepest cell index read (0 = start cell);
 * in ? mode WORD is the cells from the head up to the end of the known part. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int W[6][2], D[6][2], S[6][2];
int main(int argc, char **argv) {
    const char *m = argv[1];
    for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) {
        const char *s = m + 7 * i + 3 * b;
        if (s[2] == '-') S[i][b] = -1; else { W[i][b] = s[0] - '0'; D[i][b] = s[1] == 'R' ? 1 : -1; S[i][b] = s[2] - 'A'; }
    }
    int ES = argv[2][0] - 'A', EB = argv[3][0] - '0'; long long cap = (long long)atof(argv[4]);
    static char line[1 << 24];
    while (fgets(line, sizeof line, stdin)) {
        long long n = (long long)strcspn(line, " \r\n"); int unk = strchr(line, '?') != NULL;
        long long NT = 64 * n + (1 << 20); unsigned char *tape = calloc(NT, 1); long long p0 = NT / 2, pos = p0, lo = p0, mx = p0, hi = p0 + n - 1; int st = ES;
        for (long long i = 0; i < n; i++) tape[p0 + i] = line[i] == '1';
        long long k = 0; int done = 0;
        while (k < cap) {
            if (unk && pos >= p0 + n) { printf("PEEK %lld\n", k); done = 1; break; }
            int b = tape[pos]; k++;
            if (pos > mx) mx = pos;
            if (S[st][b] < 0) { printf("HALT %lld %lld\n", k, mx - p0); done = 1; break; }
            tape[pos] = W[st][b]; if (pos > hi) hi = pos; if (pos < lo) lo = pos;
            pos += D[st][b]; st = S[st][b];
            if (pos < 4 || pos > NT - 4) { printf("CAP\n"); done = 1; break; }
            if (st == ES && tape[pos] == EB) {
                long long q = lo; while (q < pos && !tape[q]) q++;
                if (q >= pos) {
                    long long z = hi; if (!unk) while (z > pos && !tape[z]) z--;
                    printf("ok %lld %lld %lld ", k, p0 - pos, mx - p0);
                    for (long long p = pos; p <= z; p++) putchar('0' + tape[p]);
                    putchar('\n'); done = 1; break;
                }
            }
        }
        if (!done) printf("CAP\n");
        fflush(stdout); free(tape);
    }
    return 0;
}
'''
_EXE = None


def mirror(machine):
    return machine.replace('L', 'x').replace('R', 'L').replace('x', 'R')


class Ev:
    """ev(word) -> ('ok', steps, offset, depth, word') | ('HALT', steps, depth) | ('CAP',)"""
    def __init__(self, cap=10 ** 8):
        global _EXE
        if _EXE is None:
            d = tempfile.mkdtemp()
            open(os.path.join(d, 'ev.c'), 'w').write(C_SRC)
            _EXE = os.path.join(d, 'ev')
            subprocess.check_call(['gcc', '-O2', '-o', _EXE, os.path.join(d, 'ev.c')])
        self.p = subprocess.Popen([_EXE, mirror(M), 'B', '1', str(cap)], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, text=True, bufsize=1)

    def __call__(self, word):
        self.p.stdin.write(word + '\n'); self.p.stdin.flush()
        f = self.p.stdout.readline().split()
        if f[0] == 'ok':
            return ('ok', int(f[1]), int(f[2]), int(f[3]), f[4] if len(f) > 4 else '')
        return tuple([f[0]] + [int(x) for x in f[1:]])


def gaps(w):
    return [len(z) for z in w[1:-1].split('1')] if len(w) > 1 else []


def word(g):
    return '1' + ''.join('0' * x + '1' for x in g)


def skeleton(w, lo=1):
    """(skeleton, counts): runs of at least lo gaps 2 become T, shorter runs stay as written."""
    g = gaps(w); out = []; cnt = []; i = 0
    while i < len(g):
        if g[i] == 2:
            j = i
            while j < len(g) and g[j] == 2:
                j += 1
            if j - i >= lo:
                out.append('T'); cnt.append(j - i)
            else:
                out.append('2' * (j - i))
            i = j
        else:
            out.append(str(g[i])); i += 1
    return ''.join(out), tuple(cnt)


def inst(s, cnt):
    g = []; i = 0
    for ch in s:
        if ch == 'T':
            g += [2] * cnt[i]; i += 1
        else:
            g.append(int(ch))
    return word(g)


def show(w):
    s, c = skeleton(w, 3)
    it = iter(c)
    return ' '.join('T^%d' % next(it) if ch == 'T' else ch for ch in s)


def examples():
    ev = Ev()
    for s, c in [('1T1T10101', (7, 10)), ('00T10T1T31', (12, 39, 20)), ('1T1T10101', (20, 31))]:
        w = inst(s, c); print('start', show(w))
        for i in range(5):
            o = ev(w)
            if o[0] != 'ok':
                print('   ', o[0], 'after', o[1], 'steps'); break
            w = o[4]; print('   ', show(w))


def closure(lo, seconds, maxt=3):
    ev = Ev(cap=10 ** 7); random.seed(3)
    G = {}; todo = collections.deque()
    for s in ['11T', '1T1T', '00T10T1']:
        G[s] = None; todo.append(s)
    halts = collections.defaultdict(list); nrun = 0; t0 = time.time(); nmax = lo + 8
    while todo and time.time() - t0 < seconds:
        s = todo.popleft(); nt = s.count('T')
        if nt > maxt:
            continue
        if nt <= 2:
            grid = list(itertools.product(range(lo, nmax + 1), repeat=nt))
        else:
            grid = [tuple(random.randint(lo, nmax) for _ in range(nt)) for _ in range(2 * nmax * nmax)]
        grid += [tuple(random.randint(lo, 60) for _ in range(nt)) for _ in range(30)]
        for c in grid:
            o = ev(inst(s, c)); nrun += 1
            if o[0] == 'HALT':
                halts[s].append(c)
            elif o[0] == 'ok':
                s2, c2 = skeleton(o[4], lo)
                if s2 not in G:
                    G[s2] = (s, c); todo.append(s2)
    print('block lengths >=', lo, ': skeletons', len(G), 'not expanded', len(todo), 'rounds', nrun,
          'skeletons with a halting tape', len(halts))
    for s, v in list(halts.items())[:3]:
        chain = []; x = s
        while G.get(x) is not None:
            chain.append('%s%s' % (G[x][0], list(G[x][1]))); x = G[x][0]
        print('  halts:', s, list(v[0]), '<-', ' <- '.join(chain[:14]))


SHAPES = [('11', '100', '101', '100'), ('1', '010', '01', '010'), ('101', '010', '1', '100'),
          ('11100100101', '100', '1', '010')]


def runs(kmax, mmax, maxlen=1500):
    ev = Ev(cap=10 ** 8)
    for P, V, S, U in SHAPES:
        res = collections.Counter(); rounds = 0
        for B in ('1', '01', '101'):
            for k in range(1, kmax):
                for m in range(1, mmax):
                    w = P + V * k + S + U * m + B; r = 'no halt'
                    while len(w) <= maxlen:
                        o = ev(w); rounds += 1
                        if o[0] != 'ok':
                            r = o[0]; break
                        w = o[4]
                    res[r] += 1
        print(P, '[%s]^k' % V, S, '| %s^m | B' % U, dict(res), 'rounds', rounds, flush=True)


def tails():
    ev = Ev(cap=10 ** 7); lo = 8

    def split(w):
        g = gaps(w); last = None; i = 0
        while i < len(g):
            if g[i] == 2:
                j = i
                while j < len(g) and g[j] == 2:
                    j += 1
                if j - i >= lo:
                    last = j
                i = j
            else:
                i += 1
        return None if last is None else tuple(g[last:])
    heads = {}
    for a in (20, 21, 22, 23):
        for b in (40, 41, 42, 43):
            heads[('1T1T', a % 2, b % 2)] = [1] + [2] * a + [1] + [2] * b
            heads[('00T10T', a % 4, b % 4)] = [0, 0] + [2] * a + [1, 0] + [2] * b
    seen = {()}
    for L in range(1, 5):
        for t in itertools.product((0, 1, 2, 3), repeat=L):
            if t[0] != 2:
                seen.add(t)
    F = {}; todo = collections.deque(sorted(seen))
    while todo:
        t = todo.popleft()
        for h, g in heads.items():
            o = ev(word(g + list(t)))
            r = ('HALT', None) if o[0] == 'HALT' else ('ok', split(o[4]))
            F[(h, t)] = r
            if r[1] is not None and r[1] not in seen and len(r[1]) <= 7:
                seen.add(r[1]); todo.append(r[1])
    lvl = {t: 0 for (h, t), r in F.items() if r[0] == 'HALT'}
    n0 = len(lvl); ch = True
    while ch:
        ch = False
        for (h, t), r in F.items():
            if r[1] in lvl and t not in lvl:
                lvl[t] = lvl[r[1]] + 1; ch = True
    print('tails', len(seen), 'head classes', len(heads), 'tails that halt in one round for some class', n0,
          'tails with some chain of rounds to a halt', len(lvl), 'tails with none', len(seen) - len(lvl))
    for t in [(), (1,), (1, 0), (1, 1), (1, 0, 1), (3,), (3, 1), (1, 0, 1, 0, 1), (1, 1, 0, 1), (0, 1)]:
        print('  tail', ''.join(map(str, t)) or '(empty)', ': rounds to a halt', lvl.get(t, 'none'))


def family(As):
    ev = Ev(cap=10 ** 8)
    for a in As:
        hs = []
        for b in range(1, 61):
            for c in range(1, 45):
                w = inst('00T10T1T3', (a, b, c)); r = 0
                while len(w) <= 700 and r < 12:
                    o = ev(w)
                    if o[0] != 'ok':
                        if o[0] == 'HALT':
                            hs.append((b, c, r + 1))
                        break
                    w = o[4]; r += 1
        print('A =', a, ': halting (b, c, round)', len(hs), hs[:8], flush=True)


def census(kmax, mmax, maxlen=900):
    ev = Ev(cap=10 ** 8); cen = collections.Counter(); rounds = 0; halts = 0
    for P, V, S, U in SHAPES:
        for B in ('1', '01', '101'):
            for k in range(1, kmax):
                for m in range(1, mmax):
                    w = P + V * k + S + U * m + B
                    while len(w) <= maxlen:
                        o = ev(w); rounds += 1
                        if o[0] != 'ok':
                            halts += o[0] == 'HALT'; break
                        w = o[4]
                        s, c = skeleton(w, 1)
                        if s.endswith('T3') or s.endswith('T31'):
                            cen[(s, c[0] if c[0] <= 8 else 'more than 8')] += 1
    print('rounds', rounds, 'halts', halts)
    for (s, a), n in cen.most_common():
        print('  ', n, s, 'first block:', a)


if __name__ == '__main__':
    a = sys.argv[1:]
    cmd = a[0] if a else 'examples'
    if cmd == 'examples':
        examples()
    elif cmd == 'closure':
        closure(int(a[1]), float(a[2]) if len(a) > 2 else 100)
    elif cmd == 'runs':
        runs(int(a[1]) if len(a) > 1 else 41, int(a[2]) if len(a) > 2 else 81)
    elif cmd == 'tails':
        tails()
    elif cmd == 'family':
        family([int(x) for x in a[1:]])
    elif cmd == 'census':
        census(int(a[1]) if len(a) > 1 else 31, int(a[2]) if len(a) > 2 else 61)
