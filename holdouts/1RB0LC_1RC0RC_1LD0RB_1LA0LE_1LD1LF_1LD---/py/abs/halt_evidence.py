# Evidence (not a proof) that 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- halts.
#
# Start: the exact special sweep number K (default 5000) of the run from blank tape (counter.drive),
# parsed into items.  Then a trimmed acceleration: below the first item at index >= 6 with u, v >= 2^TB,
# everything is replaced by one digit d1(H,H), and a, b are kept >= H (parity kept).  Between two
# special sweeps the bottom digit run is advanced in closed form (counter.fast_forward).
#
#   python3 halt_evidence.py rules  [K TB HBITS]   special sweeps by the abstract rules (absm.step); minutes
#   python3 halt_evidence.py oracle [K TB HBITS]   special sweeps by exact RLE simulation of T; about 5 hours
#
# rules stops when a carry is deferred onto an interior wall d1(1,1) (it becomes d1(1,0) M, an interior I);
# oracle stops when the exact simulation of T halts.  With the defaults both stop at the same sweep
# (rules: deferral in step 4,468,397; oracle: halt in step 4,468,398), on the same items above the I.
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import absm
from counter import first_K, drive, build, next_special, fast_forward, value
from tparse import parse_tokens
from fastabs import split, fstep
from absrle import oracle, fmtI

mode = sys.argv[1] if len(sys.argv) > 1 else 'rules'
K = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
TB = int(sys.argv[3]) if len(sys.argv) > 3 else 30
H = 2 ** (int(sys.argv[4]) if len(sys.argv) > 4 else 700)
TH = 2 ** TB

def trim(it):
    for i, x in enumerate(it):
        if i >= 6 and isinstance(x, tuple) and len(x) == 3 and x[1] >= TH and x[2] >= TH:
            return it[:i] + [(1, H, H)]
    return it

def start():
    st, s0, k0 = first_K('A'); cnt = [0]; got = [None]
    def lg(steps, sweeps, state, why, pre):
        cnt[0] += 1
        if cnt[0] >= K:
            got[0] = parse_tokens(build(*state)); return False
        return True
    drive(st, s0, k0, lg)
    return got[0]

def short(x):
    if x in ('M', 'I'): return x
    g = lambda n: str(n) if n < 10**8 else '~2^%d' % n.bit_length()
    if x[0] == 'Y': return 'Y' + g(x[1])
    return 'd%d(%s,%s)' % (x[0], g(x[1]), g(x[2]))

fatal = []; orig_ins = absm.ins
def ins_watch(P):
    if len(P) > 1 and isinstance(P[-1], tuple) and len(P[-1]) == 3 and P[-1][:2] == (1, 1) and P[-1][2] <= 1:
        fatal.append(True)
    return orig_ins(P)
absm.ins = ins_watch

def osweep(it, a, b):
    top, seg = split(it); ds = seg[::-1]
    if ds:
        X = value(ds); j, why = next_special(ds, X); k = j - 1
        if k > 0: ds, a, b, _ = fast_forward(ds, a, b, X, k); it = top + ds[::-1]
    res = oracle(it, a, b)
    if res == 'HALT': return None
    p = parse_tokens(res)
    if p is None: raise RuntimeError('unparseable')
    return absm.normalize(*p)

it, a, b = start(); it = trim(it); n = 0; t0 = time.time()
print('start: sweep %d, %d items: %s' % (K, len(it), ' '.join(short(x) for x in it)))
while True:
    prev = it
    if mode == 'rules':
        it, a, b, r, _ = fstep(it, a, b)
    else:
        nxt = osweep(it, a, b)
        if nxt is None:
            print('HALT of the exact simulation in step %d, from' % (n + 1)); print(' '.join(short(x) for x in prev[:20])); break
        it, a, b = nxt
    it = trim(it)
    if a < H: a = H + a % 2
    if b < H: b = H + b % 2
    n += 1
    if fatal:
        print('carry deferred onto interior d1(1,1) in step %d; after it:' % n); print(' '.join(short(x) for x in it[:20])); break
    if n % 200000 == 0: print(n, '%.0f s' % (time.time() - t0), ' '.join(short(x) for x in it[:6])); sys.stdout.flush()
