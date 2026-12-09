"""Does a tail event depend on the body?  For each real phase start with n (trailing 001 count) small, keep the front
(6 tokens) and the last TAILT tokens plus the tail, replace the body by BL random odd runs, run the exact dynamics for
NPH phases and record per phase start: the end shape (last 14 body tokens + tail with (001)^n collapsed) and n.
usage: tailevent.py TRIALS BL NPH seed [startindex]"""
import os, sys, random, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, sci
TR, BL, NPH = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); random.seed(int(sys.argv[4]))
M_ = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
s = lambda x: ''.join(map(str, x))
TAILT = 14
def split(x):
    i = x.find('00'); i = i if i >= 0 else len(x)
    return x[:i].split('0'), x[i:]
def shape(x):
    tk, rest = split(x)
    end = '.'.join(str(len(t)) for t in tk[-TAILT:])
    m = re.search(r'(001)+$', x); n = len(m.group(0)) // 3 if m else 0
    return end + ' | ' + (rest[:len(rest) - 3 * n] if rest else ''), n
starts = [l.split() for l in open(os.environ.get('PHASES', 'phases_131953_1e100.txt')) if l.startswith('START')]
starts = [x[4] for x in starts if len(x) > 4 and int(x[3]) >= 120]
dist = []
for x in starts: dist += [len(y) for y in split(x)[0][6:-TAILT]]
idx = [int(sys.argv[5])] if len(sys.argv) > 5 else range(len(starts))
for si in idx:
    x0 = starts[si]; tk, rest = split(x0)
    print('== real start', si, 'shape/n', shape(x0), flush=True)
    outs = {}
    for n in range(TR):
        body = ['1' * random.choice(dist) for _ in range(random.randint(BL // 2, BL))]
        W = bytes(int(ch) for ch in '0'.join(tk[:6] + body + tk[-TAILT:]) + rest)
        h = Hybrid(M_, size=1 << 16); p = h.pos
        h.tp[p:p + 3] = bytes([0, 1, 0]); h.tp[p + 3:p + 3 + len(W)] = W
        h.st = 4; h.lo = p; h.hi = p + 2 + len(W)
        seq = []; prevL = None; nph = 0
        for t, L, W2 in h.visits(10 ** 600):
            if t == 'HALT':
                seq.append('HALT'); print('   HALT from W =', s(W), 'at step', L, flush=True); break
            if prevL is not None and L != prevL + 2:
                nph += 1
                if L != 1: seq.append('L=%d' % L)
                else:
                    sh, nn = shape(s(W2)); seq.append('%s n=%d' % (sh, nn))
                if nph >= NPH: break
            prevL = L
        key = ' ; '.join(seq); outs[key] = outs.get(key, 0) + 1
    for k, v in sorted(outs.items(), key=lambda z: -z[1]): print('  %3d x  %s' % (v, k))
