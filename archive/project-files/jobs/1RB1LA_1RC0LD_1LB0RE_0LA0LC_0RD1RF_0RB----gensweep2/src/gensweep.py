"""Resumable levelsim run of 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- logging generation starts and the tape tail
(every 20000 rounds) to see what happens when the reservoir runs out mid-sweep (NOTES.md, 14 Dec). longrun job."""
import sys, os, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import levelsim as LS
from levelsim import parse, skel_vec, rebuild, to_stack, fmt
from rle import tokens, Sim
CK = os.environ.get('LR_CKPT', 'ckpt'); os.makedirs(CK, exist_ok=True)
MAX = float(sys.argv[1]) if len(sys.argv) > 1 else 1e15
st = os.path.join(CK, 'state.pkl')
SEED = sys.argv[2] if len(sys.argv) > 2 else None
if not os.path.exists(st) and SEED:
    import shutil; shutil.copy(SEED, st)
if os.path.exists(st):
    S, rnd, hist, events = pickle.load(open(st, 'rb'))
else:
    S, rnd, hist, events = Sim(), 0, {}, []
def save():
    tmp = st + '.tmp'; pickle.dump((S, rnd, hist, events), open(tmp, 'wb')); os.replace(tmp, st)
    tmp = os.path.join(CK, 'events.txt.tmp'); open(tmp, 'w').write('\n'.join(events) + '\n'); os.replace(tmp, os.path.join(CK, 'events.txt'))
last = time.time(); lastev = [0]; lastgen = [-10**9]
def log(r, s, g):
    f = fmt(g)
    gen = f.startswith('t^10 D') and ' 1 ' not in f + ' ' and ' 0 ' not in f + ' '
    if gen:
        ok = r - lastgen[0] > 100; lastgen[0] = r
        if not ok: return
    if gen or r - lastev[0] >= 20000:
        events.append('%d %.6e %s%s' % (r, s, 'GEN ' if gen else '', f if len(f) < 3000 else f[:1500] + ' ... ' + f[-1400:]))
        lastev[0] = r
while not S.halted:
    S.step()
    if S.R or S.d != 1 or S.q != 4: continue
    rnd += 1
    tk = tokens(S.L); g = parse(tk); sk, v = skel_vec(g)
    log(rnd, S.steps, g)
    if S.steps >= MAX: save(); print('done', rnd, S.steps); sys.exit(0)
    if time.time() - last > 600: save(); last = time.time()
    H = hist.setdefault(sk, []); H.append((rnd, v, S.steps)); del H[:-4]
    if len(H) < 4: continue
    P = H[3][0] - H[2][0]
    if H[2][0] - H[1][0] != P or H[1][0] - H[0][0] != P: continue
    d1 = [a - b for a, b in zip(H[3][1], H[2][1])]
    if any(d1[i] != H[2][1][i] - H[1][1][i] or d1[i] != H[1][1][i] - H[0][1][i] for i in range(len(d1))): continue
    if all(x == 0 for x in d1): continue
    s1 = H[3][2]-H[2][2]; s2 = H[2][2]-H[1][2]; s3 = H[1][2]-H[0][2]
    if s1 - s2 != s2 - s3: continue
    m = None
    for i, dd in enumerate(d1):
        if dd < 0:
            mm = (v[i] - 4*(-dd) - 4) // (-dd); m = mm if m is None else min(m, mm)
    if m is None or m < 2: continue
    D = s1 - s2
    v2 = [a + m*dd for a, dd in zip(v, d1)]
    S.steps += m*s1 + D*m*(m+1)//2
    S.L = to_stack(rebuild(sk, v2)); rnd += m*P; hist[sk] = []
    tk = tokens(S.L); g = parse(tk); sk2, v = skel_vec(g)
    hist.setdefault(sk2, []).append((rnd, v, S.steps)); log(rnd, S.steps, g)
save(); events.append('HALTED %d %d' % (rnd, S.steps)); save(); print('HALTED'); sys.exit(0)
