"""Mutation sensitivity map: every single-transition mutant of every open holdout, through cheap deciders.
Phase A: tcyc (halt or translated cycler, 2e6 steps), bkr depth 40, ngramcps small windows.
Phase B: survivors: tcyc to 1e8 steps (late halts, late translated cyclers).
Phase C: survivors: mxdys FAR main.exe actions round-robin (far_actions.txt), dropping solved ones.
Result: res.json in $LR_CKPT: {machine: {"TQ>new": verdict}}."""
import os, sys, json, time, subprocess, tempfile
from multiprocessing import Pool
import longrun
B = os.getcwd()
SYMS = [f'{w}{d}{s}' for w in '01' for d in 'LR' for s in 'ABCDEF']
def mutants(m):
    T = m.split('_'); out = []
    for q in range(6):
        for r in range(2):
            cur = T[q][3*r:3*r+3]
            for x in SYMS:
                if x == cur: continue
                t = list(T); t[q] = t[q][:3*r] + x + t[q][3*r+3:]
                out.append((f'{"ABCDEF"[q]}{r}>{x}', '_'.join(t)))
    return out
def sh(args, t):
    try: return subprocess.run(args, capture_output=True, text=True, timeout=t).stdout.strip()
    except subprocess.TimeoutExpired: return 'TIMEOUT'
def stageA(m):
    o = sh([f'{B}/tcyc', m, '2000000'], 60)
    if o.startswith('HALT'): return 'H' + o.split()[1]
    if o.startswith('TCYCLER'): return 'N:tcyc'
    o = sh([f'{B}/bkr', m, '40', '200000'], 5)
    if o.startswith('DECIDED'): return 'N:bkr'
    for a in (['2'], ['3'], ['4'], ['2', '-H', '1'], ['3', '-H', '1'], ['3', '-U'], ['5']):
        o = sh([f'{B}/ngramcps', m] + a + ['-m', '2000000'], 4)
        if 'result NONHALT' in o: return 'N:ng' + ''.join(a)
    return 'O'
def stageB(m):
    o = sh([f'{B}/tcyc', m, '100000000'], 600)
    if o.startswith('HALT'): return 'H' + o.split()[1]
    if o.startswith('TCYCLER'): return 'N:tcyc8'
    return 'O'
def far_batch(lines):
    with tempfile.NamedTemporaryFile('w', delete=False, suffix='.job') as f:
        f.write('\n'.join(lines) + '\n'); fn = f.name
    try:
        p = subprocess.run([f'{B}/main.exe', 'exec', fn], capture_output=True, text=True, timeout=3600)
        rc, err = p.returncode, p.stderr.splitlines()
    except subprocess.TimeoutExpired:
        rc, err = 1, []
    os.unlink(fn)
    failed = set(err[i+1].strip() for i, l in enumerate(err) if l.startswith('failed:') and i + 1 < len(err))
    return [l for l in lines if l not in failed] if rc == 0 else []
def save(st, msg):
    longrun.atomic_write('res.json', json.dumps(st['res']).encode()) if hasattr(longrun, 'atomic_write') else None
    longrun.save(st, progress=msg)
if __name__ == '__main__':
    ms = [l.strip() for l in open('machines.txt') if l.strip()]
    st = longrun.load(default={'phase': 'A', 'i': 0, 'res': {}, 'far_i': 0})
    last = time.time()
    with Pool(4) as pool:
        while st['phase'] == 'A' and st['i'] < len(ms):
            m = ms[st['i']]; mu = mutants(m)
            vs = pool.map(stageA, [x[1] for x in mu], chunksize=4)
            st['res'][m] = {k: v for (k, _), v in zip(mu, vs)}
            st['i'] += 1
            if time.time() - last > 240: save(st, f"A {st['i']}/{len(ms)}"); last = time.time()
        if st['phase'] == 'A': st['phase'] = 'B'; save(st, 'A done'); last = time.time()
        def opens():
            return [(m, k) for m in ms for k, v in st['res'][m].items() if v == 'O']
        def mut(m, k):
            q, r = 'ABCDEF'.index(k[0]), int(k[1]); T = m.split('_'); T[q] = T[q][:3*r] + k[3:] + T[q][3*r+3:]
            return '_'.join(T)
        if st['phase'] == 'B':
            todo = [x for x in opens() if (x[0] + '|' + x[1]) not in st.setdefault('Bdone', {})]
            for j in range(0, len(todo), 64):
                part = todo[j:j+64]
                for (m, k), v in zip(part, pool.map(stageB, [mut(m, k) for m, k in part], chunksize=1)):
                    st['Bdone'][m + '|' + k] = 1
                    if v != 'O': st['res'][m][k] = v
                if time.time() - last > 240: save(st, f"B {len(st['Bdone'])}/{len(todo)+len(st['Bdone'])}"); last = time.time()
            st['phase'] = 'C'; save(st, 'B done'); last = time.time()
        acts = [l.strip() for l in open('far_actions.txt') if l.strip()]
        while st['phase'] == 'C' and st['far_i'] < len(acts):
            a = acts[st['far_i']]
            items = opens()
            lines = [mut(m, k) + ' ' + a for m, k in items]
            back = {mut(m, k) + ' ' + a: (m, k) for m, k in items}
            chunks = [lines[j::4] for j in range(4)]
            for ok in pool.map(far_batch, chunks):
                for l in ok:
                    m, k = back[l]; st['res'][m][k] = 'N:far%d' % st['far_i']
            st['far_i'] += 1
            save(st, f"C action {st['far_i']}/{len(acts)} open {len(opens())}"); last = time.time()
        st['phase'] = 'done'; save(st, 'done')
