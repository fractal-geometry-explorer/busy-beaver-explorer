"""Deep blockjump run in chunks (longrun job). usage: bjdeep.py MACHINE [SLICE_S]
Checkpoint in $LR_CKPT: last.T (the last T line = full configuration), state.json (totals)."""
import sys, os, json, subprocess, time, math
REPO = os.environ.get('BBREPO', '/home/user/busy-beaver-explorer')
m = sys.argv[1]; sl = float(sys.argv[2]) if len(sys.argv) > 2 else 300
ck = os.environ['LR_CKPT']; os.makedirs(ck, exist_ok=True)
import longrun
sp = os.path.join(ck, 'state.json')
st = json.load(open(sp)) if os.path.exists(sp) else {'slices': 0, 'jumps': 0, 't': '0', 'secs': 0.0}
tmp = os.path.join(ck, '..', 'bjtmp'); os.makedirs(tmp, exist_ok=True)
while True:
    log = os.path.join(tmp, 'log.txt')
    args = [sys.executable, REPO + '/tools/py/blockjump/run.py', m, '1e100000', log]
    last = os.path.join(ck, 'last.T')
    if os.path.exists(last): args.append(last)
    t0 = time.time()
    p = subprocess.run(args + ['--wall', str(sl)], capture_output=True, text=True, timeout=sl * 3 + 300)
    lines = open(log).read().splitlines()
    if any(l.startswith('HALT') for l in lines):
        longrun.atomic_write('HALT.txt', '\n'.join(l for l in lines if l.startswith('HALT') or l.startswith('T '))[-100000:])
        print('HALT', [l for l in lines if l.startswith('HALT')]); sys.exit(0)
    Ts = [l for l in lines if l.startswith('T ')]
    if p.returncode != 0 or not Ts:
        print('run.py failed', p.returncode, p.stderr[-500:]); sys.exit(2)
    st['jumps'] += sum(1 for l in lines if l.startswith('J ')); st['slices'] += 1; st['secs'] += time.time() - t0
    st['t'] = Ts[-1].split()[1]; st['log10'] = round(math.log10(int(st['t'])), 3)
    longrun.atomic_write('last.T', Ts[-1] + '\n')
    longrun.atomic_write('state.json', json.dumps(st))
    longrun.save({'st': st}, progress='log10 %.3f jumps %d slices %d' % (st['log10'], st['jumps'], st['slices']))
    print('slice', st['slices'], 'log10', st['log10'], 'jumps', st['jumps'], flush=True)

