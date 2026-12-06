"""Run the block-cycle accelerator on a list of machines, a fixed wall-clock budget each, and record how far it got.

    python3 sweep.py machines.txt out.json [--wall 60] [--hard 150] [--tmax 1e300] [--shard i/n]

Works as a `longrun` job too (it resumes from $LR_CKPT/state.pkl when run under the wrapper). Every machine runs in its
own subprocess (run.py), so a jump attempt that overruns the budget is killed at --hard seconds; its log is flushed line
by line, so the jumps made before the kill still count.  Per machine it records: steps reached, number of jumps, the
largest jump, the number of direct 200,000-step rounds (the work the accelerator could not skip), N lines (rounds that
found no jump), a halt if one was reached, and the last tape line."""
import sys, os, subprocess, time, json, re, argparse
VALMAX = 2 * 10**10   # T lines up to this step are kept for checking against plain simulation (validate.py)
HERE = os.path.dirname(os.path.abspath(__file__))

def parse_log(path):
    r = dict(t=0, rounds=0, jumps=0, maxjump=0, nojump=0, halt=None, last_T=None, e1=0)
    try:
        lines = open(path).read().splitlines()
    except OSError:
        return r
    for l in lines:
        if l.startswith('J '):
            m = re.match(r'J (\d+) t=(\d+) \S+ \+(\S+) ', l)
            if m:
                r['jumps'] = int(m.group(1)); r['t'] = max(r['t'], int(m.group(2)))
                r['maxjump'] = max(r['maxjump'], float(m.group(3)))
        elif l.startswith('T '):
            r['last_T'] = l if len(l) < 4000 else l[:4000] + '...'
            if int(l.split()[1]) <= VALMAX and len(l) < 3000: r.setdefault('Tval', []).append(l)
            r['e1'] = int(l.split()[5])
        elif l.startswith('R '):
            r['rounds'] = r.get('rounds', 0) + 1; r['t'] = max(r['t'], int(l.split('=')[1]))
        elif l.startswith('N '):
            r['nojump'] += 1
            m = re.match(r'N t=(\d+)', l)
            if m: r['t'] = max(r['t'], int(m.group(1)))
        elif l.startswith('HALT at'):
            r['halt'] = int(l.split()[2])
    return r

def one(m, wall, hard, tmax, tmp):
    log = os.path.join(tmp, m + '.log')
    t0 = time.time()
    try:
        p = subprocess.run([sys.executable, os.path.join(HERE, 'run.py'), m, str(tmax), log, '--wall', str(wall)],
                           capture_output=True, text=True, timeout=hard)
        how = 'ok' if p.returncode == 0 else 'error: ' + p.stderr.strip().splitlines()[-1][:200] if p.stderr.strip() else 'rc %d' % p.returncode
    except subprocess.TimeoutExpired:
        how = 'killed'
    r = parse_log(log); r['secs'] = round(time.time() - t0, 1); r['end'] = how
    try: os.remove(log)
    except OSError: pass
    return r

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('machines'); ap.add_argument('out')
    ap.add_argument('--wall', type=float, default=60); ap.add_argument('--hard', type=float, default=150)
    ap.add_argument('--tmax', default='1e300'); ap.add_argument('--shard', default='0/1')
    a = ap.parse_args()
    i, n = map(int, a.shard.split('/'))
    ms = [l.split()[0] for l in open(a.machines) if l.strip() and not l.startswith('#')]
    ms = ms[i::n]
    lr = 'LR_CKPT' in os.environ
    if lr:
        import longrun
        st = longrun.load(default={'res': {}})
    else:
        st = {'res': json.load(open(a.out)) if os.path.exists(a.out) else {}}
    tmp = os.environ.get('LR_CKPT', '/tmp') + '/../bjtmp' if lr else '/tmp/bjtmp'
    os.makedirs(tmp, exist_ok=True)
    for m in ms:
        if m in st['res']: continue
        st['res'][m] = one(m, a.wall, a.hard, a.tmax, tmp)
        r = st['res'][m]
        print('%s t=%.3e jumps=%d max=%.2e nojump=%d halt=%s %s %.0fs' % (m, r['t'], r['jumps'], r['maxjump'], r['nojump'], r['halt'], r['end'], r['secs']), flush=True)
        if lr:
            longrun.atomic_write('results.json', json.dumps(st['res'], indent=0))   # before save(): COMMIT must be newest
            longrun.save(st, progress='%d/%d machines' % (len(st['res']), len(ms)))
        else:
            json.dump(st['res'], open(a.out + '.tmp', 'w'), indent=0); os.replace(a.out + '.tmp', a.out)
    if lr:
        longrun.atomic_write('results.json', json.dumps(st['res'], indent=0))
        longrun.save(st, progress='DONE %d machines' % len(st['res']))
