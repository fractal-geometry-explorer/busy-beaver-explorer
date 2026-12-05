import subprocess, sys, glob, os, json
res = {}
for b in sorted(glob.glob(os.path.join(os.environ.get('WROUT', 'out'), '*.bin'))):
    name = os.path.basename(b)[2:-4].replace('HHH', '---')
    p = subprocess.run([b], input='W\nI\n', capture_output=True, text=True)
    lines = p.stdout.strip().split('\n')
    s0 = lines[-1]
    wit = [l.split(':', 1) for l in lines[:-2]]
    maxn = max([int(n) for n, _ in wit] or [0])
    t = subprocess.run([b], input='T %d 1 %s\n' % (maxn, s0), capture_output=True, text=True).stdout.split('\n')
    traj = {}
    for l in t:
        if l and l[0].isdigit():
            n, st = l.split(':', 1); traj[int(n)] = st
    traj[0] = s0
    ok = sum(1 for n, st in wit if traj.get(int(n)) == st)
    res[name] = (len(wit), ok)
    print(name, len(wit), ok, 'nwit' if not wit else '')
