import itertools, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
exe, m, R, Lmax, J = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
ws = ['10'+''.join(t) for L in range(1, Lmax+1) for t in itertools.product(['000','100','1010'], repeat=L)]
def run(w):
    p = subprocess.run(['bash','-c','ulimit -s unlimited; EV=1 %s %s %d /dev/null %s' % (exe, m, R, w)], capture_output=True, text=True)
    ev = sum(1 for l in p.stderr.split('\n') if l.startswith('E1011'))
    return w, p.returncode, p.stdout.strip().split('\n')[-1][:60], ev
from collections import Counter
codes = Counter(); halts = []; n1011 = 0
with ThreadPoolExecutor(J) as ex:
    for w, rc, out, ev in ex.map(run, ws, chunksize=50):
        codes[(rc, out.split()[0] if out else '')] += 1; n1011 += ev
        if not out.startswith('SURVIVE'): halts.append((w, rc, out))
print(len(ws), 'words', dict(codes), 'visits1011', n1011)
for h in halts[:15]: print('NON-SURVIVE', h)
