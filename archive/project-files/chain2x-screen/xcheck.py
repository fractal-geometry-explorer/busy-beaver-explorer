"""xcheck.py MACHINE MIRROR TMAX K: run chain2x to TMAX with --events-out, compare K sampled event tapes with tapeat."""
import sys, subprocess, os, tempfile
m, mir, tmax, k = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
mm = m.translate(str.maketrans('LR', 'RL')) if mir else m
d = tempfile.mkdtemp()
subprocess.run(['/tmp/job/chain2x', m] + (['--mirror'] if mir else []) + ['--tmax', tmax, '--events-out', d + '/ev.txt'],
               env=dict(os.environ, LR_CKPT=d + '/ck'), capture_output=True, timeout=3000)
ev = [l.split() for l in open(d + '/ev.txt')]
pick = ev if len(ev) <= k else ev[:k // 2] + ev[-(k - k // 2):]
bad = 0
for t, ho, q, cells in pick:
    out = subprocess.run(['/tmp/job/tapeat', mm, t], capture_output=True, text=True).stdout.split()
    if not (out[1] == t and out[2] == ho and out[3] == q and out[4] == cells): bad += 1; print('MISMATCH', t, out[1:4], ho, q)
print(m, mir, 'events', len(ev), 'checked', len(pick), 'last t', pick[-1][0] if pick else '-', 'bad', bad)
