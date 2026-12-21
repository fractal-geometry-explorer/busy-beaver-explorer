"""longrun job: record-alternation signatures (recsig.py) for a list of machines, BUDGET seconds each.
usage: python3 sigjob.py LISTFILE BUDGET MAXEV     (LISTFILE lines: MACHINE KSPEC)"""
import sys, time
import longrun
import recsig
sys.set_int_max_str_digits(0)
lst, budget, maxev = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
ms = [l.split() for l in open(lst) if l.strip()]
st = longrun.load(default={'done': {}})
for m, ks in ms:
    if m in st['done']:
        continue
    t = time.time()
    try:
        s = recsig.run(m, ks, budget, maxev)
        st['done'][m] = recsig.fmt(m, s, ks) + ' secs=%.0f' % (time.time() - t)
    except Exception as e:
        st['done'][m] = '%s | ERROR %r' % (m, e)
    longrun.atomic_write('signatures.txt', ('\n'.join(st['done'].values()) + '\n').encode())
    longrun.save(st, progress='%d/%d machines' % (len(st['done']), len(ms)))
sys.exit(0)
