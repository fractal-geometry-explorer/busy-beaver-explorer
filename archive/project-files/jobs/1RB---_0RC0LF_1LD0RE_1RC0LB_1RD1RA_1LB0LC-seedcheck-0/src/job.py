"""longrun job: seeded check of shapes of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC with a larger budget.
usage: python3 job.py IDS_FILE BUDGET"""
import sys, os, time, pickle, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
if not os.path.isdir(os.path.join(HERE, 'bbtools')):
    import tarfile; tarfile.open(os.path.join(HERE, 'bbtools.tgz')).extractall(HERE)
import longrun
import seedcheck as sc
from seedcheck import SeedSet, check_seed
ids = [int(x) for x in open(sys.argv[1]).read().split()]
budget = int(sys.argv[2])
st = longrun.load(default={'done': {}})
reps, cnt = pickle.load(open('seeds.pkl', 'rb'))
order = sorted(reps, key=lambda k: -cnt[k])
S = SeedSet([reps[k][1] for k in order])
item_of = {}
for i in range(len(S.items)):
    for k in order:
        if S.items[i][4] is reps[k][1]: item_of[order.index(k)] = i; break
for rid in ids:
    if str(rid) in st['done'] or rid not in item_of: continue
    t = time.time()
    edges, bad, stats = check_seed(S, item_of[rid], max_events=budget)
    st['done'][str(rid)] = {'edges': {str(k): v for k, v in edges.items()}, 'bad': [(x[0], str(x[1])[:400]) for x in bad],
                            'stats': dict(stats), 'sec': round(time.time() - t, 1)}
    longrun.save(st, progress='%d/%d shapes' % (len(st['done']), len(ids)))
    longrun.atomic_write('results.json', json.dumps(st['done'], indent=0).encode())
sys.exit(0)
