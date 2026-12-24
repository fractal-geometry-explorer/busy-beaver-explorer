"""Long run of the cluster simulator (macro2.Sim2, with the row jump of rowjump.py).  usage: python3 longjob.py TARGET_STEPS
Checkpoint contract of /mnt/project-files/tools/longrun: state in $LR_CKPT/state.pkl (atomic), results in results.json."""
import sys, os, pickle, json, time, hashlib, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macro2, rowjump
from macro import Halt
CK = os.environ.get('LR_CKPT', '.'); target = float(sys.argv[1])
sp = os.path.join(CK, 'state.pkl'); rp = os.path.join(CK, 'results.json')
def put(path, data, mode='w'):
    with open(path + '.tmp', mode) as f: f.write(data); f.flush(); os.fsync(f.fileno())
    os.replace(path + '.tmp', path)
if os.path.exists(sp):
    S, res = pickle.load(open(sp, 'rb'))
else:
    S = macro2.Sim2(10); res = {'milestones': [], 'halt': None, 'new_entries': []}
def save():
    put(sp, pickle.dumps((S, res)), 'wb'); put(rp, json.dumps(res, indent=1))
    put(os.path.join(CK, 'PROGRESS'), "steps %.6e meetings %d entries %d clusters %d\n" % (S.steps, sum(S.uses.values()), len(S.memo), len(S.cl)))
def milestone(tag):
    tp = S.tape()
    res['milestones'].append({'at': tag, 'steps': S.steps, 'entries': len(S.memo), 'clusters': len(S.cl), 'meetings': sum(S.uses.values()),
                              'tape_cells': len(tp), 'tape_md5': hashlib.md5(tp).hexdigest(), 'max_window': max(len(k[0]) for k in S.memo)})
nextm = 10 ** math.ceil(math.log10(max(S.steps, 2)))
if res['milestones'] and res['milestones'][-1]['steps'] >= nextm: nextm *= 10
last = time.time(); nent = len(S.memo); R = rowjump.Runner(S)
try:
    while S.steps < target:
        for _ in range(20000):
            R.advance()
            if len(S.memo) != nent:
                nent = len(S.memo); res['new_entries'].append([S.steps, nent])
            if S.steps >= nextm: milestone("1e%d" % round(math.log10(nextm))); nextm *= 10 if str(nextm)[0] != '1' or True else 1
        if time.time() - last > 240: save(); last = time.time()
    milestone('end')
except Halt:
    res['halt'] = S.steps; print("HALT near step", S.steps)
save()
