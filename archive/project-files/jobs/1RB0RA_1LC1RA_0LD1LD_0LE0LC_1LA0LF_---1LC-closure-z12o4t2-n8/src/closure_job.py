"""Checkpointed n-gram closure of the 1RB0RA_1LC1RA table of left turns (longrun job).
usage: MZ=6 MO=6 MT=3 python3 closure_job.py N K INIT.pkl
State: grams, seen tops, todo, cases added, parents.  Exit 0 when closed or when a halting abstract frame is found
(result in $LR_CKPT/RESULT.txt)."""
import os, sys, time, pickle, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import longrun
import meet
import closure
from closure import Closure

n, K, initf = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
tab = meet.Table.load(); tab.T = 4
base = len(tab.cases)
st = longrun.load(default=None)
C = Closure(tab, n=n, W=14, K=K)
if st is None:
    GL, GR, tops = pickle.load(open(initf, 'rb'))
    st = dict(GL=GL, GR=GR, seen=set(tops), todo=list(tops), extra=[], parent={}, it=0, t=0.0)
for c in st['extra']:
    c.id = len(tab.cases); tab.cases.append(c)
C.parent = st['parent']
GL, GR, seen, todo = st['GL'], st['GR'], st['seen'], st['todo']

def addg(G, side):
    new = False
    for g in C.grams(side):
        if g[-1] not in G[g[:-1]]: G[g[:-1]].add(g[-1]); new = True
    return new

def save():
    st['extra'] = tab.cases[base:]
    longrun.save(st, progress=f"it {st['it']} seen {len(seen)} todo {len(todo)} grams {sum(map(len, GL.values()))} {sum(map(len, GR.values()))} cases {len(tab.cases)}")

def result(text):
    longrun.atomic_write('RESULT.txt', text.encode())
    save(); sys.exit(0)

last = time.time()
while todo:
    st['it'] += 1
    tl, tr = todo.pop()
    grew = False
    stack = [(tl, tr)]
    while stack:
        aL, aR = stack.pop()
        c, need = C.find(aL, aR)
        if c is None:
            canL = aL[-1] != 'E' and len(aL) < C.W
            canR = aR[-1] != 'E' and len(aR) < C.W
            if (need == 'L' or need is None) and canL:
                for nx in GL.get(aL[-(n-1):], ()): stack.append((aL + (nx,), aR))
                continue
            if (need == 'R' or need is None) and canR:
                for nx in GR.get(aR[-(n-1):], ()): stack.append((aL, aR + (nx,)))
                continue
            if canL:
                for nx in GL.get(aL[-(n-1):], ()): stack.append((aL + (nx,), aR))
                continue
            r = C.step(aL, aR)
            if isinstance(r, str):
                lines = [f"OPEN: {r}", f"frame {aL} | {aR}"]
                t = (tl, tr)
                for _ in range(40):
                    if t not in C.parent: lines.append(f"  (initial) {t}"); break
                    p, ext, cid = C.parent[t]; lines.append(f"  <- rule {cid} from {ext[0]} | {ext[1]}"); t = p
                result("\n".join(lines) + "\n")
        else:
            if aL[-1] != 'E' and len(aL) < len(c.lp) + n - 1:
                for nx in GL.get(aL[-(n-1):], ()): stack.append((aL + (nx,), aR))
                continue
            if aR[-1] != 'E' and len(aR) < len(c.rp) + n - 1:
                for nx in GR.get(aR[-(n-1):], ()): stack.append((aL, aR + (nx,)))
                continue
            r = C.apply(c, aL, aR)
            if isinstance(r, str): result(f"OPEN: {r}\n")
        for x, y in r:
            grew |= addg(GL, x); grew |= addg(GR, y)
            t = (x[:K], y[:K])
            if t not in seen:
                seen.add(t); todo.append(t); C.parent[t] = ((tl, tr), (aL, aR), (c.id if c is not None else -1))
    if grew:
        todo[:] = list(seen)
    if time.time() - last > float(os.environ.get("CK_S", 300)):
        save(); last = time.time()
result(f"CLOSED: {len(seen)} abstract tops, grams {sum(map(len, GL.values()))} {sum(map(len, GR.values()))}, "
       f"cases {len(tab.cases)} ({len(tab.cases) - base} added)\n")
