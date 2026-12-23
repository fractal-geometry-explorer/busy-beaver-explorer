import sys,re,io,contextlib
import sweeps as bt
def mk(spec):
    g=[]
    for t in spec.split():
        if t.isdigit(): g+=[1]*int(t)
        else: g.append({'|':0,'y':2,'x':3}[t])
    return tuple(g)
z=int(sys.argv[1]); spec=sys.argv[2]; steps=int(sys.argv[3]); minrun=int(sys.argv[4]) if len(sys.argv)>4 else 9
buf=io.StringIO()
with contextlib.redirect_stdout(buf): bt.run(mk(spec),z,steps,minrun)
out=buf.getvalue().split('\n')
prev=None;first=None;cnt=0;last=None
def sig(l): return re.sub(r'\d+','n',l.split(' ',1)[1]) if ' ' in l else l
def fl():
    if prev is not None: print(first.split(' ',1)[1], ('   ...x%d...   '%cnt + last.split(' ',1)[1]) if cnt>1 else '')
for l in out:
    if not l: continue
    s=sig(l)
    if s==prev: cnt+=1; last=l
    else:
        fl(); prev=s; first=l; last=l; cnt=1
fl()
