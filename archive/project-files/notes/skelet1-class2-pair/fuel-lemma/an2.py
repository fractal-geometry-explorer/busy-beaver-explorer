# group R into visible events; compute per visible event: hidden list (at its start), arrivals, type; then F
import pickle,sys,collections
sys.path.insert(0,'py')
from counter import value
R=pickle.load(open(sys.argv[1],'rb')); TH=2**int(sys.argv[2]) if len(sys.argv)>2 else 2**30
def isd(x): return isinstance(x,tuple) and len(x)==3
def cut(it): return next(i for i,x in enumerate(it) if i>=6 and isd(x) and x[1]>=TH and x[2]>=TH)
def split(it):
    j=len(it)
    while j>0 and isd(it[j-1]): j-=1
    return j
OVER={'wall','O-M0','O-M1','O-Z','wall-Y','O-top','wall-top','wall-M'}
V=[]  # visible events
cur=None
for e in R:
    it,a,b=e['pre'] # after ff
    # recover pre-ff: previous post
    c=cut(it)
    deep=e['blk']>=c
    if cur is None:
        cur=dict(start=None, arr=0, deep=0)
    # arrivals in this fstep's fast-forward: digits from LSB; hidden count m=len(it)-c
    m=len(it)-c
    # value before ff: use previous post
    cur.setdefault('m',m)
    e['m']=m; e['c']=c; e['deep']=deep
for k,e in enumerate(R):
    prev = R[k-1]['post'] if k>0 else None
    e['prev']=prev
# compute arrivals: need X before ff and K
for k,e in enumerate(R):
    if e['prev'] is None: e['arr']=None; continue
    it0,a0,b0=e['prev']; j=split(it0); ds=it0[j:][::-1]; X=value(ds); K=e['K']
    c=cut(it0); m=len(it0)-c
    e['m0']=m; e['c0']=c
    e['arr']=((X+K)>>m)-(X>>m)
# group
ev=[]; acc=0; ndeep=0
for k,e in enumerate(R[1:],1):
    acc+=e['arr']
    if e['deep']: ndeep+=1; continue
    rb = e['rule'] in OVER
    ev.append(dict(idx=k, rule=e['rule'], arr=acc+1, rebuild=rb, ndeep=ndeep, m=e['m0']))
    acc=0; ndeep=0
# F: sum of arr until next rebuild inclusive
F=0
for x in reversed(ev):
    if x['rebuild']: F=0
    F+=x['arr']; x['F']=F
pickle.dump(ev,open('/tmp/ev.pkl','wb'))
for x in ev[:30]: print(x)
print(collections.Counter((x['rule'],x['arr']>1) for x in ev))
