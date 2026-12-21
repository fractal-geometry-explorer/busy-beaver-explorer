# TM10 INV quantities on the real run, segment = bottom digit run below the last M (phase A) / from the d0(0,V) top (phase B)
import pickle,sys,collections
R=pickle.load(open(sys.argv[1],'rb'))
def isd(x): return isinstance(x,tuple) and len(x)==3
def cut(it): return next(i for i,x in enumerate(it) if i>=6 and isd(x) and x[1]>=2**28 and x[2]>=2**28)
stats=collections.defaultdict(lambda: [10**9,None])
def upd(key,val,info):
    if val<stats[key][0]: stats[key]=[val,info]
for t,e in enumerate(R):
    it,a,b=e['post']; rule=e['rule']
    if rule not in ('wall','O-M0','O-M1'): continue
    # segment: walk from bottom up over digits; phase A: stop at M; phase B: include the d0(0,V) top and stop
    j=len(it)
    while j>0 and isd(it[j-1]):
        j-=1
        if rule!='wall' and it[j][0]==0 and it[j][1]==0: break
    seg=it[j:]  # MSB first
    ds=seg[::-1]; N=len(ds); c=cut(it); hid0 = len(it)-c  # hidden digits are ds[0:hid0]
    # Rof above each digit
    r=0; rs=[0]*N
    for i in range(N-1,-1,-1):
        rs[i]=r
        r=2*r+(1 if ds[i][0]==0 else 0)
    Rtot=r
    for i in range(N):
        k,u,v=ds[i]; p=N-1-i; ri=rs[i]
        Rd=2*ri+(1 if k==0 else 0); ub=u+ri+(1 if k==0 else 0)
        zone = 'hid' if i<hid0 else 'vis'
        if rule=='wall':  # phase A
            upd(('A',zone,'fuel v-Rd-1 / 2^p'), (v-Rd-1)/2**p, (t,i,p))
            upd(('A',zone,'v-Rd'), v-Rd, (t,i,p))
            if i<hid0: upd(('A',zone,'ub odd'), ub%2, (t,i))
        else:
            upd(('B',zone,'ub/2^p'), ub/2**p, (t,i,p))
            if i<hid0: upd(('B',zone,'(v+k) odd'), (v+k)%2, (t,i))
            if i<hid0: upd(('B',zone,'u'), u, (t,i))
    upd(('glob','a+R+2 - 2^(N+1) /2^N' ,rule), (a+Rtot+2-2**(N+1))/2**N, t)
    upd(('glob','LSB v0-R-1 /2^N',rule), (ds[0][2]-Rtot-1)/2**N, t)
for k in sorted(stats): print(k, stats[k])
