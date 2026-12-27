"""Which stall stages does the segment proof cover? stall_proof.py SAMPLES SEED
Drives sampled stalls (stall_ends.case) and, at every stage, runs segproof on a real entry configuration (both
readings of a 1001 run: as a run, and as the top of a plain base-3 number). Prints counts by stall form and result."""
import sys,random,collections; sys.path.insert(0,'.')
import stalldrv as S
import segproof as G
def prove(tape,state,x0,NE=3000,P=None):
    if P is None:
        p=prove(tape,state,x0,NE,G.parse)
        if isinstance(p,tuple): return p
        q=prove(tape,state,x0,NE,G.parse_plain)
        return (q[0]+'-plain',)+q[1:] if isinstance(q,tuple) else p+' / plain: '+q
    l,r=tape.split('^')
    A_=P(l); B_=P(r)
    if A_[-1][0]!='lit' or B_[0][0]!='lit': return 'entry cell next to a block'
    segs=A_[:-1]+[['lit',A_[-1][1]+B_[0][1]]]+B_[1:]
    ek=len(A_)-1; eo=len(A_[-1][1])-1
    si,pos=(ek,eo+1)
    st=state; seen={}; log=[]
    last=[None]
    def stop(a,b,c):
        hit=(a,b)==(si,pos) and last[0]==(ek,eo); last[0]=(a,b); return hit
    try:
        for e in range(NE):
            last[0]=None
            a,b,st=G.run(segs,si,pos,st,stop)
            if b is None: return 'left the tape'
            k=tuple(''.join(s[1]) if s[0]=='lit' else (s[0],s[1] if s[0]=='pass' else '') for s in segs)
            log.append(tuple(s[1] for s in segs if s[0] in ('run','bin','plain')))
            if k in seen:
                e0=seen[k]; return ('PERIOD',e+1-e0,tuple(x-y for x,y in zip(log[-1],log[e0-1])))
            seen[k]=e+1
    except G.Fail as ex: return 'FAIL '+str(ex)[:50]
    return 'no period in %d entries'%NE
res=collections.Counter(); kinds=collections.Counter(); per=collections.Counter()
orig=S.anyjump
def hooked(tape,state,x0):
    t2,st,info=orig(tape,state,x0)
    R,end=S.entries(tape,state,x0,2)
    if len(R)<2: p='no entry'
    else:
        l,r,s_=R[1]; p=prove(l+'^'+r,s_,len(l)-1)
    form=info.get('form',1) if t2 is not None else 'none'
    res[(form, p[0] if isinstance(p,tuple) else p)]+=1
    if isinstance(p,tuple): per[p[1]]+=1
    return t2,st,info
S.anyjump=hooked
from stall_ends import case
rnd=random.Random(int(sys.argv[2]))
for i in range(int(sys.argv[1])):
    z=rnd.choice(['001110011011001110','001110011011101110','0011010110','001110111011010110'])
    b1,b2=rnd.randint(12,16),rnd.randint(13,18); k=int(1.585*(b1+b2))+rnd.randint(0,4)
    case((z,b1,b2,k,rnd.randint(2,2**k)))
for k,v in sorted(res.items(),key=lambda x:-x[1]): print(v,k)

print('periods',dict(per))
