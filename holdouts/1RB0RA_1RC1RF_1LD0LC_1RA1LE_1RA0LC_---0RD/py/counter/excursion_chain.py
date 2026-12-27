"""Excursion as a chain of counters (twelfth pass). python3 excursion_chain.py SAMPLES SEED
Carries out of the first run of an excursion into the rest of the right part: probe in D, then hit in A, at the
left end of the rest; the rest is run by segproof (runs by the run law, blocks passed whole). Per hit: comes back in
D (absorbed), or the head reaches the right end."""
import sys,re,pickle,collections; sys.path.insert(0,'.')
import segproof as G
G.PEELING=True
def rest_of(Sx):
    m=re.match(r'(.{20})((?:1001)+)',Sx)
    return Sx[m.end():],len(m.group(2))//4
def inject(segs,st):
    a,b,st2=G.run(segs,0,0,st,lambda *x:False,10**7)
    return ('back' if a<0 else 'right end'),st2
def chain(R,N=2000):
    segs=G.parse(R)
    if segs[0][0]!='lit' or not segs[0][1]: return 'starts with a block'
    seen={}; hits=collections.Counter(); out=[]
    for i in range(N):
        try:
            w,st=inject(segs,'D')
            if (w,st)!=('back','E'): return 'probe %d: %s %s'%(i,w,st)
            w,st=inject(segs,'A')
        except G.Fail as e: return 'hit %d: FAIL %s'%(i,e)
        if w!='back' or st!='D': return 'hit %d ends: %s in %s'%(i+1,w,st)
        k=tuple(''.join(s[1]) if s[0]=='lit' else (s[0],s[1] if s[0]=='pass' else '') for s in segs)
        vals=tuple(s[1] for s in segs if s[0] in ('run','plain'))
        out.append(vals)
        if k in seen:
            j=seen[k]; return ('PERIOD',i+1-j,'from hit',j,'number gains',tuple(x-y for x,y in zip(vals,out[j-1])))
        seen[k]=i+1
    return 'no period'

def apply(R,ncar,maxit=200000):
    try: return _apply(R,ncar,maxit,G.parse)
    except G.Fail as e1:
        try: return _apply(R,ncar,maxit,G.parse_plain)
        except G.Fail as e2: raise G.Fail('run reading: %s / plain reading: %s'%(e1,e2))
def _apply(R,ncar,maxit,P):
    """the rest R after ncar carries (each a probe in D then a hit in A), with acceleration: once the literal cells
    repeat, jump whole periods until a number is two periods from full"""
    segs=P(R); done=0; seen={}; hist=[]; it=0
    while done<ncar:
        it+=1
        if it>maxit: raise G.Fail('too many steps')
        w,st=inject(segs,'D')
        if (w,st)!=('back','E'): raise G.Fail('probe answered %s %s'%(w,st))
        w,st=inject(segs,'A')
        if (w,st)!=('back','D'): raise G.Fail('hit answered %s %s'%(w,st))
        done+=1
        k=tuple(''.join(s[1]) if s[0]=='lit' else (s[0],s[1] if s[0]=='pass' else '') for s in segs)
        vals=[s[1] for s in segs if s[0] in ('run','plain')]
        hist.append(vals)
        if k in seen:
            j=seen[k]; P=len(hist)-j; g=[a-b for a,b in zip(vals,hist[j-1])]
            m=(ncar-done)//P
            for (s_,gi) in zip([s for s in segs if s[0] in ('run','plain')],g):
                if gi>0: m=min(m,(3**s_[2]-1-s_[1])//gi-2)
            if m>0:
                for s_,gi in zip([s for s in segs if s[0] in ('run','plain')],g): s_[1]+=m*gi
                done+=m*P
            seen={}; hist=[]
        else: seen[k]=len(hist)
    return segs
def flat(segs):
    out=''
    for s in segs:
        if s[0]=='lit': out+=''.join(s[1])
        elif s[0]=='pass': out+=s[1]*s[2]
        elif s[0]=='run':
            v=s[1]; d=''
            for _ in range(s[2]): d+={0:'1001',1:'1000',2:'1011'}[v%3]; v//=3
            out+=d
        elif s[0]=='plain':
            v=s[1]; d=''
            for _ in range(s[2]): d+={0:'0110',1:'0010',2:'1110'}[v%3]; v//=3
            out+=d
    return out

if __name__=='__main__':
    import random,time,collections
    import stalldrv as S, zonerec as Z
    from hybrid3 import rundigits
    res=collections.Counter(); caps=[]
    orig=S.exitB
    def hk(tape,state,k):
        o=S.run([S.BIN+'gsimx',tape,state,str(6*k-4)])[0].split()
        if o[0] not in('HALT','NOOVERFLOW','TIMEOUT'): caps.append((k,o[3][o[3].index('^')+1:]))
        return orig(tape,state,k)
    S.exitB=hk
    from stall_ends import case
    rnd=random.Random(int(sys.argv[2]))
    for i in range(int(sys.argv[1])):
        z=rnd.choice(['001110011011001110','001110011011101110','0011010110','001110111011010110'])
        b1,b2=rnd.randint(12,16),rnd.randint(13,18); k=int(1.585*(b1+b2))+rnd.randint(0,4)
        case((z,b1,b2,k,rnd.randint(2,2**k)))
    print(len(caps),'overflows',flush=True)
    for k,Sx in caps:
        m=0
        while Sx[20+4*m:24+4*m]=='1001': m+=1
        B=3*2**(k-1); e=(2*(B-1))//27; d,out=rundigits(e,m)
        if not out: res['no carry out of the first run']+=1; continue
        R=Sx[20+4*m:]
        t=time.time()
        try: a=flat(apply(R+'0'*60,out)).rstrip('0'); 
        except Exception as ex: a='FAIL '+str(ex)[:140]
        try: b=Z.zoneR(R,out).rstrip('0')
        except Exception as ex: b='ZFAIL'
        r='same' if a==b else (a if a.startswith('FAIL') else ('zone rule refused' if b=='ZFAIL' else 'DIFFERENT'))
        res[r]+=1
        print(k,m,out,r,'%.1fs'%(time.time()-t),flush=True)
    print(dict(res))
    
