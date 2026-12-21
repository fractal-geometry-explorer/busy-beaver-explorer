# validate inward DFAs (dict (s,x)->s', start 'Z', all states accepting) against real run samples
import random
M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE"
def sim_samples(T, nsamp, seed=1):
    import array
    random.seed(seed)
    pts=sorted(random.sample(range(T),nsamp))
    d={}
    for i,p in enumerate(M.split('_')):
        for r in range(2):
            x=p[3*r:3*r+3]; d[(i,r)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65) if x[2]!='-' else None
    N=1<<22; t=bytearray(N); h=N//2; st=0; lo=hi=h; j=0
    for k in range(T):
        if k==pts[j]:
            yield k,st,t,h,lo,hi
            j+=1
            if j==len(pts): return
        r=t[h]; w,m,s=d[(st,r)]; t[h]=w; h+=m; st=s
        if h<lo: lo=h
        if h>hi: hi=h
def runL(TL,t,h,lo):
    q='Z'
    for i in range(lo-1,h):
        q=TL.get((q,t[i]))
        if q is None: return i
    return None
def runR(TR,t,h,hi):
    q='Z'
    for i in range(hi+1,h-1,-1):
        q=TR.get((q,t[i]))
        if q is None: return i
    return None
def validate(TL,TR,T=3_000_000,n=3000,show=3):
    bad=0
    for k,st,t,h,lo,hi in sim_samples(T,n):
        a=runL(TL,t,h,lo); b=runR(TR,t,h,hi)
        if a is not None or b is not None:
            bad+=1
            if bad<=show:
                s=''.join(map(str,t[max(lo,h-40):h]))+'['+"ABCDEF"[st]+str(t[h])+']'+''.join(map(str,t[h+1:min(hi+1,h+60)]))
                print('step',k,'L' if a is not None else '', 'R' if b is not None else '', s)
    print('bad',bad,'of',n)
