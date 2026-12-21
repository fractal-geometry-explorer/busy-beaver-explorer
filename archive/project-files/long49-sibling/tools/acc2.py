import sys
sys.setrecursionlimit(1000000)
def parse(s):
    T={};st="ABCDEF"
    for i,g in enumerate(s.split('_')):
        for b in (0,1):
            t=g[3*b:3*b+3]
            T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,st.index(t[2]))
    return T
class Bad(Exception): pass
import collections
LOG=collections.Counter()
def mk(TM):
    T=parse(TM)
    step_cache={}
    def seg1(u, isend):
        # one call on segment u (tuple). returns (u', passes) or None. if isend, rest is 0inf (no oracle): simulate raw, may grow.
        key=(u,isend)
        if key in step_cache: return step_cache[key]
        tape=[0,1]+list(u)+[0]*4; m=len(u); pos=2; q=1; passes=0; steps=0
        res=None
        while True:
            steps+=1
            if steps>2000000: res=None; break
            if pos<0:
                if pos==-1 and q==2 and tape[0]==1 and tape[1]==0:
                    s=tape[2:]
                    if isend:
                        while s and s[-1]==0: s.pop()
                    else: s=s[:m]
                    res=(tuple(s),passes)
                else: res=None
                break
            if not isend and pos==2+m:
                if q==1 and tape[pos-2]==0 and tape[pos-1]==1:
                    passes+=1; tape[pos-2]=1; tape[pos-1]=0; pos-=3; q=2; continue
                res=None; break
            if pos>=len(tape)-1: tape+=[0]*8
            t=T[(q,tape[pos])]
            if t is None: raise Bad('halt')
            tape[pos]=t[0]; pos+=t[1]; q=t[2]
        step_cache[key]=res
        return res
    def orbit(u,K,isend):
        # apply K calls; return (u_final, total passes) or None
        seen={}; seq=[]; tot=0; cur=u; i=0
        while i<K:
            if cur in seen and not isend:
                i0,t0=seen[cur]; L=i-i0; P=tot-t0
                rem=K-i; cyc=rem//L; tot+=cyc*P; i+=cyc*L
                seen={}  # finish remainder
                while i<K:
                    r=seg1(cur,isend); cur,p=r; tot+=p; i+=1
                return cur,tot
            seen[cur]=(i,tot)
            r=seg1(cur,isend)
            if r is None: return None
            cur,p=r; tot+=p; i+=1
        return cur,tot
    def calls(suf,K):
        if K==0: return suf
        n=len(suf)
        for m in range(2,n):
            if True:
                r=orbit(tuple(suf[:m]),K,False)
                if r is not None:
                    u,J=r
                    LOG[tuple(suf[:m])]+=1
                    return list(u)+calls(suf[m:],J)
        r=orbit(tuple(suf),K,True)
        if r is None: raise Bad(('end fail',''.join(map(str,suf))))
        return list(r[0])
    return calls
if __name__=='__main__':
    TM=sys.argv[1]; r=[int(c) for c in sys.argv[2]]; R=int(sys.argv[3])
    calls=mk(TM)
    for k in range(R):
        r=calls([1,0]+r,1)
        print(k+1,len(r),''.join(map(str,r)),flush=True)
