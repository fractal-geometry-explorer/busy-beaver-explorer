#!/usr/bin/env python3
"""Event-driven exact accelerator of the word model of 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC.
Word at a visit: F> 0 1 (10)^a0 s1 (10)^a1 ... sn (10)^an 0^inf.  Between events the walls count in binary
(bit_i = 1 - s_i, LSB = wall 1); each visit costs 6*(a0+...+a_{j-1})+16 steps (j = turning wall).
usage: accel.py run MAXVISITS_LOG10 [checkpoints...]"""
import sys

def sci(x):
    s=str(x); return s if len(s)<7 else '%s.%se%d'%(s[0],s[1:4],len(s)-1)

def single(a,s,st):
    """one visit, exact rules; returns (cost, info). a: list gaps a[0..n]; s: list with s[0] unused."""
    n=len(s)-1
    k=1; Ts=[]; kind=None; S=0; mode=0; cost=16; info=None
    while k<=n:
        S+=a[k-1]
        if s[k]==1:
            if a[k]==0: raise Exception('weird [1]0')
            s[k]=0; a[k]-=1; kind='I'
            if a[k]==0 and k<n:
                g=a[k-1]
                info=('TF' if s[k+1]==0 else 'AF',k,g)
                if s[k+1]==0 and k>1 and g==1 and s[k-1]==1: info=('PRECURSOR',k,g)
            break
        if k<n and a[k]==0:
            if s[k+1]==1:
                kind='A'; S+=a[k]; a[k-1]+=a[k]+a[k+1]; del a[k:k+2]; del s[k:k+2]; n-=2; break
            if k+1<n and a[k+1]==0:
                if s[k+2]==0: return None,('HALT',k,0)
                raise Exception('weird T0[1]')
            if k+1==n and a[k+1]<=1: raise Exception('weird Tend')
            Ts.append(k); S+=a[k]; k+=2; continue
        s[k]=1; k+=1
    if kind is None:
        S+=a[n]; kind='E'; a.append(1); s.append(1); n+=1; mode=1; cost+=7; st['E']+=1
    for j in reversed(Ts):
        if not mode:
            a[j-1]-=1; s[j]=1; a[j]=2; s[j+1]=0; mode=1; cost+=19; st['T']+=1
            if a[j-1]<0: raise Exception('weird neg')
        else:
            a[j-1]+=a[j]+a[j+1]; del a[j:j+2]; del s[j:j+2]; n-=2; mode=0; cost+=3; st['TD']+=1
    if kind=='A': st['A']+=1
    if not mode: a[0]+=2
    else:
        a0=a[0]; a[0:1]=[0,a0+1]; s[1:1]=[0]
    while len(s)>1 and s[-1]==0 and a[-1]==0: a.pop(); s.pop()
    return 6*S+cost, info

def counter(s):
    N=0
    for i in range(len(s)-1,0,-1): N=2*N+(1-s[i])
    return N

def first_ge(N,mod,res,lo):
    """smallest x>lo with x = res mod 'mod'"""
    x=lo+1; r=(res-x)%mod; return x+r

def bulk(a,s,m):
    """advance m pure-counter visits; returns cost"""
    n=len(s)-1; N=counter(s)
    cost=16*m+6*(m*a[0]+m*(m-1))
    for i in range(1,n+1):
        mod=1<<i
        # passes: x in (N,N+m], x=0 mod 2^i ; turns: x = 2^(i-1) mod 2^i
        P=(N+m)//mod - N//mod
        Tn=(N+m-(mod>>1))//mod - (N-(mod>>1))//mod
        bit=1-s[i]
        if bit: ssum=P*a[i]-P*(P-1)//2
        else: ssum=P*a[i]-P*(P+1)//2
        cost+=6*ssum
        a[i]-=Tn
    N2=N+m
    for i in range(1,n+1): s[i]=1-((N2>>(i-1))&1)
    a[0]+=2*m
    return cost

def next_event(a,s,v,stops):
    n=len(s)-1; N=counter(s)
    best=(1<<n)-N  # overflow visit index t (>=1)
    for j in range(1,n+1):
        if a[j]==0:
            # pending pair: resolution at first t>=1 with (N+t)=0 mod 2^j
            t=first_ge(N,1<<j,0,N)-N; best=min(best,t)
        else:
            # creation: a[j]-th turn of wall j
            x=first_ge(N,1<<j,1<<(j-1),N)+(a[j]-1)*(1<<j); best=min(best,x-N)
    for c in stops:
        if c>v: best=min(best,c-v+1)
    return best

def run(maxv,stops=(),log=None):
    a=[1]; s=[0]; v=1; t=9; st={'E':0,'T':0,'TD':0,'A':0}; events=[]
    while v<maxv:
        m=next_event(a,s,v,stops)
        if v+m-1>=maxv: m=maxv-v+1
        if m>1:
            t+=bulk(a,s,m-1); v+=m-1
        if v in stops: yield ('CK',v,t,list(a),list(s))
        if v>=maxv: break
        c,info=single(a,s,st)
        if c is None: yield ('HALT',v,t,info,None); return
        if info: yield ('EV',v,t,info,len(s)-1)
        t+=c; v+=1
    yield ('END',v,t,st,(list(a),list(s)))

if __name__=='__main__':
    if sys.argv[1]=='check':
        cks=[int(x) for x in sys.argv[2:]]
        for r in run(max(cks)+1,stops=set(cks)):
            if r[0]=='CK':
                v,t,a,s=r[1:]
                print('v%d t%d: %s'%(v,t,' '.join([str(a[0])]+['[%d] %d'%(s[i],a[i]) for i in range(1,len(s))])))
    elif sys.argv[1]=='run':
        maxv=10**int(sys.argv[2])
        for r in run(maxv):
            if r[0]=='EV':
                v,t,info,n=r[1:]
                if info[0]!='AF': print('%s v=%s t=%s k=%d gap=%d n=%d ratio=%.3g'%(info[0],sci(v),sci(t),info[1],info[2],n,info[2]/v if v<10**300 else float(info[2]*10**12//v)/1e12))
            elif r[0]=='HALT': print('HALT',r)
            elif r[0]=='END':
                v,t,st,(a,s)=r[1:]
                print('END v=%s t=%s walls=%d stats=%s'%(sci(v),sci(t),len(s)-1,st))
