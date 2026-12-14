# usage: python3 doublereflect.py MACHINE L|R WORDS   (WORDS: one word per line, e.g. holdouts/<machine>/doublereflect_words.txt)
# Double reflection at one word: fast right-mover R0 meets w and is sent back (exactly one turn); state at cell -G noted;
# the head goes on left out of the window.  Later right-mover R1 (every alignment) meets what R0 left.
# Counts whether R1 is sent back once and, if so, whether its state at cell -G is the same as R0's (same) or not (SHIFTED).
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from tm import parse
from ptable import travel_sets, embed
from collections import Counter
G,P=2,6
S='ABCDEF'
def mirror(T): return {k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
def run(T,t,p,st,stop,lo,hi,maxn=5000):
    n=0
    while n<maxn:
        tr=T[(st,t[p])]
        if tr is None: return 'HALT',p,st,n
        w,d,ns=tr; t[p]=w; p+=d; st=ns; n+=1
        if not lo<=p<=hi: return 'leaves window',p,st,n
        r=stop(p,d,st)
        if r: return r,p,st,n
    return 'cap',p,st,n
def steady(T,TR,t,p,st,k=4):
    t=dict(t)
    for _ in range(k):
        tr=T[(st,t[p])]
        if tr is None or tr[1]!=1 or (st,t[p]) not in TR: return False
        w,d,ns=tr; t[p]=w; p+=d; st=ns
    return True
def oneturn(T,t,xr,sr,a,b,L):
    ch={'rl':0,'lr':0,'last':1,'at':None}; seen={}
    def stop(p,d,st):
        if d!=ch['last']:
            ch['rl' if d==-1 else 'lr']+=1; ch['last']=d
            if d==-1: ch['at']=p+1
        if ch['rl'] and d==-1: seen.setdefault(p,st)
        if ch['rl'] and d==-1 and p==a: return 'back'
        if not ch['rl'] and p==b: return 'pass'
    r=run(T,t,xr,sr,stop,a,b)
    return r,ch,seen
def lemma(T,TR,TL,w):
    L=len(w); a=-G-P; b=L+G+P+4; t0=embed(w,400); res=[]
    for j0 in range(4):
        for s0 in range(6):
            x=a+j0
            if (s0,t0[x]) not in TR or not steady(T,TR,t0,x,s0): continue
            t=dict(t0); r0,ch0,seen0=oneturn(T,t,x,s0,a,b,L)
            if r0[0]!='back' or (ch0['rl'],ch0['lr'])!=(1,0): res.append(('first not a single reflection',r0[0],ch0['rl'],ch0['lr'])); continue
            T1=dict(t)
            for j1 in range(4):
                for s1 in range(6):
                    x1=a+j1
                    if (s1,T1[x1]) not in TR or not steady(T,TR,T1,x1,s1): continue
                    t=dict(T1); r1,ch1,seen1=oneturn(T,t,x1,s1,a,b,L)
                    if r1[0]=='back':
                        same = seen1.get(-G)==seen0.get(-G)
                        k=('second reflects once' if (ch1['rl'],ch1['lr'])==(1,0) else f"second turns {ch1['rl']}+{ch1['lr']} times")+(' - same' if same else ' - SHIFTED')
                    elif r1[0]=='pass': k='second passes'
                    else: k='second '+r1[0]
                    res.append((k,w,S[s0],j0,S[s1],j1,S[seen0.get(-G,0)],S[seen1.get(-G,0)] if seen1.get(-G) is not None else '-'))
    return res
if __name__=='__main__':
    M,mir,wf=sys.argv[1],sys.argv[2]=='R',sys.argv[3]
    T=parse(M); T=mirror(T) if mir else T; TR,TL=travel_sets(T)
    tot=Counter(); bad=Counter()
    for w in [l.strip() for l in open(wf) if l.strip() and not l.startswith('#')]:
        R=lemma(T,TR,TL,w)
        for r in R:
            tot[r[0]]+=1
            if 'SHIFTED' in r[0]: bad[(w,r[0])]+=1
    for k,v in sorted(tot.items()): print(v,k)
    print('shifted by word:',dict(bad))
