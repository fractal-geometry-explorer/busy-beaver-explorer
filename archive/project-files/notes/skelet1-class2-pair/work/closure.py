import sys, random, collections; sys.path.insert(0,'py')
from counter import *
W=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(int(sys.argv[3])); MAXC=int(sys.argv[4]) if len(sys.argv)>4 else 7
files=sys.argv[5:] if len(sys.argv)>5 else ['pmA%d.txt'%W,'pmD%d.txt'%W]
S=set()
for f in files:
    for l in open(f).readlines()[2:]:
        S.add(tuple(l.split()[2:]))
def abst(n): return '' if n==0 else ('a' if n==1 else 'A')
def toks(left):
    out=[]
    for w,n in left: out.append(('B'+abst(n)) if w=='10' else w*n)
    return ['^']+out+['$']
succ=collections.defaultdict(list)
for w in S: succ[w[:-1]].append(w[-1])
starts=[w for w in S if w[0]=='^']
def gen(maxlen=40):
    while True:
        w=list(random.choice(starts))
        while w[-1]!='$' and len(w)<maxlen:
            nx=succ.get(tuple(w[-(W-1):]))
            if not nx: break
            w.append(random.choice(nx))
        if w[-1]=='$': return w
def concrete(w):
    t=[]
    for s in w[1:-1]:
        if s=='Ba': t.append(('10',1))
        elif s=='BA': t.append(('10',random.randint(2,MAXC)))
        else: t.append((s,1))
    return canon(t)
def stopf(L,R,q,c,steps): return steps>0 and q=='B' and not R and c==0 and parseK(canon(L)) is not None
bad=collections.Counter(); ok=0; halts=0
for i in range(N):
    w=gen(); left=concrete(w)
    if toks(left)!=w: continue  # canon changed it
    r=simulate(left,[],'B',0,stopf)
    if r[0]=='HALT': halts+=1; print('HALT',' '.join(w)); continue
    L=canon(r[0]); t=toks(L)
    viol=[tuple(t[j:j+W]) for j in range(len(t)-W+1) if tuple(t[j:j+W]) not in S]
    if viol:
        bad[viol[0]]+=1
        if sum(bad.values())<=8: print('VIOL',' '.join(w),'\n   ->',' '.join(t),'\n   ',viol[:3])
    else: ok+=1
print('ok',ok,'halts',halts,'viol',sum(bad.values()))
for k,v in bad.most_common(20): print(v,k)
