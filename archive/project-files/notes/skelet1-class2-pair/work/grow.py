import sys, random, collections, pickle; sys.path.insert(0,'py')
from counter import *
W=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(int(sys.argv[3])); MAXC=int(sys.argv[4]); ROUNDS=int(sys.argv[5])
S=set()
for f in ['pmA%d.txt'%W,'pmD%d.txt'%W]:
    for l in open(f).readlines()[2:]: S.add(tuple(l.split()[2:]))
def abst(n): return '' if n==0 else ('a' if n==1 else 'A')
def toks(left):
    return ['^']+[(('B'+abst(n)) if w=='10' else w*n) for w,n in left]+['$']
def stopf(L,R,q,c,steps): return steps>0 and q=='B' and not R and c==0 and parseK(canon(L)) is not None
def concrete(w):
    t=[]
    for s in w[1:-1]:
        if s=='Ba': t.append(('10',1))
        elif s=='BA': t.append(('10',random.choice([2,2,3,random.randint(2,MAXC)])))
        else: t.append((s,1))
    return canon(t)
for rnd in range(ROUNDS):
    succ=collections.defaultdict(list)
    for w in S: succ[w[:-1]].append(w[-1])
    starts=[w for w in S if w[0]=='^']
    new=set(); ok=0; halts=0; nv=0
    for i in range(N):
        w=list(random.choice(starts))
        while w[-1]!='$' and len(w)<40:
            nx=succ.get(tuple(w[-(W-1):]))
            if not nx: break
            w.append(random.choice(nx))
        if w[-1]!='$': continue
        left=concrete(w)
        if toks(left)!=w: continue
        r=simulate(left,[],'B',0,stopf)
        if r[0]=='HALT':
            halts+=1
            if halts<4: print('  HALT from',' '.join(w), [n for t,n in left if t=='10'])
            continue
        t=toks(canon(r[0]))
        v=[tuple(t[j:j+W]) for j in range(len(t)-W+1) if tuple(t[j:j+W]) not in S]
        if v: nv+=1; new.update(v)
        else: ok+=1
    print('round',rnd,'|S|',len(S),'ok',ok,'viol',nv,'halts',halts,'new',len(new),flush=True)
    if halts or not new: break
    S|=new
pickle.dump(S,open('S%d.pkl'%W,'wb'))
