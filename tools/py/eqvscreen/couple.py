"""Couple the trusted phase maps of 1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD (X: P (10)^n, phases.py) and
1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA (Y: w (10|01)^k, wordmap.py). Start both at aligned states, then drive both
with the same big random counter (k = n + delta) and check the correspondence (P,w,delta) stays consistent, and
that halts coincide."""
import sys, random, importlib.util, collections
import os
H=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','holdouts')+'/'
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
X=load('xph',H+'1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD/py/phases.py')
Y=load('ywm',H+'1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA/py/wordmap.py')
sys.set_int_max_str_digits(0)
# aligned real orbit: X phase1 (P='', n=18) with Y state where k=19
seq=Y.start()
ys=[s for s in seq if s[3]==19][0]
print('Y aligned state',ys)
def xstep(P,n):
    e=X.T(P,n%2)
    if not isinstance(e,tuple): return e
    return (e[0],X.apply_map(n,e[1]))
def ystep(s):
    w,u,q,k=s; e=Y.entry(w,u,q,k&1)
    if e[0] in ('HALT','LONG','IRREG') or len(e)!=4: return e[0] if isinstance(e,tuple) else e
    q2,w2,u2,c=e; return (w2,u2,q2,(3*k+c)>>1)
# first: the real orbit for 200 phases
P,n=X.first_phase()[1]
xs=(P,n); s=ys
# advance x until n==18
while xs[1]!=18: xs=xstep(*xs)
corr=collections.Counter(); bad=0
for i in range(400):
    d=s[3]-xs[1]; corr[(xs[0],s[0],s[1],s[2],d)]+=1
    a=xstep(*xs); b=ystep(s)
    if not isinstance(a,tuple) or not isinstance(b,tuple): print('stop',i,a,b); break
    xs,s=a,b
print('real orbit: 400 phases; distinct (P,w,u,q,delta):',len(corr))
# random walks: from each correspondence seen, re-seed n with random big values of the right size
rels={}
for (P,w,u,q,d),c in corr.items(): rels.setdefault((P,w,u,q),set()).add(d)
print('deltas per word pair:',{k:v for k,v in list(rels.items())[:12]})
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
seen=set(); halts=[0,0]; mism=0; steps=0
starts=list(corr)
W=int(sys.argv[2]) if len(sys.argv)>2 else 200; Lg=int(sys.argv[3]) if len(sys.argv)>3 else 60
for wk in range(W):
    P,w,u,q,d=random.choice(starts)
    n=random.getrandbits(256)|(1<<255)
    xs=(P,n); s=(w,u,q,n+d)
    for t in range(Lg):
        a=xstep(*xs); b=ystep(s); steps+=1
        ah=not isinstance(a,tuple); bh=not isinstance(b,tuple)
        if ah or bh:
            if ah and bh and a=='HALT' and b=='HALT': halts[0]+=1
            else: mism+=1; print('MISMATCH at',xs[0],s[:3],'parities',xs[1]%2,s[3]%2,'->',a if ah else 'cont',b if bh else 'cont')
            break
        xs,s=a,b; dd=s[3]-xs[1]
        if abs(dd)>50: mism+=1; print('DRIFT',xs[0],s[:3],dd); break
        seen.add((xs[0],s[0],s[1],s[2],dd))
print(f'walks {W}, phase steps {steps}, joint halts {halts[0]}, mismatches {mism}, distinct joint states {len(seen)}')
m=collections.defaultdict(set)
for P,w,u,q,dd in seen: m[P].add((w,u,q,dd))
print('X words mapping to more than one Y state:',sum(len(v)>1 for v in m.values()),'of',len(m))
