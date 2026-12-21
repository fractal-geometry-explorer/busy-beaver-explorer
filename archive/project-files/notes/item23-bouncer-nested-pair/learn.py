import sys, pickle, itertools
from collections import defaultdict
TM=sys.argv[1]; START=sys.argv[2]; PKL=sys.argv[3]; P=int(sys.argv[4]); TS=int(sys.argv[5])
rules={}
for qi,part in enumerate(TM.split('_')):
    for s in range(2):
        t=part[3*s:3*s+3]
        if t[2]!='-': rules[('ABCDEF'[qi],s)]=(int(t[0]),1 if t[1]=='R' else -1,t[2])
C=pickle.load(open(PKL,'rb'))
DEPTH=int(PKL.split('_')[-1].split('.')[0])
def word(u,q,s,v): return ('#',)+tuple(u)+(q+str(s),)+tuple(v)+('$',)
S=set(word(*c) for c in C)
MAXU=DEPTH-1
def ulen(w):
    n=0
    for a in w[1:]:
        if a in('0','1'): n+=1
        else: return n
    return n
def exact(w): # membership known exactly?
    return ulen(w)<=MAXU
# prefixes and suffixes
prefs=set(); sufs=set()
for w in S:
    for i in range(1,len(w)+1):
        if i<=P+1 or True:
            prefs.add(w[:i])
    for i in range(len(w)):
        if len(w)-i<=TS: sufs.add(w[i:])
prefs={p for p in prefs if len(p)<=P}
sufs.add(());print("prefs",len(prefs),"sufs",len(sufs))
def sig(p):
    return frozenset(s for s in sufs if p+s in S and (ulen(p+s)<=MAXU-0))
# BFS build DFA from '' using representative short prefixes
alpha=['#','0','1','$']+[q+s for q in 'ABCDEF' for s in '01']
start=()
rep={}; order=[]
sigs={}
def getsig(p):
    if p not in sigs: sigs[p]=sig(p)
    return sigs[p]
from collections import deque
st={}  # sig->id
reps=[]
dq=deque()
def add(p):
    g=getsig(p)
    if g not in st:
        st[g]=len(reps); reps.append(p); dq.append(p)
    return st[g]
add(start)
delta={}
while dq:
    p=dq.popleft(); i=st[getsig(p)]
    for a in alpha:
        pa=p+(a,)
        g=getsig(pa)
        if not g: continue  # dead
        if len(pa)>P and g not in st:
            # too long: map to best match (max jaccard) among existing
            best=max(st, key=lambda h: len(h&g)/max(1,len(h|g)))
            delta[(i,a)]=st[best]; continue
        delta[(i,a)]=add(pa)
acc={st[g] for g in st if () in g}
print('states',len(reps),'acc',len(acc))
pickle.dump((reps,delta,acc),open('dfa.pkl','wb'))
