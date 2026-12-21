import pickle,sys,collections
from lang import minimize
from tchk import check
seen=pickle.load(open('vstarts.pkl','rb'))
K=int(sys.argv[1])
tapes=[s.rstrip('0')+'$' for s in seen]   # $ = then blank
# prefix tree states = prefixes; k-tail signature
sig=collections.defaultdict(set)
for t in tapes:
  for i in range(len(t)):
    sig[t[:i]].add(t[i:i+K])
# canonical: signature frozenset
cls={};ids={}
for u,S in sig.items():
  f=frozenset(S);ids.setdefault(f,len(ids));cls[u]=ids[f]
n=len(ids)
# transitions (NFA)
tr=collections.defaultdict(set);acc=set()
for u in sig:
  for c in '01':
    v=u+c
    if v in cls: tr[(cls[u],int(c))].add(cls[v])
  if '$' in ''.join(sig[u]) and any(x.startswith('$') for x in sig[u]): acc.add(cls[u])
# determinize; missing transitions -> dead. Acc: '$' possible (rest blank)
start=frozenset([cls['']]);Q=[start];idx={start:0};D=[]
i=0
while i<len(Q):
  S=Q[i];row=[]
  for c in (0,1):
    T=frozenset(y for x in S for y in tr[(x,c)])
    # blank continuation: after acceptance, reading 0 stays accepting: handle by adding Acc states' 0-loop
    if c==0 and S&acc: T=T|frozenset(['ACC0'])
    if T not in idx: idx[T]=len(Q);Q.append(T)
    row.append(idx[T])
  D.append(row);i+=1
  if len(Q)>20000: print('too big');sys.exit()
# fix ACC0 pseudo state: behaves as accepting and loops on 0
A=set()
for j,S in enumerate(Q):
  if S&acc or 'ACC0' in S: A.add(j)
D,A=minimize(D,A)
print('K',K,'classes',n,'dfa',len(D))
check("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE",D,A,12)
res,Cl,Top=check("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE",D,A,12,verbose=False)
exec(open('rdck.py').read().split("for tv,pos")[0].replace("int(sys.argv[1])","0"))
def acc(q,s):
  for c in s: q=D[q][int(c)]
  # then blanks
  return q in A
for tv,pos,st,l,r in out:
  print(tv,[q for q in sorted(Top) if acc(q,r)],end='; ')
print()
