# window abstraction: state = first k bits of S. Least fixed point of (argument states, result relation).
import sys
from itertools import product
k=int(sys.argv[1])
def compl(pref,n):
    return [pref+''.join(b) for b in product('01',repeat=n)]
def rule(q):
    if q.startswith('1100'): return 'R4',4
    if q.startswith('1101100'): return 'R7',7
    if q[0]=='1': return 'BAD',0
    if q[1]=='1': return 'R1',2
    if q[2]=='0': return 'R2',3
    if q[3]=='0': return 'R3',4
    if q.startswith('00110'): return 'R5',5
    if q.startswith('0011100'): return 'R6',7
    return 'BAD',0
rho={}; A=set(); work=[]
def addA(q):
    if q not in A: A.add(q); rho.setdefault(q,set()); work.append(q)
start=('0011100'+'0'*k)[:k]
addA(start); tops={start}
deps={}  # state r -> set of q that used rho(r)
def use(r,q):
    addA(r); deps.setdefault(r,set()).add(q); return rho[r]
it=0
while work:
    q=work.pop(); it+=1
    name,L=rule(q)
    if name=='BAD': print('FORBIDDEN reachable:',q); sys.exit(1)
    new=set()
    if name=='R1': new.add('00'+q[2:])
    elif name=='R2': new.add('011'+q[3:])
    else:
        for r in compl(q[L:],L):
            ts=set(use(r,q))
            if name=='R3': new|={('0110'+t)[:k] for t in ts}
            elif name=='R5': new|={('01100'+t)[:k] for t in ts}
            elif name=='R6': new|={('0110110'+t)[:k] for t in ts}
            elif name=='R4':
                for t in ts: new|={('1100'+u)[:k] for u in use(t,q)}
            elif name=='R7':
                for t in ts:
                    a=('110'+t)[:k]
                    new|={('1100'+u)[:k] for u in use(a,q)}
    if not new<=rho[q]:
        rho[q]|=new
        for p in deps.get(q,()): work.append(p)
    if q in tops:
        for t in rho[q]:
            n=('0'+t)[:k]
            if n not in tops: tops.add(n); addA(n)
print('closed: k',k,'arg states',len(A),'iterations',it)
