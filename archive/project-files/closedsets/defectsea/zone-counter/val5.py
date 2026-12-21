import sys
L=int(sys.argv[1]); sys.argv=['x',str(L),'0','0']
exec(open('zx5.py').read().split("if __name__")[0])
def absof(cells):
    N=len(cells); c=L if (N-L)%2==0 else L+1
    rest=cells[c:]; P=len(rest)//2
    if any(rest[2*j:2*j+2] not in ('10','00') for j in range(P)): return None
    defs=[j for j in range(P) if rest[2*j:2*j+2]=='00' and P-1-j>0]
    bulkp=(P-3)%3
    stk=[]
    for j in sorted(defs,reverse=True):
        if not stk or stk[-1]!=j%3: stk.append(j%3)
    if not stk or stk[0]!=bulkp: stk=[bulkp]+stk
    return (cells[:c],tuple(stk)), stk
rows=[l.split()[2] for l in open('raw.txt')]
import collections
C=collections.Counter()
for k in range(30,len(rows)-1):
    a=absof(rows[k]); b=absof(rows[k+1])
    if a is None or b is None: C['skip']+=1; continue
    outs=nxt(a[0])
    hits=[(kind,p) for kind,p,r in outs if r==b[0]]
    # weaker: W and p1 match
    w=[(kind,p,r[1]) for kind,p,r in outs if len(r)==2 and r[0]==b[0][0]]
    if hits: C['ok']+=1
    elif w: 
        C['Wonly']+=1
        if C['Wonly']<5: print(k,'real',b[1],'abs',w, 'from',a[1])
    else:
        C['miss']+=1
        if C['miss']<4: print(k,'MISS',a[0][0],b[0][0],[(kind,p,r[0][:60] if isinstance(r[0],str) else r) for kind,p,r in outs])
print(C)
