import sys, collections
sys.path.insert(0,'.')
import frontmap as F, carry as C
ls = F.level_state(F.START)
E, tail = ls[3][1:], ls[4]
def groups(L):
    g=[];j=0
    while j<len(L):
        w=C.width(L,j); g.append(L[j:j+w]); j+=w
    return g
def big(gr):
    if len(gr)==4: return gr[3][1]>=4
    a,b=gr[0]
    return a+b-b%2>=6
sufs=collections.Counter(); adj=collections.Counter()
for k in range(int(sys.argv[1])):
    g=groups(E)
    j=min([t for t in range(len(g)) if not big(g[t])], default=len(g))
    if any(not big(x) for x in g[:j]): print('??')
    suf=[x for gr in g[j:] for x in gr]
    key=C.lbits(suf,tail)
    sufs[key]+=1
    if j>0:
        a,b=g[j-1][0] if len(g[j-1])==1 else ('Q',g[j-1][3][1])
        adj[(key, 'Q' if a=='Q' else ('b0' if b==0 else 'b1' if b==1 else 'T'))]+=1
    E, tail = C.rulecarry(E, tail) or C.tmcarry(E, tail)
print(len(sufs),'tail states')
for s,n in sufs.most_common(): print(n,s)
for s,n in sorted(adj.items()): print(n,s)
