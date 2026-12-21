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
def regular(gr):
    if len(gr)==4: return gr[3][1]>=4
    a,b=gr[0]
    return b>=2 or a>=6
sufs=collections.Counter(); trans=collections.Counter()
prev=None
for k in range(int(sys.argv[1])):
    g=groups(E)
    i=len(g)
    while i>0 and regular(g[i-1]): i-=1
    # minimal tail: from the last irregular group to the end
    j=min([t for t in range(len(g)) if not regular(g[t])], default=len(g))
    suf=[x for gr in g[j:] for x in gr]
    key=C.lbits(suf,tail)
    sufs[key]+=1
    if prev is not None: trans[(prev,key)]+=1
    prev=key
    E, tail = C.rulecarry(E, tail) or C.tmcarry(E, tail)
print(len(sufs),'tail states')
for s,n in sufs.most_common(): print(n,s)
