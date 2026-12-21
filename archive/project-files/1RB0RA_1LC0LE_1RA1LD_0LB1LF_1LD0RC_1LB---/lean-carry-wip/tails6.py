import sys, collections
sys.path.insert(0,'.')
import frontmap as F, carry as C
THR=int(sys.argv[2])
ls = F.level_state(F.START)
E, tail = ls[3][1:], ls[4]
def groups(L):
    g=[];j=0
    while j<len(L):
        w=C.width(L,j); g.append(L[j:j+w]); j+=w
    return g
def big(gr):
    if len(gr)==4: return gr[3][1]>=6
    a,b=gr[0]
    return a+b-b%2>=THR
sufs=collections.Counter(); first={}
for k in range(int(sys.argv[1])):
    g=groups(E)
    j=min([t for t in range(len(g)) if not big(g[t])], default=len(g))
    suf=[x for gr in g[j:] for x in gr]
    key=C.lbits(suf,tail)
    sufs[key]+=1; first.setdefault(key,k)
    E, tail = C.rulecarry(E, tail) or C.tmcarry(E, tail)
print(len(sufs),'states; first seen at carries', sorted(first.values())[-5:])
for s,n in sufs.most_common(30): print(n,len(s),s[:120])
