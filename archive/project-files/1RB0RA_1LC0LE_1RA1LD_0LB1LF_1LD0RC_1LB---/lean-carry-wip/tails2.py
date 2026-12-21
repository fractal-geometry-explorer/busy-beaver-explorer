import sys, collections
sys.path.insert(0,'.')
import frontmap as F, carry as C
ls = F.level_state(F.START)
E, tail = ls[3][1:], ls[4]
K=int(sys.argv[2])
sufs=collections.Counter(); bad=collections.Counter()
def groups(L):
    g=[];j=0
    while j<len(L):
        w=C.width(L,j); g.append(L[j:j+w]); j+=w
    return g
def ok(gr):
    if len(gr)==4:  # Q
        return gr[3][1]>=4
    a,b=gr[0]
    if b<=1: return a>=6
    return True
for k in range(int(sys.argv[1])):
    bits=C.lbits(E,tail)
    g=groups(E)
    pre,suf=g[:-K],g[-K:]
    for gr in pre:
        if not ok(gr): bad[(tuple(map(tuple,gr)),tuple(tuple(map(tuple,x)) for x in suf))]+=1
    sb=C.lbits([x for gr in suf for x in gr],tail)
    sufs[sb]+=1
    E, tail = C.rulecarry(E, tail) or C.tmcarry(E, tail)
print(len(sufs),'suffix bit-states'); 
for s,n in sufs.most_common(): print(n,s)
print('bad',sum(bad.values()))
for x,n in bad.most_common(10): print(n,x)
