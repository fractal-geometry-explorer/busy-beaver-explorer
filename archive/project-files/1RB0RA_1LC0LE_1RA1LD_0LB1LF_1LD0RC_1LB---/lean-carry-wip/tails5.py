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
S=['11011011011011110110111001101101110011','110110111001001101101110010011011011010111111','1111111110010010011011011100100110110111001101101110011','1101101101101111100100100100110110111001101101110011','110110110110111101101110010011011011010111111','111111111001001001101101101101111011011010111111','11011011100100110110111001101101110011','111001001001001101101110010011011011010111111']
mn=collections.defaultdict(lambda:10**9); cnt=collections.Counter()
for k in range(int(sys.argv[1])):
    g=groups(E)
    j=min([t for t in range(len(g)) if not big(g[t])], default=len(g))
    suf=[x for gr in g[j:] for x in gr]
    key=S.index(C.lbits(suf,tail))
    if j>0 and len(g[j-1])==1:
        a,b=g[j-1][0]
        if b<=1: mn[(key,b)]=min(mn[(key,b)],a); cnt[(key,b,min(a,12))]+=1
    E, tail = C.rulecarry(E, tail) or C.tmcarry(E, tail)
for k in sorted(mn): print(k,mn[k])
for k in sorted(cnt): print(k,cnt[k])
