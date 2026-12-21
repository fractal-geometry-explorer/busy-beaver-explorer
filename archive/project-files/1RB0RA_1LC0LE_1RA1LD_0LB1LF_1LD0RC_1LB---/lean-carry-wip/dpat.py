import sys, collections
sys.path.insert(0,'.')
import frontmap as F, carry as C
ls = F.level_state(F.START)
E, tail = ls[3][1:], ls[4]
def cls(a,b):
    s='G' if a>=1 else 'O'
    return s+('0' if b==0 else '1' if b==1 else 'T')
pairs=collections.Counter(); seqs=collections.Counter(); smalla=collections.Counter()
for k in range(int(sys.argv[1])):
    L=[(0,0)]+E   # L1 resets
    # right pass: levels from index1 while b<=1
    seq=[]
    for j in range(1,len(L)):
        a,b=L[j]; seq.append(cls(a,b))
        if b>=2: break
    seqs[' '.join(seq)]+=1
    for x,y in zip(seq,seq[1:]): pairs[(x,y)]+=1
    for (a,b) in E:
        if 1<=a<6: smalla[(a,min(b,3))]+=1
    r = C.rulecarry(E, tail) or C.tmcarry(E, tail)
    E, tail = r
print(len(seqs),'distinct right-pass sequences')
for s,n in seqs.most_common(60): print(n,s)
print(pairs)
print(sorted(smalla.items()))
