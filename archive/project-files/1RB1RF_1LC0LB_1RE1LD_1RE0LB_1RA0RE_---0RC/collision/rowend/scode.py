exec(open('exact.py').read())
import itertools
L=30
X=enc('[1100] [1100] [1101] 1^%d 0'%L)
S=[]
for c in range(1,200):
    X=sendx(0,X)[1]
    s=''.join(map(str,X)); ws=[s[i:i+4] for i in range(12,len(s),4)]
    S.append([{'1000':'0','1001':'1','1011':'2'}[w] for w in ws[:-1]])
for perm in itertools.permutations(range(3)):
    val=lambda d: sum(perm[int(x)]*3**i for i,x in enumerate(d))
    for sgn in (1,-1):
      rel=[(sgn*val(S[c-1])-2*c) % 3**12 for c in range(1,200)]
      rel2=[(sgn*val(S[c-1])-c) % 3**12 for c in range(1,200)]
      if len(set(rel))==1 or len(set(rel2))==1: print(perm,sgn,set(rel),set(rel2))
print(S[:6])
