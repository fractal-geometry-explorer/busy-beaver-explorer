import pickle,random,collections
from build4 import build
from tchk import check
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
D,A=build()
r,Cl,Top=check(T,D,A,14,verbose=True)
n=len(D)
pairs=list(pickle.load(open('pairs.pkl','rb')));random.seed(0);random.shuffle(pairs)
def states(s):
  out=[]
  for x in range(n):
    q=x
    for c in s: q=D[q][c]
    if q in A: out.append(x)
  return out
cnt=collections.Counter();ex={}
for inp,outp in pairs[:3000]:
  X=states(inp);Y=states(outp)
  if not X: k='in-uncovered'
  elif not Y: k='out-uncovered'
  elif any((x,y) in Cl for x in X for y in Y): k='ok'
  else: k='noCl'
  cnt[k]+=1; ex.setdefault(k,(inp,outp))
print(cnt)
for k,(i,o) in ex.items():
  if k!='ok': print(k,''.join(map(str,i))[:120],'->',''.join(map(str,o))[:120])
