import os; HERE = os.path.dirname(os.path.abspath(__file__))
import sys
sys.argv=['x','3','12','400']
src=open(os.path.join(HERE, 'sched.py')).read().split('for p in PH:')[0]
exec(src)
import itertools
shown=0
for p in PH:
  for tl in tails:
    X0=p+''.join(W[w] for w in tl); X=X0
    for c in range(1,13):
        X=send(X,'A'); Y=X
        if c<6: continue
        ok=False; hist=[]
        for v in range(400):
            Y=send(Y,'E')
            if v>=9 and clean(Y): ok=True; break
        if not ok and shown<6:
            shown+=1
            ws=lambda Z:' '.join(Z[k:k+4] for k in range(0,min(len(Z),80),4))
            print('start',ws(X0),'c',c,'after burst',ws(X),'after 400 visits',ws(Y))
