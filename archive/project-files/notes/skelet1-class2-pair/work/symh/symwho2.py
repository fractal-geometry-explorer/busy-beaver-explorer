# Which comparisons in the symbolic trimmed run need H > 2^30? Logs caller and the polynomial.
import sys,collections
import linh2
from linh2 import P, STATS
LOG=collections.Counter(); EX={}
orig=P.sign
def sign(s):
    top=max(s.c); lead=s.c[top]
    if top>0:
        rest=sum(abs(v) for k,v in s.c.items() if k<top); ratio=(rest+abs(lead)-1)//abs(lead)
        if ratio>=2**31:
            f=sys._getframe(1); chain=[]
            for _ in range(4):
                if f is None: break
                chain.append('%s:%d'%(f.f_code.co_name,f.f_lineno)); f=f.f_back
            key=' < '.join(chain); LOG[key]+=1
            if key not in EX: EX[key]=(repr(s),ratio)
    return orig(s)
P.sign=sign
sys.argv=[sys.argv[0]]+sys.argv[1:]
try:
    exec(open('symkeep2.py').read())
finally:
    for k,v in LOG.most_common(): print(v,k,EX[k])
