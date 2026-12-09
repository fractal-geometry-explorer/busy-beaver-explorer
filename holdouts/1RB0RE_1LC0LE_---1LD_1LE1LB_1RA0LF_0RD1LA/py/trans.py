"""trans.py: read lvis output; keep the visits '0 1 0 6 4 5 X' and '0 1 0 6 5 X'; print the non-drain transitions
(a drain is  6^a 0^2 b R -> 6^(a-1) 0^2 (b+15) R)."""
import sys,re
def tk(s):
    out=[]
    for t in s:
        if t.startswith('1^'): out.append(('T',int(t[2:]),1)); continue
        if '^' in t: k,m=t.split('^'); out.append((int(k),int(m)))
        else: out.append((int(t),1))
    return out
def isdrain(x,y):
    # x = [ (6,a) (0,2) (b,1) R ]
    if len(x)<3 or x[0][0]!=6 or x[1]!=(0,2): return False
    a=x[0][1]; b=x[2][0]
    if x[2][1]!=1: return False
    want=([(6,a-1)] if a>1 else [])+[(0,2),(b+15,1)]+x[3:]
    return y==want
prev=None
for line in sys.stdin:
    p=line.split()
    if p[1:7]==['0','1','0','6','4','5']: X=p[7:]; tag='45'
    elif p[1:6]==['0','1','0','6','5']: X=p[6:]; tag='5'
    else: continue
    cur=(int(p[0]),tag,tk(X),' '.join(X))
    if prev and not (prev[1]=='45' and cur[1]=='45' and isdrain(prev[2],cur[2])):
        print(prev[0],prev[1],prev[3][:150]); print('  ->',cur[0],cur[1],cur[3][:150])
    prev=cur
