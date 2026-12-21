import sys,re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
import vx
from collections import Counter
x=vx.VX(vx.M1); x.start()
while x.round_no<int(sys.argv[1]): x.round()
C=Counter(); seen=set()
class P(dict):
    def __setitem__(self,i,v):
        if i<40: return
        w=x.word()[i:]
        key=(i,w[:200])
        if key in seen: return
        seen.add(key)
        out=[];j=0
        while j<len(w):
            for t,c in (('1100','D'),('0110','o'),('0010','i')):
                if w.startswith(t,j): out.append(c); j+=4; break
            else: out.append(w[j]); j+=1
        s=''.join(out)
        defs=tuple(m.group(0) for m in re.finditer(r'[01]+',s))
        C[(len(defs),defs[:3])]+=1
    def get(self,i,d=0): return 0
x.prof=P()
while x.round_no<int(sys.argv[2]): x.round()
for k,v in C.most_common(25): print(v,k)
