import sys, itertools, re
sys.path.insert(0,'/home/user/w')
from mtab import *
from stdparse import parse
m=Machine.parse(sys.argv[1])
WL=re.compile(r'(10011|10010|1001100|100110|1001|0)')
def parse_std(s):
    # split into tokens of 1000-runs and walls
    s=s[:-1]; out=[]; i=0
    while i<len(s):
        if s.startswith('1000',i):
            if out and isinstance(out[-1],int): out[-1]+=1
            else: out.append(1)
            i+=4
        else:
            for w in ['1001100','100110','10011','10010','1001','0']:
                if s.startswith(w,i) and not (w!='0' and False): break
            out.append(w); i+=len(w)
    return out
ent=set()
for p,q in itertools.product(range(6),range(6)):
    s=f"0^inf D> {'1000 '*6}(1000)^x {P[p]} 1000 1000 1000 1000 {P[q]} {'1000 '*8}(1000)^y 1001 {'1000 '*6}(1000)^z R"
    c=symtm.Config.parse(s); prev=None
    for i in range(60):
        try: c=symtm.run(m,c,sample,max_moves=40000,rotate=True)
        except Exception as e: print('ERR',P[p],P[q],type(e).__name__); break
        st=tstr(c.right); c=symtm.Config(c.left,c.state,c.right,0)
        if not STD.match(st):
            t=parse(prev); key=tuple(t[1:4]); print(P[p],P[q],"entry:",t[:5]); ent.add(key); break
        prev=st
print(len(ent))
for e in sorted(ent): print(e)
