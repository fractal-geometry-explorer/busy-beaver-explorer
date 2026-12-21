import sys,re
sys.path.insert(0,'.')
from vx import *
x=VX(M1); x.start()
def toks(w):
    j=0
    while w.startswith('00110',j): j+=5
    out=[]
    w=w+'0'*12
    while j<len(w)-12:
        for t,c in (('1100','D'),('0110','o'),('0010','i')):
            if w.startswith(t,j): out.append(c); j+=4; break
        else: out.append(w[j]); j+=1
    return ''.join(out)
R=[int(a) for a in sys.argv[1:]]
while x.round_no<max(R):
    x.round()
    if x.round_no in R:
        s=toks(x.word())
        print(x.round_no, len(s), s[:30], '...', [(m.start(),m.group(0)) for m in re.finditer(r'[01]+', s)], '... END', s[-40:])
