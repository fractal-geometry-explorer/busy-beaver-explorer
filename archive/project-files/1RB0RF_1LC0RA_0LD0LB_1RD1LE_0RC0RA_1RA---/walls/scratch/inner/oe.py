import re,sys
sys.path.insert(0,'/home/user/w2/b'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py'); sys.path.insert(0,'/home/user/bbe/tools/py')
from loc import *
from gen_cycle import ltoks
from zx import is_anchor
NP=re.compile(r'((?:10)*)1001((?:01)*)001010')
l=open(sys.argv[1]).readline().split(); w=l[3]
left,right=w.split('A>'); right=right.rstrip('0')
i=0; pairs=[]
while True:
    mn=NP.match(right,i)
    if not mn or right[mn.end():mn.end()+8].startswith('01001'):  # stop before ODD-like
        break
    # stop if this match is the ODD's prefix: ODD = (10)*1001(01)*00101001...
    if right[mn.end()-6:mn.end()+2]=='00101001': break
    pairs.append((len(mn.group(1))//2,len(mn.group(2))//2)); i=mn.end()
R0=right[i:]
print('pairs',pairs); 
pat=re.compile(r'(?:01){5,}|(?:10){5,}')
names=iter('cdefghijklmnopqrstuvwxyz')
OFF=int(sys.argv[2])
def sym(s):
    out=[];j=0
    for mm in pat.finditer(s):
        out.extend(s[j:mm.start()]); n=len(mm.group())//2
        out.append(f'({mm.group()[:2]})^{next(names)}+{min(n,OFF)}'); j=mm.end()
    out.extend(s[j:]); return ' '.join(out)
R0s=sym(R0); print('R0',R0s)
st='t 0 1 0 0 1 0 1 A> '+R0s+' 0^inf'
c=Config.parse(st)
try: run(m,c,lambda c: False,max_moves=10**7); print('no touch')
except TouchContext: print('touch')
print('ABCDEF'[c.state], ltoks(c.left), '|', ltoks(c.right)); print(c.steps)
r=list(c.right); r[0]=0
R1=ltoks(r)
assert R1.startswith('0 0 0 1 0 1 0 1 '), R1
R1=R1[len('0 0 0 1 0 1 0 1 '):]
print('R1',R1)
st3='t 0 1 0 0 1 0 1 0 F> '+R1
c=Config.parse(st3)
def stopf(c):
    if c.state!=0: stopf.armed=True; return False
    return stopf.armed and is_anchor(c.left[1:])
stopf.armed=False
try: run(m,c,stopf,max_moves=10**7); print('stopped')
except TouchContext: print('touch')
print('ABCDEF'[c.state], ltoks(c.left), '|', ltoks(c.right)); print(c.steps)
open('oe_out.txt','w').write(repr((R0s,R1,st3,'ABCDEF'[c.state]+' '+ltoks(c.left)+' | '+ltoks(c.right))))
