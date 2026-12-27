"""The damaged form. stall.py H FAR ENTRIES: a tape in the usual form with a small binary counter, the first block,
a second block of H copies and the damaged counter FAR beyond it. Prints the tape beyond the second block at each
entry of the head (cross.c) and fits: prefix + ternary run that has received 2*floor((e+b2)/p)+b hits after e entries."""
import sys,re,subprocess,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fast import BIN
from hybrid3 import build
from zonerec import urun
if not os.path.exists(BIN+'cross'): subprocess.check_call(['gcc','-O3','-o',BIN+'cross',BIN+'cross.c'])
H=int(sys.argv[1]); far=sys.argv[2]; E=int(sys.argv[3])
Y='1101'*150+'0011101110'+'1101'*H+far
tape=build(dict(kind='ext',L='',k=14,C=64,Y=Y,n=60)); tape=tape[:-2]+'111^0'
x0=tape.index(Y)+4*150+10-1
out=subprocess.run([BIN+'cross',tape,'C',str(x0),str(E),'60000000000'],capture_output=True,text=True).stdout.strip().split('\n')
R=[l.split()[3].split('|')[1] for l in out if l.startswith('X')]
print('entries seen',len(R),'' if len(R)==E else out[-1][:40])
def cz(x): return re.sub(r'(1001){5,}',lambda m:'[%d]'%(len(m.group(0))//4),x)
for e in range(1,min(13,len(R)+1)): print(e,cz(R[e-1]))
for Lp in range(4*H,4*H+120,2):
    for p in (1,3,9,27):
        for b2 in range(p):
            for b in range(-8,9):
                if all(2*((e+b2)//p)+b>=1 and R[e-1][Lp:Lp+len(urun(2*((e+b2)//p)+b))]==urun(2*((e+b2)//p)+b) and re.fullmatch(r'(1001)*1?0*',R[e-1][Lp+len(urun(2*((e+b2)//p)+b)):]) for e in range(40,len(R)+1)):
                    print('fit for entries 40 to %d: prefix of %d cells, then a run with 2*floor((e+%d)/%d)%+d hits'%(len(R),Lp,b2,p,b)); sys.exit()
print('no fit')
