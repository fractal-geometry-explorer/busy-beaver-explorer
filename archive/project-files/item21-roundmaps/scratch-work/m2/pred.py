import sys,re
sys.path.insert(0,'/home/user/work')
from sim3 import parse
from bits import enc
from turns import comp
T=parse("1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA")
def run(bl, preds, maxn=10**6):
    w=enc(bl); tape=[0]*20+[int(c) for c in w]+[0]*400; h=20;q='E';n=0
    while n<maxn:
        lo=next(i for i,v in enumerate(tape) if v); hi=max(i for i,v in enumerate(tape) if v)
        for name,p in preds:
            if p(tape,h,q,lo,hi):
                print(n,name, comp(''.join(map(str,tape[lo:h])))+' '+q+'> '+comp(''.join(map(str,tape[h:hi+1]))))
        s=tape[h]; t=T[(q,s)]
        if t is None: print('HALT');return
        wr,d,q2=t; tape[h]=wr; h+=d; n+=1; q=q2
        if q=='E' and h<lo: print(n,'END'); return
def endsw(tape,h,s): return ''.join(map(str,tape[h-len(s):h]))==s
P=[('M',lambda t,h,q,lo,hi: q=='D' and endsw(t,h,'0110101')),
   ('B',lambda t,h,q,lo,hi: q=='B' and endsw(t,h,'0110101011')),
   ('R',lambda t,h,q,lo,hi: h>hi and q!='E')]
if __name__=='__main__':
    run(list(map(int,sys.argv[1:])),P)
