import sys,re
sys.path.insert(0,'/home/user/work')
from sim3 import parse
from bits import enc
from turns import comp
M2="1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
def marks(bl, show=True):
    T=parse(M2); w=enc(bl); tape={i:1 for i,c in enumerate(w) if c=='1'}; h=0;q='E';n=0;mx=-1
    out=[]
    hi0=len(w)
    while n<10**7:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: out.append((n,'HALT')); break
        wr,d,q2=t
        if wr: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1; q=q2
        if h>mx:
            mx=h
            st=''.join(str(tape.get(i,0)) for i in range(0,h))
            rest=''.join(str(tape.get(i,0)) for i in range(h,max(max(tape),hi0)+1))
            if q in 'DB' and (st.endswith('0110101') or st.endswith('0110101011')):
                out.append((n,comp(st)+' '+q+'> '+comp(rest)))
        if h>max(max(tape),hi0): out.append((n,'R: '+comp(''.join(str(tape.get(i,0)) for i in range(0,h)))+' '+q+'>')); break
    return out
if __name__=='__main__':
    for n,s in marks(list(map(int,sys.argv[1:]))): print(n,s)
