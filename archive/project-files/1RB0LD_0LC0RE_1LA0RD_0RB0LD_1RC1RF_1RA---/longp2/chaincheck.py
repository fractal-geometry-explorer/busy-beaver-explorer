import re,sys,sim
from parse_units import parse
from collections import Counter
W={0:('1000','1010'),1:('0100','0101'),2:('0010','1010'),3:('0001','0101')}
def enc_unit(u):
    kind,b3,b2,b1,b0=u
    s=''
    if kind=='F':
        s+=''.join(W[3][int(x)] for x in b3)
        l2='1010'+''.join(W[2][int(x)] for x in b2); s+=l2[:-1]+'1'
    s+=''.join(W[1][int(x)] for x in b1)+'0110'+''.join(W[0][int(x)] for x in b0)+'1101'
    return s
def add_chain(units):
    # units: list right-to-left; levels order within unit: b0,b1,b2,b3
    units=[list(u) for u in units]; add=3; depth=0
    for u in units:
        for idx in (4,3,2,1):
            if u[0]=='H' and idx<3: continue
            b=u[idx]; k=len(b); v=int(b,2) if b else 0
            tot=v+add
            nb=bin(tot%(2**k))[2:].zfill(k) if k else ''
            u[idx]=nb; w=tot>>k if k else add  # empty level passes 'add' wraps? treat as wraps=add/3*... 
            if k==0: w=add
            depth+=1
            if w==0: return units,depth
            add=3*w
    return None,depth
C=Counter()
L=[l for l in open(sys.argv[1]).read().split('\n') if l.startswith('P2 ')]
for l in L:
    m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',l)
    t,a,lo,left,right=m.groups()
    if left.endswith('001'): continue
    units,rest=parse(left)
    s,st,mn,tape=sim.excursion(left,right)
    n=len(left); after=''.join(str(tape.get(q,0)) for q in range(-n,0))
    nu,depth=add_chain(units)
    if nu is None: C[('runs off',s)]+=1; continue
    pred=rest+''.join(enc_unit(u) for u in reversed(nu))
    ok = pred==after
    C[(ok,s,depth)]+=1
    if not ok: print('MISMATCH %.1e depth %d'%(int(t),depth))
print(C)

def show(tsel):
    for l in L:
        m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',l)
        t,a,lo,left,right=m.groups()
        if not t.startswith(tsel) or left.endswith('001'): continue
        units,rest=parse(left)
        s,st,mn,tape=sim.excursion(left,right)
        n=len(left); after=''.join(str(tape.get(q,0)) for q in range(-n,0))
        nu,depth=add_chain(units)
        pred=rest+''.join(enc_unit(u) for u in reversed(nu))
        print(units); print(nu)
        print('B',left[-120:]); print('A',after[-120:]); print('P',pred[-120:])
if len(sys.argv)>2: show(sys.argv[2])
