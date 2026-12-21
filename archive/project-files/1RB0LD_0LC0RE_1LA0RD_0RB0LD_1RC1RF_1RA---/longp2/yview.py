import re,sim
L=open('p2lines.txt').read().split('\n')
def g4(w):
    out=[]
    while w: out.append(w[-4:]); w=w[:-4]
    return ' '.join(reversed(out))
for i in range(0,len(L),2):
    m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',L[i])
    t,a,lo,left,right=m.groups()
    if left.endswith('001'): continue
    U=left[:-4]
    mm=re.search(r'0110((?:1000|1010)*)$',U)
    low=mm.group(1); pre=U[:mm.start()]
    hh=re.search(r'((?:0100|0101)*)$',pre); Hs=hh.group(1); Y=pre[:hh.start()]
    lb=''.join('0' if low[j:j+4]=='1000' else '1' for j in range(0,len(low),4)); hb=''.join('0' if Hs[j:j+4]=='0100' else '1' for j in range(0,len(Hs),4))
    mlen=len(lb); v=int(lb,2) if lb else 0; k=len(hb); hv=int(hb,2) if hb else 0
    ov = 3 if mlen==0 else (v+3)>>mlen
    if ov==0 or hv+3*ov<2**k: continue
    s,st,mn,tape=sim.excursion(left,right)
    n=len(left); after=''.join(str(tape.get(q,0)) for q in range(-n,0))
    K=len(Hs)+len(low)+8
    print('%-4s %-3s %-3s st=%-6d'%(lb or '-',hb or '-',ov,st))
    print('   Y  ', g4(Y[-56:]), '|', Hs, '0110', low, '1101')
    print('   Y\' ', g4(after[:-K][-56:]), '|', after[-K:])
