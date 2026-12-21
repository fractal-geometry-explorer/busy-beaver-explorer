import sim, itertools,sys,re
D0={'0':'0100','1':'0101'}; L0={'0':'1000','1':'1010'}
def parse(s):
    m=re.fullmatch(r'0*1((?:0100|0101)*)0110((?:1000|1010)*)(\d*)',s)
    if not m: return None
    H=''.join('0' if m.group(1)[j:j+4]=='0100' else '1' for j in range(0,len(m.group(1)),4))
    low=''.join('0' if m.group(2)[j:j+4]=='1000' else '1' for j in range(0,len(m.group(2)),4))
    return H,low,m.group(3)
m=int(sys.argv[1]); v=int(sys.argv[2])
for h in range(0,5):
  for H in itertools.product('01',repeat=h):
    H=''.join(H)
    low=bin(v)[2:].zfill(m) if m>0 else ''
    left='1'+''.join(D0[x] for x in H)+'0110'+''.join(L0[x] for x in low)+'1101'
    s,t,mn,tape=sim.excursion(left,'111',maxsteps=10**6)
    n=len(left)
    after=''.join(str(tape.get(q,0)) for q in range(-n-8,0))
    p=parse(after)
    Hv=int(H,2) if H else 0
    if p: print('%-5s'%(H or '-'), low or '-', s, t, ' ->', p[0] or '-', p[1] or '-', p[2], '  H+%d'%((int(p[0],2) if p[0] else 0)-Hv), 'len',len(p[0])-len(H))
    else: print('%-5s'%(H or '-'), low or '-', s, t, ' -> ??', after.lstrip('0'))
