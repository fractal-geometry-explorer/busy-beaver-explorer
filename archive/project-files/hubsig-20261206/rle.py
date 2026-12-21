import sys
from tapes import parse
def run(tm,n,mir=False):
    T=parse(tm); tape={}; p=0; s=0
    for t in range(n):
        tr=T[(s,tape.get(p,0))]
        if tr is None: break
        tape[p]=tr[0]; p+=tr[1]*(-1 if mir else 1); s=tr[2]
    lo=min(tape); hi=max(tape)
    st=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
    import re
    out=[]; 
    for m in re.finditer(r'(1111110)+|1+|0+',st):
        g=m.group(0)
        if g.startswith('1111110') and len(g)>=14: out.append('w^%d'%(len(g)//7))
        elif g[0]=='1': out.append('1^%d'%len(g) if len(g)>1 else '1')
        else: out.append('0^%d'%len(g) if len(g)>1 else '0')
    return ' '.join(out), 'ABCDEF'[s], p-lo
for a in sys.argv[2:]:
    tm,mir=a.split(':'); print(tm[:12], run(tm,int(sys.argv[1]),mir=='1'))
