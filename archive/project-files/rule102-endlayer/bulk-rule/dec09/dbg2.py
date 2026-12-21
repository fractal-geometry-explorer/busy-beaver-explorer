import sys,os
os.environ['KE']='4'
sys.argv=['x','0']
from sea2 import Sea, fmt, S
from absint import END
sea=Sea(0)
def F(w): return ' '.join(map(fmt,w))
def P(s):
    out=[]
    for x in s.split():
        if x=='S': out.append(S); continue
        if x.endswith('$'): m=x[:-1]; out.append((int(m) if m.isdigit() else m, END)); continue
        if '_' in x: a,b=x.split('_'); out.append((int(a) if a.isdigit() else a,int(b))); continue
        out.append((int(x) if x.isdigit() else x,3))
    return tuple(out)
for w in sys.argv[1:] if False else ['S 3_2 1 3_0 1$','3_2 S 3_2 1 3_0 1$']:
    t=P(w); sea.G(t); sea.solve()
    print('G(',w,') =')
    for g in sorted(sea.memo[t],key=F): print('   ',F(g))
