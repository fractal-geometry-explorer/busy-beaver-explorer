import sys,random,inspect,textwrap,collections; SAVE=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/w2.py').read().split('random.seed(int(MYA[1]))')[0])
import vx
src=textwrap.dedent(inspect.getsource(VX.V)); head='    while n > 0:\n'; k=src.index(head)+len(head)
src=src[:k]+'        if self.tr is not None and i%4==0: self.tr[i//4]=max(self.tr.get(i//4,0),n)\n'+src[k:]
ns=dict(vars(vx)); exec(src,ns)
class TV(VX): V=ns['V']; tr=None
def run(F,I):
    X=P+''.join(T[c] for c in ''.join(F)+I)
    y=TV(M1); y.t=[int(c) for c in X]; y.V(0,2047); y.t=y.t[1:]; y.tr={}; y.V(0,253954)
    new=toks(''.join(map(str,y.t)))
    return new,y.tr
MYA=SAVE; random.seed(int(MYA[1])); tab=collections.Counter()
for _ in range(int(MYA[2])):
    F=None
    while F is None: F=gen(random.randint(15,120),random.choice([0.45,0.5,0.55]))
    I=random.choice(['baabbbbbbbbbbabbb','aaabbbbbbbbbbabbb'])
    old=Pt+F+list(I); new,tr=run(F,I)
    for k in range(40,40+len(F)):
        if old[k]=='D': continue
        n=tr.get(k,0); c=(n%4, old[k-1], old[k+1])
        tab[(old[k],c,'conv' if new[k]=='D' else 'stay')]+=1
for k,v in sorted(tab.items()): print(k,v)
