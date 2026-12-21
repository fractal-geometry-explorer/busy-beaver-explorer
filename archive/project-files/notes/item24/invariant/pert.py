import re,random,sys
from kp import expand
from model import tm
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
lines=[l for l in open(sys.argv[1])]
def runhalt(L,R,maxn):
    tape=dict(enumerate(map(int,L+R))); p=len(L); s='A'
    for n in range(maxn):
        tr=tm[(s,tape.get(p,0))]
        if tr is None: return n
        w,d,ns=tr; tape[p]=w; p+=d; s=ns
    return None
kinds={'left':0,'right':0}; halts=[]
for trial in range(int(sys.argv[3])):
    l=random.choice(lines); a,b=l.split(': ',1); L,R=b.rstrip('\n').split('|')
    side=random.choice(['left','right'])
    s= L if side=='left' else R
    toks=list(re.finditer(r'a(\d+)',s))
    if not toks: continue
    t=random.choice(toks); k=int(t.group(1)); nk=max(1,k+random.choice([-2,-1,1,2]))
    s2=s[:t.start()]+'a%d'%nk+s[t.end():]
    L2,R2=(s2,R) if side=='left' else (L,s2)
    h=runhalt(expand(L2),expand(R2),2*10**6)
    if h is not None: halts.append((side,k,nk,L.strip()[:80],R.strip()[:80],h))
print(len(halts))
for x in halts[:15]: print(x)
