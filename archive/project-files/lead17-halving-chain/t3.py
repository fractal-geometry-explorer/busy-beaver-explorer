from g import *
import sys
from tok import parse_right
def tok(r): return ''.join(Dw(int(t[1:])) if t[0]=='D' else t for t in r.split())
def ts(r):
    toks=parse_right(r.rstrip('0'))
    out=[]
    for k,v in toks:
        out.append(f'D{v}' if k=='D' else v)
    # compress repeats of pairs
    return ' '.join(out)
r=tok(sys.argv[1]); K=int(sys.argv[2]); every=int(sys.argv[3]) if len(sys.argv)>3 else 1
tot=0
for i in range(K):
    q,s,n,h=call(r,maxsteps=10**9)
    tot+=n
    if h: print('HALT at call',i+1); break
    if q=='B' and s[0]=='1': r=s[1:]; tag='L'
    elif q=='C' and s[:3]=='100': r=s[3:]; tag='J'
    else: print('??',q,s[:40]); break
    if (i+1)%every==0 or tag=='J': print(i+1,tag,n,ts(r))
