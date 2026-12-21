import sys, random
sys.path.insert(0,'.')
import vxrec as vx
from wparse import wparse
from multiep import op
TOK={'D':'1100','o':'0110','i':'0010'}
TARGET=int(sys.argv[4]) if len(sys.argv)>4 else 17
def gen(L):
    # random walk: digits +1, D -1, prefix excess <= TARGET-1, final == TARGET, length >= TARGET
    while True:
        s=[]; e=0
        for k in range(L):
            rem=L-k
            # must be able to reach TARGET at end: need e + (#digits - #D in rest) == TARGET
            choices=[]
            if e+1<=TARGET-1 or (k==L-1 and e+1==TARGET): choices.append('d')
            if e-1+ (rem-1) >= TARGET: choices.append('D')
            if not choices: break
            c=random.choice(choices) if len(choices)>1 else choices[0]
            if c=='d': s.append(random.choice('oi')); e+=1
            else: s.append('D'); e-=1
        if len(s)==L and e==TARGET: return ''.join(s)
def inv(s):
    e=0
    for k,c in enumerate(s):
        e+= -1 if c=='D' else 1
        if k<len(s)-1 and e>=TARGET: return False
    return e==TARGET
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); E=int(sys.argv[3])
st={'ok':0,'halt':0,'impure':0,'inv_broken':0}; ex=[]
for t in range(N):
    L=random.choice(range(TARGET, TARGET+80, 2)) if TARGET%2==0 else random.choice(range(TARGET,TARGET+80,2))
    toks=gen(L); b=''.join(TOK[c] for c in toks)
    try:
        for e in range(E):
            b=op(b); p=wparse(b)
            if p is None or any(c[0] in '[<' for c in p): st['impure']+=1; ex.append(('impure',toks,e)); break
            if not inv(''.join(p)): st['inv_broken']+=1; ex.append(('inv',toks,e,''.join(p)[-40:])); break
        else: st['ok']+=1
    except vx.Halt as h: st['halt']+=1; ex.append(('halt',toks,str(h)))
    except AssertionError as a: st['halt']+=1; ex.append(('assert',toks,str(a)))
print(st)
for e in ex[:6]: print(e)
