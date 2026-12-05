"""The tape end of 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- closes over finitely many words
(python3 tail_closure.py [carries]; writes ../data/tails.json, read by gen_tail.py).

Call a level (a, b) = (110)^a 11 (100)^b *big* if a + b - b % 2 >= 8, and the word 11 11 11 11 (100)^m (the levels
(0,0)^3 (0,m)) a big group if m >= 6.  Ticks and every left step of a carry keep big levels big (lean/Deep.lean), so
the levels behind the front are big from some point on, followed by a *tape end*: the bits from the first group that
is not big.  Seeds: the tape ends seen in a run of the carry model (carry.py) from the start.  Closure: for each tape
end t and each big crossed level next to it, (110)^(c+8) 11 t or (110)^(c+8) 11 100 t for symbolic c, run the machine
(bbtools.symtm) until the head comes back to the level's left end, and read off the signal, the finished big levels and
the new tape end.  Small c where a finished level would not be big are split off and run concretely.
"""
import os, sys, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../../tools/py"))
sys.path.insert(0, HERE)
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, Rep, Lin, Blank, Ctx
import frontmap as F, carry as C
M = Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
THR = 8


def seeds(n):
    """The tape ends in the first n carries of the carry model."""
    ls = F.level_state(F.START)
    E, tail = ls[3][1:], ls[4]
    out = []
    for _ in range(n):
        g, j = [], 0
        while j < len(E):
            w = C.width(E, j); g.append(E[j:j + w]); j += w
        def big(gr):
            if len(gr) == 4: return gr[3][1] >= 6
            a, b = gr[0]
            return a + b - b % 2 >= THR
        k = min([t for t in range(len(g)) if not big(g[t])], default=len(g))
        key = C.lbits([x for gr in g[k:] for x in gr], tail)
        if key not in out: out.append(key)
        E, tail = C.rulecarry(E, tail) or C.tmcarry(E, tail)
    return out


def ex(s):
    c=Config.parse(s); tr=[]
    try: run(M,c,lambda c:False,max_moves=500000,trace=tr,rotate=True)
    except TouchContext as e: return str(e),(tr[-1][2] if tr else c)
def items(right):
    out=[]
    for t in right:
        if isinstance(t,(Blank,Ctx)): break
        if isinstance(t,int): out.append(t)
        elif t.n.is_zero(): continue
        elif not t.n.c: out.extend(list(t.word)*t.n.k)
        else: out.append(('R',t.word,t.n))
    return out
def lit(it,i,w): return list(it[i:i+len(w)])==list(w)
def isrep(it,i,w): return i<len(it) and isinstance(it[i],tuple) and it[i][1]==w
def parse(state,right):
    """-> sig, list of (a,b,start_index_bits?) levels, remaining literal bits (the part after the last full parse)"""
    it=items(right); i=0
    if state=='C': sig=('C',None)
    else:
        head=tuple(it[0:2]); i=2; n=Lin(0)
        if lit(it,2,(1,0)) and isrep(it,4,(0,1,0)) and lit(it,5,(0,)):
            n=it[4][2]+1; i=6
        while True:
            if lit(it,i,(1,0,0)): n=n+1; i+=3
            elif isrep(it,i,(1,0,0)): n=n+it[i][2]; i+=1
            else: break
        sig=('Bv' if head==(1,0) else 'Bz' if head==(0,0) else '?', n)
    lv=[]
    while i<len(it):
        if lit(it,i,(1,1)) and isrep(it,i+2,(0,1,1)): it[i:i+3]=[('R',(1,1,0),it[i+2][2]),1,1]
        j0=i; a=Lin(0)
        while True:
            if isrep(it,i,(1,1,0)): a=a+it[i][2]; i+=1
            elif lit(it,i,(1,1)) and isrep(it,i+2,(0,1,1)): it[i:i+3]=[('R',(1,1,0),it[i+2][2]),1,1]
            elif lit(it,i,(1,1,0)) and not lit(it,i,(1,1,0,0)) and (i+3<len(it)): a=a+1; i+=3
            else: break
        if not lit(it,i,(1,1)): i=j0; break
        i+=2; b=Lin(0)
        while True:
            if lit(it,i,(1,0,0)): b=b+1; i+=3
            elif isrep(it,i,(1,0,0)): b=b+it[i][2]; i+=1
            else: break
        lv.append((a,b,j0))
    return sig,lv,it,i
def val(x): return x.k if not x.c else None
def bigl(a,b):
    if val(a) is None or val(b) is None: return True  # symbolic: a = c+k >= 6 assumed
    a,b=val(a),val(b); return a+b-b%2>=8
def bits(it,i): return ''.join(str(x) for x in it[i:]).rstrip('0')

def zform(name, cexpr):
    return (f"0 (001)^{cexpr} 0 0 1 0" if name=='Z0' else f"1 0 (010)^{cexpr} 0 1 0 0 1 0")

def classify(t,name,cspec):
    """cspec: ('sym',s) meaning c = c'+s (Z count c'+s+5), or ('lit',v)"""
    cexpr = f"c+{cspec[1]+5}" if cspec[0]=='sym' else str(cspec[1]+5)
    if cspec[0]=='sym': z = zform(name, cexpr)
    else: z = ('0 '+'0 0 1 '*(cspec[1]+5)+'0 0 1 0') if name=='Z0' else ('1 0 '+'0 1 0 '*(cspec[1]+5)+'0 1 0 0 1 0')
    r,c=ex(f"X {z} A> {' '.join(t)} 0^inf")
    sig,lv,it,iend=parse(STATES[c.state],c.right)
    # small symbolic levels: a = c+k with k<6 and b<=1 -> split
    for (a,b,s0) in lv:
        if a.c and val(b) is not None and val(b)<=1 and a.k < 8 and cspec[0]=='sym':
            need=8-a.k
            out=[]
            for v in range(cspec[1], cspec[1]+need): out+=classify(t,name,('lit',v))
            out+=classify(t,name,('sym',cspec[1]+need))
            return out
    cut=None; groups=[]; j=0
    while j<len(lv):
        a,b,s1=lv[j]
        if j+3<len(lv) and all(val(lv[j+q][0])==0 and val(lv[j+q][1])==0 for q in range(3)) and val(lv[j+3][0])==0 and val(lv[j+3][1]) is not None and val(lv[j+3][1])>=6:
            groups.append(('Q',lv[j+3][1])); j+=4; continue
        if not bigl(a,b): cut=s1; break
        groups.append((a,b)); j+=1
    if cut is None: cut=iend
    nt=bits(it,cut)
    if any(isinstance(x,tuple) for x in it[cut:]): nt='SYMBOLIC-TAIL'
    return [(cspec,sig,groups,nt,c.steps)]

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    S = seeds(n)
    print(len(S), 'seed tape ends', file=sys.stderr)
    k = 0; entries = []
    while k < len(S):
        t = S[k]; k += 1
        assert len(S) < 200, 'no closure'
        for name in ('Z0', 'Z1'):
            for cspec, sig, groups, nt, st in classify(t, name, ('sym', 2)):
                assert nt != 'SYMBOLIC-TAIL'
                if nt not in S: S.append(nt)
                entries.append(dict(i=S.index(t), b=int(name == 'Z1'), c=list(cspec), sig=sig[0],
                                    n=None if sig[1] is None else str(sig[1]),
                                    Fs=[[str(a), str(b)] for a, b in groups], j=S.index(nt), steps=str(st)))
    print(len(S), 'tape ends,', len(entries), 'runs', file=sys.stderr)
    json.dump(dict(tails=S, runs=entries), open(os.path.join(HERE, '../data/tails.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
