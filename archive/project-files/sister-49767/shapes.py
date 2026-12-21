"""From a canonical shape, run the machine symbolically to the next canonical shape, branching on the counter digits
(5-cell words) the run reads in L and on the pairs it reads in R.  Canonical: state D on a header, the left being
L, then digit words, then a suffix in SUF, then 00."""
import sys, re, itertools, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import Config, run, TouchContext, NeedSplit, Halted, Ctx, Blank, Rep
from bbtools.machine import Machine
M=Machine.parse('1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB')
HD=["0110101","0110111"]
SUF=['1000','0000','']
def lit_prefix(t):
    o=[]
    for x in t:
        if isinstance(x,int): o.append(str(x))
        else: break
    return "".join(o)
def lit_suffix(t):
    o=[]
    for x in reversed(t):
        if isinstance(x,int): o.append(str(x))
        else: break
    return "".join(reversed(o))
def setsuf(S):
    global RX
    RX=re.compile(r'^((?:0000[01])*)('+'|'.join(sorted(S,key=len,reverse=True))+r')00$')
setsuf(SUF)
def canon(c,last):
    if c.state!=3 or str(c.steps)==last: return None
    hdr=lit_prefix(c.right)[:7]
    if hdr not in HD: return None
    if not isinstance(c.left[0],Ctx): 
        return None
    ll=lit_suffix(c.left)
    m=RX.match(ll)
    if not m: return None
    return (m.group(1), m.group(2), hdr, lit_prefix(c.right)[7:])
def go(left_digits, suf, hdr, vpref, depth=0, maxdepth=8, out=None):
    """left_digits: digit words between L and the suffix (top to bottom); vpref: pairs of V before R"""
    s=f"L {left_digits} {suf} 00 D> {hdr} {vpref} R"
    c=Config.parse(s)
    try:
        d=run(M,c,lambda x: canon(x,"0") is not None,rotate=True,max_moves=400000)
        out.append(((left_digits,vpref),('to',canon(d,"0"),str(d.steps))))
    except TouchContext as e:
        if depth>=maxdepth: out.append(((left_digits,vpref),('deep',str(e)))); return out
        if 'L' in str(e):
            for w in ("00000","00001"):
                go(w+left_digits, suf, hdr, vpref, depth+1, maxdepth, out)
            out.append(((left_digits,vpref),('top?',)))
        else:
            for p in ("01","11"):
                go(left_digits, suf, hdr, vpref+p, depth+1, maxdepth, out)
            out.append(((left_digits,vpref),('Vend?',)))
    except Halted:
        out.append(((left_digits,vpref),('HALT',)))
    except (NeedSplit,RuntimeError) as e:
        out.append(((left_digits,vpref),('open',type(e).__name__)))
    return out
if __name__=="__main__":
    suf, hdr, vp = sys.argv[2], sys.argv[3], (sys.argv[4] if len(sys.argv)>4 else "")
    for k,v in go("",suf,hdr,vp,maxdepth=int(sys.argv[5]) if len(sys.argv)>5 else 6, out=[]):
        if v[0]=='to':
            ld,s2,h2,vp2=v[1]
            print(f"digits[{' '.join(k[0][i:i+5] for i in range(0,len(k[0]),5))}] V[{k[1]}] -> L+[{ld}] {s2} {h2} V[{vp2}]  steps {v[2]}")
        else: print(f"digits[{k[0]}] V[{k[1]}] -> {v}")
