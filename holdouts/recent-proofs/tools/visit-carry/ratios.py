"""For every machine, (F,B,side,l): letters whose visit orbit c -> c' -> ... stays among letters with rules
V(c X) = c' V^k(X) and ends in a cycle. Cycle ratio = sum k / cycle length = calls passed on per visit received.
Ratio > 1 means the letter amplifies (like D, ratio 2); < 1 means a digit (binary: 1/2)."""
import sys, itertools, json
from fractions import Fraction
from visit_screen import parse, visit
def analyse(tm, lens=(2,3,4,5,6)):
    T=parse(tm); out=[]
    for F,B,inw in itertools.product(range(6),range(6),(1,-1)):
        for l in lens:
            rules={}
            for w in itertools.product((0,1),repeat=l):
                r=visit(T,w,F,B,inw,limit=2000)
                if r: rules[w]=r
            amp=[];dig=[]
            for c in rules:
                seen=[];x=c
                while x in rules and x not in seen: seen.append(x); x=rules[x][0]
                if x not in rules: continue
                cyc=seen[seen.index(x):]
                ratio=Fraction(sum(rules[y][1] for y in cyc),len(cyc))
                if ratio>1: amp.append((''.join(map(str,c)),str(ratio),len(cyc)))
                elif 0<ratio<1: dig.append((''.join(map(str,c)),str(ratio),len(cyc)))
            if amp and dig:
                out.append(dict(F='ABCDEF'[F],B='ABCDEF'[B],side='R' if inw==1 else 'L',l=l,amp=amp[:5],dig=dig[:5],blank=((0,)*l in rules)))
                break
    return out
if __name__=='__main__':
    for tm in sys.stdin.read().split():
        for s in analyse(tm): print(json.dumps(dict(tm=tm,**s)))
