"""Find closed letter systems for recursive half-tape visits.
A letter is a word of length l. Rule: V(c X) = c' V^k(X) found by visit() (calls only on the opaque rest X).
A letter system Sigma (for fixed F,B,side,l) is a set of letters, containing the blank letter 0^l, closed under c -> c'.
Within Sigma, V^a on a word is computed with one integer carry (the #152-#155 'paint/lastA' map)."""
import sys, itertools, json
from visit_screen import parse, visit
def systems(tm, lens=(2,3,4,5,6)):
    T=parse(tm); out=[]
    for F,B,inw in itertools.product(range(6),range(6),(1,-1)):
        for l in lens:
            z=(0,)*l
            # follow orbit of blank letter, and collect all letters with rules
            rules={}
            for w in itertools.product((0,1),repeat=l):
                r=visit(T,w,F,B,inw,limit=2000)
                if r: rules[w]=r
            if z not in rules: continue
            # closure from z
            S={z}; stack=[z]; ok=True
            while stack:
                c=stack.pop(); c2,k=rules[c]
                if c2 not in rules: ok=False; break
                if c2 not in S: S.add(c2); stack.append(c2)
            if not ok: continue
            # extend with letters of k>=2 whose orbit is closed (pumping letters like D)
            pumps=[]
            for c,(c2,k) in rules.items():
                if c in S: continue
                orb=[c]; good=True
                while True:
                    d2,kk=rules[orb[-1]]
                    if d2 in S or d2 in orb: break
                    if d2 not in rules: good=False; break
                    orb.append(d2)
                if good and any(rules[x][1]>=2 for x in orb): pumps.append(orb)
            ks=[rules[c][1] for c in S]
            if max(ks)>=1:
                out.append(dict(F='ABCDEF'[F],B='ABCDEF'[B],side='R' if inw==1 else 'L',l=l,
                    base={''.join(map(str,c)):(''.join(map(str,rules[c][0])),rules[c][1]) for c in S},
                    pumps=[[(''.join(map(str,x)),''.join(map(str,rules[x][0])),rules[x][1]) for x in o] for o in pumps][:6]))
                break
    return out
if __name__=='__main__':
    for tm in sys.argv[1:] or sys.stdin.read().split():
        for s in systems(tm): print(json.dumps(dict(tm=tm,**s)))
