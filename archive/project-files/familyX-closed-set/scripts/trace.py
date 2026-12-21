import sys,pickle
from fix import Lang, run
K,grams=pickle.load(open(sys.argv[1],'rb'))
L=Lang(K,grams); L.ignore_empty=True; res=run(L,'0011100')
print(res[0],res[1],res[3][:60] if res[0]=='BAD' else '')
q=res[2]
def W(q): return L.wit.get(q, L.rep.get(q,'?'))
seen=set()
def show(q,d=0):
    if d>14 or q in seen: return
    seen.add(q)
    y=L.why.get(q)
    print('  '*d+ (y[0] if y else 'None'), '|', W(q)[:70])
    if y:
        for z in y[1:]:
            if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): show(z,d+1)
show(q)
