import pickle, sys
from fit import *
def lit_runs(bits):
    rs=[]
    for b in bits:
        k='O' if b else 'Z'
        if rs and rs[-1][0]==k: rs[-1][1]+=1
        else: rs.append([k,1])
    return canon([tuple(r) for r in rs])
def fmt_runs(rs):
    out=[]
    for k,n in rs:
        w={'Z':'0','O':'1','T':'10'}[k]
        out.append(w if n==1 and k!='T' else (f"({w})^{n}" if k=='T' else f"{w}^{n}"))
    return ' '.join(out)
def fmt_side(toks):
    out=[]; bits=[]
    for t in toks:
        if isinstance(t,int): bits.append(t); continue
        if bits: out.append(fmt_runs(lit_runs(bits))); bits=[]
        if isinstance(t,Rep):
            w=''.join(map(str,t.word)); out.append(f"({w})^({t.n})" if len(w)>1 else f"{w}^({t.n})")
        elif isinstance(t,Blank): out.append('0^inf')
        else: out.append(t.name)
    if bits: out.append(fmt_runs(lit_runs(bits)))
    return ' '.join(o for o in out if o)
def fmt_cfg(c):
    st='ABCDEF'[c.state]
    return f"{fmt_side(c.left)}  {st}>  {fmt_side(c.right)}"
if __name__=='__main__':
    tab=pickle.load(open(sys.argv[1],'rb'))
    for c in sorted(tab.cases,key=lambda c:c.first):
        print(f"#{c.id:3d} hits {c.hits:8d} first {c.first:>22d} steps {c.fin.steps}")
        print("     ", fmt_cfg(c.start)); print("  -> ", fmt_cfg(c.fin))
