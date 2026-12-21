exec(open('rules.py').read().split("for name in sys.argv")[0])
import sys
def chk(tm,c0,maxs=100000):
    L,q,R,o=norm(c0); pad=300
    tape=['?']*pad+list(L+R)+['?']*pad; pos=pad+len(L)-o
    bad=[]
    for s in range(maxs):
        c=tape[pos]
        if c=='?': return bad,s
        sym=int(c)
        if q=='D' and sym==0 and tape[pos-1]!='0': bad.append((s,tape[pos-1]))
        tr=tm[(q,sym)]
        tape[pos]=str(tr[0]); pos+=tr[1]; q=tr[2]
    return bad,'max'
for name in sys.argv[1:]:
    tm=parse({'T3':T3,'T4':T4,'G1':G1,'G2':G2}[name])
    for k,f in rules.items():
        res=[]
        for n in range(5):
            for m in range(3):
                for b in range(3):
                    c0,c1=f(n,m,b); bad,s=chk(tm,c0)
                    if bad: res.append(((n,m,b),bad[:2]))
        if res: print(name,k,res[:3])
