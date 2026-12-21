exec(open('rules.py').read().split("for name in sys.argv")[0])
import random
def trace(tmname, Y, steps=400, l=None):
    T=parse({'T3':T3,'T4':T4,'G1':G1,'G2':G2}[tmname])
    l = l if l is not None else ''.join(random.choice('01') for _ in range(20))
    tape=list(l+'101'+'01'+Y+'0'*30); pos=len(l)+2; q='E'; out=[]
    base=len(l)
    for s in range(steps):
        sym=int(tape[pos])
        # report when head reaches into l region (pos<base) first time
        if pos<base:
            out.append((s,q,'l..'+l[-6:]+' | head at l[%d]'%(pos-base), ''.join(tape[base:base+len(Y)+12])))
            break
        tr=T[(q,sym)]
        if tr is None: out.append((s,'HALT')); break
        tape[pos]=str(tr[0]); pos+=tr[1]; q=tr[2]
    return out
for Y in ['111111','1100','111100','11001011','1110010']:
  for tm in ['T3','T4','G1','G2']:
    print(Y,tm,trace(tm,Y))
