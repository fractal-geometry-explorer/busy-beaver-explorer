exec(open('rules.py').read().split("for name in sys.argv")[0])
import sys
T=parse(T3)
def show(tape,pos,q,lo,hi):
    return ''.join(('['+q+c+']') if i==pos else c for i,c in enumerate(tape[lo:hi],lo))
for k in ['collision','finishP','defect0','collide']:
  for n,m,b in [(0,0,0),(1,1,1),(2,2,2)]:
    c0,c1=rules[k](n,m,b)
    L,q,R,o=norm(c0); pad=12
    tape=list('x'*pad+L+R+'y'*pad); pos=pad+len(L)-o
    for s in range(10000):
        sym=int(tape[pos]) if tape[pos] in '01' else 0
        if q=='E' and sym==1:
            print(k,(n,m,b),'at E1:',show(tape,pos,q,0,len(tape))); break
        tr=T[(q,sym)]; tape[pos]=str(tr[0]); pos+=tr[1]; q=tr[2]
