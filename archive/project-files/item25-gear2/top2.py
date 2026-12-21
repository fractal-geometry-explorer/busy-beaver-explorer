import sys
from tm import T
def W(tape,p):
    hi=max(tape)
    return ''.join(str(tape.get(i,0)) for i in range(p,hi+1)).rstrip('0')
def tops(steps):
    tape={};pos=0;s='A';stack=[];res=[]
    cur=None
    for t in range(steps):
        while stack and pos<=stack[-1]-3:
            q=stack.pop()
            if not stack:
                res.append(('ret',t,q,s,W(tape,q-2)))
        if s=='F' and tape.get(pos-1,0)==1 and tape.get(pos-2,0)==0:
            if not stack:
                res.append(('call',t,pos,s,W(tape,pos-2)))
            stack.append(pos)
        b=tape.get(pos,0); tr=T[(s,b)]
        if tr is None: print('halt',t); return res
        tape[pos]=tr[0]; pos+=tr[1]; s=tr[2]
    return res
for r in tops(int(sys.argv[1])): print(*r)
