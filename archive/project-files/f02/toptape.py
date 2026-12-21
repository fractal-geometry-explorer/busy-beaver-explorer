import sys
from symg import parse
tm=parse(sys.argv[1]); N=int(sys.argv[2])
tape={}; pos=0; st=0; lo=hi=0; n=0; shown=0
lastmin=1
while n<N:
    c=tape.get(pos,0)
    if pos<lo or (st==0 and pos<=lo+int(sys.argv[3])):
        print(n,'ABCDEF'[st],pos-lo if pos>=lo else -1,''.join(str(tape.get(i,0)) for i in range(min(lo,pos),hi+1))[:150]); shown+=1
    lo=min(lo,pos); hi=max(hi,pos)
    t=tm[(st,c)]
    if t is None: print('HALT'); break
    tape[pos]=t[0]; pos+=1 if t[1]=='R' else -1; st=t[2]; n+=1
