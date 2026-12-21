import sys
from symg import parse
ref=[l.split()[1] for l in open(sys.argv[3])]
tm=parse(sys.argv[1]); N=int(sys.argv[2])
tape={}; pos=0; st=0; lo=hi=0; n=0; seen=[]
while n<N:
    c=tape.get(pos,0)
    if pos<lo and st==4:
        s=''.join(str(tape.get(i,0)) for i in range(pos,hi+1)).rstrip('0')
        seen.append(s)
    lo=min(lo,pos); hi=max(hi,pos)
    t=tm[(st,c)]
    if t is None: print('HALT'); break
    tape[pos]=t[0]; pos+=1 if t[1]=='R' else -1; st=t[2]; n+=1
m=0
for i,s in enumerate(seen):
    hit=[k+1 for k,r in enumerate(ref) if '000'+r==s]
    print(i,len(s),hit,s[:16],[ (k+1,s.find(r)) for k,r in enumerate(ref) if r in s and len(r)>20])
