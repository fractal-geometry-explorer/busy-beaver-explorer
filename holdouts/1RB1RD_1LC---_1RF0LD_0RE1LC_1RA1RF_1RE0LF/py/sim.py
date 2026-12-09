import sys
T={('A',0):(1,1,'B'),('A',1):(1,1,'D'),('B',0):(1,-1,'C'),('C',0):(1,1,'F'),('C',1):(0,-1,'D'),
('D',0):(0,1,'E'),('D',1):(1,-1,'C'),('E',0):(1,1,'A'),('E',1):(1,1,'F'),('F',0):(1,1,'E'),('F',1):(0,-1,'F')}
def run(n):
    tape={};p=0;s='A'
    lo=hi=0
    for t in range(n):
        b=tape.get(p,0)
        if (s,b) not in T: print('halt',t);return
        w,d,ns=T[(s,b)]
        tape[p]=w;p+=d;s=ns
        yield t+1,tape,p,s
def show(tape,p,s,lo,hi):
    out=''
    for i in range(lo,hi+1):
        if i==p: out+='['+s+']'
        out+=str(tape.get(i,0))
    return out
if __name__=="__main__":
  lo=hi=0
  for t,tape,p,s in run(int(sys.argv[1])):
      if p<lo or p>hi:
          lo=min(lo,p);hi=max(hi,p)
          print(t,show(tape,p,s,lo,hi))
  