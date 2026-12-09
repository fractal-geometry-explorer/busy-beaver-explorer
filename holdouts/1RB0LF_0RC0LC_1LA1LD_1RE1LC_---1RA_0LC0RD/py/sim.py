# simple simulator for exploration
import sys
T={('A',0):(1,1,'B'),('A',1):(0,-1,'F'),('B',0):(0,1,'C'),('B',1):(0,-1,'C'),('C',0):(1,-1,'A'),('C',1):(1,-1,'D'),
   ('D',0):(1,1,'E'),('D',1):(1,-1,'C'),('E',1):(1,1,'A'),('F',0):(0,-1,'C'),('F',1):(0,1,'D')}
def run(N, cb=None):
    tape={}; p=0; s='A'; t=0; lo=hi=0
    while t<N:
        b=tape.get(p,0)
        if (s,b) not in T: return ('halt',t)
        w,d,ns=T[(s,b)]; tape[p]=w; p+=d; s=ns; t+=1
        if p<lo: lo=p; cb and cb('L',t,tape,p,s,lo,hi)
        if p>hi: hi=p; cb and cb('R',t,tape,p,s,lo,hi)
    return tape,p,s
def show(tape,lo,hi,p,s):
    out=''
    for i in range(lo,hi+1):
        if i==p: out+='['+s+']'
        out+=str(tape.get(i,0))
    return out
if __name__=='__main__':
    def cb(side,t,tape,p,s,lo,hi):
        print(side,t,p, show(tape,lo,hi,p,s))
    run(int(sys.argv[1]),cb)
