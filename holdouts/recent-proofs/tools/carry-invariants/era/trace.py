import sys
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))
from wordchain import tape_left,tape_right
def run(M,n,nw,words,show=40,limit=10**6):
    T={}
    for s,row in enumerate(M.split('_')):
        for b in (0,1):
            t=row[3*b:3*b+3]
            if t[2]!='-': T[(s,b)]=(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    L=tape_left(n,nw); R=tape_right(words); tape={}
    for i,c in enumerate(L): tape[i-len(L)]=int(c)
    for i,c in enumerate(R): tape[i]=int(c)
    p=0;s=0;hist=[]
    for k in range(limit):
        b=tape.get(p,0)
        lo=-len(L)-2; hi=max(len(R),max(tape))+2
        hist.append((k,'ABCDEF'[s],p,''.join(str(tape.get(i,0)) for i in range(lo,hi))))
        if (s,b) not in T: break
        w,d,ns=T[(s,b)]; tape[p]=w; p+=d; s=ns
    return hist,len(L)+2
if __name__=='__main__':
    M=sys.argv[1]; n,nw=int(sys.argv[2]),int(sys.argv[3]); words=eval(sys.argv[4])
    h,off=run(M,n,nw,words)
    for k,s,p,t in h[-int(sys.argv[5]):]:
        print('%5d %s '%(k,s)+t[:p+off]+'['+t[p+off]+']'+t[p+off+1:])
