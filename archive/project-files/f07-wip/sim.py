import sys
def parse(s):
    T={}
    for i,p in enumerate(s.split('_')):
        for b in (0,1):
            t=p[3*b:3*b+3]
            T[(i,b)]=None if t[0]=='-' else (int(t[0]), 1 if t[1]=='R' else -1, ord(t[2])-65)
    return T
def rl(cells):
    out=[];i=0
    s=''.join(map(str,cells))
    return s
def run(m,N,show):
    T=parse(m);tape={};pos=0;st=0;lo=hi=0;d=1
    for k in range(1,N+1):
        t=T[(st,tape.get(pos,0))]
        if t is None: print('HALT',k);return
        tape[pos]=t[0]
        nd=t[1]
        if nd!=d and show(k):
            s=''.join(str(tape.get(i,0)) for i in range(lo,pos))+'['+'ABCDEF'[st]+('>' if nd==1 else '<')+str(t[0])+']'+''.join(str(tape.get(i,0)) for i in range(pos+1,hi+1))
            print(k,s)
        d=nd
        pos+=t[1];st=t[2];lo=min(lo,pos);hi=max(hi,pos)
if __name__=='__main__':
    a=int(sys.argv[3]);b=int(sys.argv[4])
    run(sys.argv[1],int(sys.argv[2]),lambda k:a<=k<=b)
