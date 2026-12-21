import sys
from rsl import parse_tm
tm=sys.argv[1]; t0=int(sys.argv[2]); t1=int(sys.argv[3]); mirror=len(sys.argv)>4 and sys.argv[4]=='m'
T=parse_tm(tm,mirror)
tape={}; pos=0; S=0
def toks(p,n=7):
    hi=max([k for k,v in tape.items() if v]+[p])
    out=[];d=0;i=p
    while i<=hi+1 and len(out)<n:
        if tape.get(i,0): d+=1
        else: out.append(d); d=0
        i+=1
    return ' '.join(map(str,out))
def left(p,n=14): return ''.join(str(tape.get(i,0)) for i in range(p-n,p))
stack=[]  # open excursions (boundary p, start step, S, descr)
for step in range(t1):
    w,d,S2=T[(S,tape.get(pos,0))]
    tape[pos]=w; np_=pos+d
    if step>=t0:
        if d>0:
            # crossing boundary np_ rightwards
            stack.append((np_,step,S2,left(np_),toks(np_)))
        else:
            # crossing boundary pos leftwards: closes excursions with boundary == pos
            while stack and stack[-1][0]==pos:
                b,s0,Sin,l,tk=stack.pop()
                if step-s0>=int(sys.argv[5]) if len(sys.argv)>5 else 40:
                    print('%s%7d +%-6d %s %s> %-22s => <%s %s'%('  '*min(len(stack),30),s0,step-s0,l,chr(65+Sin),tk,chr(65+S2),toks(pos)))
    pos=np_; S=S2
