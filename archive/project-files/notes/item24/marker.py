import sys
from sim import tm
def run(n,a,b):
    tape={};p=0;s='A';lo=hi=0
    for i in range(n):
        r=tape.get(p,0);tr=tm[(s,r)]
        if tr is None: print("HALT",i);return
        w,d,ns=tr
        if s=='B' and r==0 and tape.get(p-1,0)==1 and tape.get(p-2,0)==0 and (tape.get(p+1,0)==1 or p==hi) and i>=a:
            left=''.join(str(tape.get(x,0)) for x in range(lo,p-1))
            x=0
            while left.endswith('10'): left=left[:-2]; x+=1
            right=''.join(str(tape.get(x,0)) for x in range(p+1,hi+1))
            print('%9d %5d x=%4d |%s| R=%s'%(i,p,x,left,right if len(right)<60 else right[:30]+'...'+right[-20:]))
        tape[p]=w
        p+=d;s=ns;lo=min(lo,p);hi=max(hi,p)
        if i>b: return
run(10**9,int(sys.argv[1]),int(sys.argv[2]))
