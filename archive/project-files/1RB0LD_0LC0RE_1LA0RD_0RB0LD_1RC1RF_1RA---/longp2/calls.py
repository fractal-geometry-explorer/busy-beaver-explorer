import re
from sim import T
m2={'00':'0','01':'1','10':'2','11':'3'}
def pairs(tape,lo,hi):  # cells lo..hi-1 , pairs aligned so that hi is pair boundary
    w=''.join(str(tape.get(q,0)) for q in range(lo,hi))
    return ''.join(m2[w[j:j+2]] for j in range(0,len(w),2))
def calls_at(left,right,b=-4,K=40):
    n=len(left); tape={i-n:int(c) for i,c in enumerate(left)}; tape[0]=0
    for i,c in enumerate(right[1:]): tape[i+1]=int(c)
    p=0;s='C';t=0; out=[]
    while True:
        if t>0 and p==0: return s,out
        r=tape.get(p,0); tr=T[(s,r)]
        if tr is None: return 'HALT',out
        q=p+tr[1]
        if p==b and q==b-1: out.append(['call',tr[2],pairs(tape,b-K,b)])
        tape[p]=tr[0]
        if p==b-1 and q==b: out[-1]+=[tr[2],pairs(tape,b-K,b)]
        p=q;s=tr[2];t+=1
if __name__=='__main__':
    L=open('p2lines.txt').read().split('\n')
    for i in range(0,len(L),2):
        m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',L[i])
        t,a,lo,left,right=m.groups()
        if left.endswith('001'): continue
        s,out=calls_at(left,right)
        print(t[:6],s)
        for c in out: print('   ',c[1],'->',c[3],' ',c[2].lstrip('0')[-30:],'=>',c[4].lstrip('0')[-30:])
