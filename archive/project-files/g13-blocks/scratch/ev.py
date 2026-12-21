import sys,re
from rnd import T
def comp(s):
    s=re.sub(r'1{4,}',lambda m:'[%d]'%len(m.group()),s)
    s=re.sub(r'(?:10){3,}',lambda m:'(10)^%d '%(len(m.group())//2),s)
    return s
def run(m,init,maxn=10**7):
    t=T[m]; tape={i+1:int(c) for i,c in enumerate(init)}; pos,s,lo=0,4,0
    hi=len(init)+2; out=[]
    for n in range(1,maxn):
        r=tape.get(pos,0); tr=t[(s,r)]
        if tr is None: out.append(('HALT',n)); break
        if s==4 and r==0 and tape.get(pos+1,0)==1:
            L=''.join(str(tape.get(j,0)) for j in range(lo,pos)).lstrip('0')
            Rs=''.join(str(tape.get(j,0)) for j in range(pos+1,hi+1)).rstrip('0')
            out.append((n,L,[len(x) for x in Rs.split('0')]))
        w,d,s2=tr
        tape[pos]=w; pos+=d; s=s2; lo=min(lo,pos); hi=max(hi,pos+2)
        if s==4 and pos==lo and tape.get(pos,0)==0 and n>1:
            out.append(('END',n)); break
    return out
if __name__=='__main__':
    m=sys.argv[1]; bl=list(map(int,sys.argv[2:]))
    for e in run(m,'0'.join('1'*b for b in bl)):
        if len(e)==3: print(e[0],comp(e[1]),'E>',e[2])
        else: print(*e)
