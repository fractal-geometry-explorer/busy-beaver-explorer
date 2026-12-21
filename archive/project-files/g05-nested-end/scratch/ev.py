# event-based view of machine 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---
# events: P/Q (B at right end reading 0, all blank to the right), X (E reads 1, left 0 1 1), Y (F reads 0, left 0 1 1 1 0, right 1 0)
import re,sys
from tm import *
def blocks(t,lo,hi):
    # parse t[lo:hi] as 0* 1^r (0 1^k)* ; returns r, list of block lengths, ok flag
    s="".join(map(str,t[lo:hi])).lstrip("0")
    parts=s.split("0")
    return parts
def digs(t,hi):
    s="".join(map(str,t[:hi])).lstrip("0")
    parts=s.split("0")
    r=len(parts[0]); out=[]
    for q in parts[1:]:
        L=len(q)
        if L>=2 and (L-2)%3==0: out.append((L-2)//3)
        else: out.append("?%d"%L)
    return r,out
def region(t,p):
    s="".join(map(str,t[p:])).rstrip("0")
    toks=[]
    while s:
        m=re.match(r"00((?:10)*)",s)
        if m and m.end()>2 and (m.end()==len(s) or s[m.end()]=='0'):
            toks.append(len(m.group(1))//2); s=s[m.end():]; continue
        if s=="001": toks.append("T"); s=""; break
        toks.append("REST:"+s[:60]); break
    return toks
def event(s):
    t,p,st=s.t,s.p,s.st; b=t[p]
    if st==1 and b==0 and not any(t[p:p+50]):
        if t[p-1]==1 and t[p-2]==0: return ("P",)+digs(t,p-2)
        if t[p-4:p]==[1,1,1,1] and t[p-5]==0: return ("Q",)+digs(t,p-5)
    if st==4 and b==1 and t[p-3:p]==[0,1,1] and t[p+1]==0:
        return ("X",)+digs(t,p-3)+(region(t,p+1),)
    if st==5 and b==0 and t[p-5:p]==[0,1,1,1,0] and t[p+1:p+3]==[1,0]:
        return ("Y",)+digs(t,p-5)+(region(t,p+3),)
    return None
def run(t,p,st,maxn,cb,stepcap=None):
    tp=Tape(t,p,st); n=0
    TTl=TT
    t=tp.t;p=tp.p;st=tp.st; last=0; lastmv=1
    while n<maxn:
        if p<60: t[:0]=[0]*1000; p+=1000
        if p>=len(t)-60: t.extend([0]*1000)
        b=t[p]
        if lastmv==1 and ((st==1 and b==0) or (st==4 and b==1) or (st==5 and b==0)):
            tp.t,tp.p,tp.st=t,p,st
            e=event(tp)
            if e:
                if cb(n,e,tp)=="stop": return n
                last=n
        x=TTl[st][b]
        if x is None: cb(n,("HALT",),tp); return n
        if n-last> 4*len(t)+200:
            tp.t,tp.p,tp.st=t,p,st
            cb(n,("UNK",show(t,p,st,0,len(t)).strip("0")),tp); last=n
        w,mv,ns=x; t[p]=w;p+=mv;st=ns;n+=1;lastmv=mv
    return n
if __name__=="__main__":
    r=int(sys.argv[1]); ds=list(map(int,sys.argv[2].split(","))); end=sys.argv[3] if len(sys.argv)>3 else "P"
    t,p,st=build(r,ds,end)
    def cb(n,e,tp):
        print(n,*e)
        if e[0] in "PQ" and n>0: return "stop"
    run(t,p,st,int(sys.argv[4]) if len(sys.argv)>4 else 10**6,cb)
