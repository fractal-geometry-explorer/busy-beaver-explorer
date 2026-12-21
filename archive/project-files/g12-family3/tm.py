import sys
T="1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF"
def parse(m):
    tr={}
    for i,s in enumerate(m.split('_')):
        for r in (0,1):
            t=s[3*r:3*r+3]
            if t[2]=='-': continue
            tr[(i,r)]=(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return tr
class Sim:
    def __init__(s,m=T,state=0):
        s.tr=parse(m); s.tape={}; s.h=0; s.q=state; s.t=0
    def step(s):
        r=s.tape.get(s.h,0); x=s.tr.get((s.q,r))
        if x is None: return False
        w,d,q=x; s.tape[s.h]=w; s.h+=d; s.q=q; s.t+=1; return True
    def show(s,lo=None,hi=None):
        ks=[k for k,v in s.tape.items() if v] or [0]
        lo=min(ks+[s.h]) if lo is None else lo; hi=max(ks+[s.h]) if hi is None else hi
        out=[]
        for i in range(lo,hi+1):
            c=str(s.tape.get(i,0))
            if i==s.h: c='['+"ABCDEF"[s.q]+c+']'
            out.append(c)
        return ''.join(out)
