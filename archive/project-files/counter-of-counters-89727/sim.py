M='1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
def parse(m):
    T={}
    for i,s in enumerate(m.split('_')):
        for b in (0,1):
            t=s[3*b:3*b+3]
            T['ABCDEF'[i],b]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
    return T
T=parse(M)
class TM:
    def __init__(s,st='A'):
        s.tape=bytearray(1<<20); s.p=1<<19; s.st=st; s.n=0; s.lo=s.hi=s.p
    def step(s):
        t=T[s.st,s.tape[s.p]]
        if t is None: return False
        w,d,q=t; s.tape[s.p]=w; s.p+=d; s.st=q; s.n+=1
        if s.p<s.lo: s.lo=s.p
        if s.p>s.hi: s.hi=s.p
        return True
    def ends(s):
        a=s.lo
        while a<s.hi and s.tape[a]==0: a+=1
        b=s.hi
        while b>a and s.tape[b]==0: b-=1
        return a,b
    def isBright(s):
        a,b=s.ends()
        return s.st=="B" and s.p==s.hi
