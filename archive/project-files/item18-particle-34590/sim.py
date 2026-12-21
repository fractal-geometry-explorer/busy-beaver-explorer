import sys
M="1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE"
T={}
for i,g in enumerate(M.split('_')):
    for r in (0,1):
        t=g[3*r:3*r+3]
        T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def run(n,cb=None):
    tape={};h=0;s=0;lo=0;hi=0
    for st in range(n):
        r=tape.get(h,0); t=T[(s,r)]
        if t is None: return st,'halt'
        w,d,s2=t; tape[h]=w
        if cb: cb(st,tape,h,s,s2,d)
        h+=d; s=s2; lo=min(lo,h);hi=max(hi,h)
    return tape,lo,hi,h,s
def word(tape,lo,hi):
    s=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
    return s
if __name__=='__main__':
    import re
    N=int(sys.argv[1])
    tape={};h=0;s=0;lo=0;hi=0;minh=0
    for st in range(N):
        r=tape.get(h,0); t=T[(s,r)]
        w,d,s2=t; tape[h]=w
        h+=d; s=s2
        if h<lo:
            lo=h
            w=word(tape,lo,max(tape)+1)
            # encode 10 blocks
            enc=re.sub(r'(10)+',lambda m:'a%d '%(len(m.group(0))//2),w)
            print(st,'ABCDEF'[s],enc)
        hi=max(hi,h)
