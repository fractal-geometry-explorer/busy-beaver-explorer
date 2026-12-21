import sys
def table(m):
    T={}
    for i,s in enumerate(m.split('_')):
        for r in (0,1):
            t=s[3*r:3*r+3]
            T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
class TM:
    def __init__(s,m):
        s.T=table(m); s.tape=bytearray(4000); s.off=2000; s.h=2000; s.q=0; s.t=0
    def step(s):
        r=s.tape[s.h]; a=s.T[(s.q,r)]
        if a is None: raise Exception('halt')
        s.tape[s.h]=a[0]; s.h+=a[1]; s.q=a[2]; s.t+=1
        return r
