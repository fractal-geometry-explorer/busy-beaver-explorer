import sys; sys.path.insert(0,'.')
from vx import VX,M1
from epochmap import counter
R={'0110':'o','0010':'i','1100':'D'}
def toks(s):
    s=s.rstrip('0'); s+='0'*((-len(s))%4); return [R.get(s[i:i+4]) for i in range(0,len(s),4)]
def mrun(ts):
    m=0
    for j,t in enumerate(ts):
        if t=='D': m=2*m+1
        else:
            b=1 if t=='i' else 0
            if m%2!=b: return ('FAIL',j,m.bit_length())
            m=(m+b)//2
    return ('ok',len(ts),m)
def after2047(X):
    y=VX(M1); y.t=[int(c) for c in X]; y.V(0,2047); return ''.join(map(str,y.t))
if __name__=='__main__':
    x=VX(M1); x.start()
    while x.round_no<4*7: x.round()
    for e in range(7,30):
        X=counter(x); print(e, mrun(toks(after2047(X))))
        for _ in range(4): x.round()
