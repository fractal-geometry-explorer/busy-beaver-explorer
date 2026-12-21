import sys
from trace import T
def lv(a,b): return '110'*a+'11'+'100'*b
TAIL='110110110'+'10111111'
def go(levels,p=4,x=10,yv=3,maxn=10**6,show=True):
    pre='0010'+'110'*p+'1111'
    s=pre+lv(x,yv)
    owner=[0]*len(s)
    for i,(a,b) in enumerate(levels):
        t=lv(a,b); s+=t; owner+=[i+1]*len(t)
    s+=TAIL; owner+=[len(levels)+1]*len(TAIL)
    tape=dict(enumerate(int(c) for c in s)); pos=1; st='C'; n=0
    def own(q): return owner[q] if 0<=q<len(owner) else (-1 if q<0 else 99)
    seq=[]; lastd=None; leftmost=0
    while n<maxn:
        tr=T[(st,tape.get(pos,0))]
        if tr is None: print('HALT'); break
        w,d,ns=tr; tape[pos]=w
        if d!=lastd:
            seq.append((own(pos),d,st,n)); lastd=d
        pos+=1 if d=='R' else -1; st=ns; n+=1
    return seq
if __name__=='__main__':
    L=eval(sys.argv[1]); N=int(sys.argv[2])
    seq=go(L,maxn=N)
    # compress: print reversal level sequence
    out=[]
    for o,d,st,n in seq:
        if o<=0: o='F'
        out.append(f'{o}{d}{st}')
    print(' '.join(out))
