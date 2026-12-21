# trace from cfgOne p X T: left-end C visits (shape compressed) and entries into T
import sys, re
sys.path.insert(0,'/root/w')
from sim import T as TT, show
from ex2 import rle
W='110';V='100'
def enc(a,b): return W*a+'11'+V*b
def tl_bits(): return enc(30,21)+enc(12,31)+enc(10,9)+enc(2,1)+'11'
def run(bits, Tstart, N, start_state=2):
    tape=dict(enumerate(int(c) for c in bits)); pos=0; state=start_state; lo=0; n=0
    inT=False; win=[]; cnt=0; prev=None
    while n<N:
        b=tape.get(pos,0); t=TT[(state,b)]
        if t is None: print('HALT',n); return
        tape[pos]=t[0]; pos+=t[1]; state=t[2]; n+=1
        lo=min(lo,pos)
        if pos>=Tstart and not inT:
            inT=True; print(n,'  -> enters T in state','ABCDEF'[state])
        if pos<Tstart and inT:
            inT=False; print(n,'  <- back from T in state','ABCDEF'[state])
        if pos==lo and state==2:
            s=rle(show(tape,pos)); s=s[:200]
            shape=re.sub(r'([WV])\d+',r'\1#',s)
            if shape not in win:
                if prev and cnt>1: print('   ... x%d, last:'%cnt, prev)
                print(n, s); cnt=1
            else: cnt+=1
            win=(win+[shape])[-3:]; prev='%d %s'%(n,s)
    if cnt>1: print('   ... x%d, last:'%cnt, prev)
if __name__=='__main__':
    p=int(sys.argv[1]); X=int(sys.argv[2]); N=int(sys.argv[3])
    pre='010'+W*(p+1)+'10'+'1111'+V*X
    run(pre+tl_bits(), len(pre), N)
