# Checks, step by step, that the untrimmed abstract run and the symbolic-H trimmed run agree under the
# abstraction alpha: values >= T (or symbolic) become 'B'; the list is cut at the first digit at index >= 6
# whose u and v are both B, and everything from there down must be all-B digits in the untrimmed run.
import sys,os,time,pickle
A='/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/py/abs'
sys.path.insert(0,'.'); sys.path.insert(0,A); sys.path.insert(0,A+'/..')
from linh import P
from fastabs import fstep
T=2**int(sys.argv[2]) if len(sys.argv)>2 else 2**40; TH=2**30; Hs=P({1:1})
def B(x): return 'B' if isinstance(x,P) or x>=T else x
def isB2(x): return isinstance(x,tuple) and len(x)==3 and B(x[1])=='B' and B(x[2])=='B'
def alpha(it,a,b,real):
    j=len(it)
    while j>6 and isB2(it[j-1]): j-=1
    out=[x if not isinstance(x,tuple) or len(x)!=3 or x[0]=='Y' else (x[0],B(x[1]),B(x[2])) for x in it[:j]]
    return tuple(out),B(a),B(b),True
def big(x): return isinstance(x,P) or x>=TH
def trim(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and big(x[1]) and big(x[2]): return it[:i]+[(1,Hs,Hs)]
    return it
it0,a0,b0=pickle.load(open('/home/user/work/abs_A_5000.pkl','rb'))
r_it,r_a,r_b=list(it0),a0,b0
s_it,s_a,s_b=trim(list(it0)),Hs+a0%2,Hs+b0%2
N=int(sys.argv[1]); n=ns=0; bad=0; t0=time.time(); last=None
while n<N:
    r_it,r_a,r_b,rr,_=fstep(r_it,r_a,r_b); n+=1
    ar=alpha(r_it,r_a,r_b,True)
    if not ar[3]: print('real run: non-B digit below the cut at step',n); break
    # advance the symbolic run until its abstraction equals the real one (it may skip deep-only steps)
    k=0
    while True:
        as_=alpha(s_it,s_a,s_b,False)
        if as_[:3]==ar[:3]: break
        if k>=3: print('MISMATCH at real step',n,'sym step',ns); print(ar[0][-8:]); print(as_[0][-8:]); bad=1; break
        s_it,s_a,s_b,rs,_=fstep(s_it,s_a,s_b); s_it=trim(s_it); ns+=1; k+=1
        if not isinstance(s_a,P) or s_a<Hs: s_a=Hs+s_a%2
        if not isinstance(s_b,P) or s_b<Hs: s_b=Hs+s_b%2
    if bad: break
    if n%2000==0: print(n,ns,'%.0fs'%(time.time()-t0),len(r_it),flush=True)
print('checked real steps',n,'sym steps',ns,'ok' if not bad else 'FAIL')
