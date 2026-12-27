"""Start tapes with a varied first stock.

  python3 mk.py N [N ...]     writes cN.cfg for msimh

The run from blank tape has, at step 38000, a run (10)^66 at cell 107 of the written tape: the first stock.
cN.cfg is that configuration with the run replaced by (10)^N (N = 66 is the real run)."""
import re,sys
M='1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---'
TR={}
for s,p in enumerate(M.split('_')):
    for r in range(2):
        t=p[r*3:r*3+3]; TR[(s,r)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def cfg(T):
    N=1<<17; tape=[0]*N; pos=N//2; st=0
    for i in range(T):
        w,m,n=TR[(st,tape[pos])]; tape[pos]=w; pos+=m; st=n
    lo=min(i for i,x in enumerate(tape) if x); hi=max(i for i,x in enumerate(tape) if x)
    lo=min(lo,pos); hi=max(hi,pos)
    return st,pos-lo,''.join(map(str,tape[lo:hi+1]))
if __name__=='__main__':
    st,h,b=cfg(38000); i=107; assert b[i:i+132]=='10'*66 and b[i-2:i]!='10' and b[i+132:i+134]!='10'
    for n in map(int,sys.argv[1:]):
        open('c%d.cfg'%n,'w').write('%s %d %s\n'%('ABCDEF'[st],h+2*(n-66),b[:i]+'10'*n+b[i+132:]))
