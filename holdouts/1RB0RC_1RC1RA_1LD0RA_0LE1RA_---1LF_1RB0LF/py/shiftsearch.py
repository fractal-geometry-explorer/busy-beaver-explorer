# find shift rules: L-crossing  <w^k> q u  ->  q u <v^k>   and R-crossing  u q <w^k> -> <v^k> u q
import itertools,sys
from local import T
def rots(x): return [x[i:]+x[:i] for i in range(len(x))]
def sim(tape,p,s,lim=2000):
    tape=list(tape); n=0; hist=[]
    while n<lim:
        hist.append((p,s,tuple(tape),n))
        if not(0<=p<len(tape)): return hist,'out'
        tr=T[s][tape[p]]
        if tr is None: return hist,'halt'
        w,d,s2=tr; tape[p]=w; p+=d; s=s2; n+=1
    return hist,'lim'
def left_rules(block):
    res=[]
    for w in set(rots(block)):
        W=[int(c) for c in w]
        for ul in range(0,6):
            for u in itertools.product([0,1],repeat=ul):
                for q in 'ABCDEF':
                    if ul==0 and q in 'ABC': pass
                    tape=W+list(u)+([] if ul else [])
                    p=len(W) if ul>0 else len(W)-1
                    # for ul==0 head sits on last cell of w? skip: require ul>=1
                    if ul==0: continue
                    hist,why=sim(tape,p,q)
                    for (pp,ss,tt,n) in hist[1:]:
                        if pp==0 and ss==q and list(tt[0:ul])==list(u):
                            v=''.join(map(str,tt[ul:]))
                            res.append((w,q,''.join(map(str,u)),v,n)); break
    return res
def right_rules(block):
    res=[]
    for w in set(rots(block)):
        W=[int(c) for c in w]
        for ul in range(0,6):
            for u in itertools.product([0,1],repeat=ul):
                for q in 'ABCDEF':
                    tape=list(u)+W
                    p=ul
                    # head on first cell of w, u to its left
                    hist,why=sim(tape,p,q)
                    for (pp,ss,tt,n) in hist[1:]:
                        if pp==len(tape) and ss==q and list(tt[len(W):])==list(u):
                            v=''.join(map(str,tt[:len(W)]))
                            res.append((w,q,''.join(map(str,u)),v,n)); break
                    # head at right edge: pp==len(tape) means left window - handled since sim records before check
    return res
if __name__=='__main__':
    for blk in sys.argv[1:]:
        print('block',blk)
        for r in sorted(set(left_rules(blk))): print('  L', r)
        for r in sorted(set(right_rules(blk))): print('  R', r)
