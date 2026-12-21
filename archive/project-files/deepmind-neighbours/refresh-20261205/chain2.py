import sys
from rules import parse
from spec import MLONE
def run_from(T, W, h, q, stopf, maxsteps=100000):
    for i in range(maxsteps):
        r=stopf(W,h,q,i)
        if r: return r
        b=W[h]
        if b==9: return ('reads_left',q,i)
        t=T[(q,b)]
        if t is None: return ('halt',i)
        W[h]=t[0]; h+=t[1]; q=t[2]
    return ('limit',)
def go(tm, EXT1):
    T=parse(tm); pad=5
    W=[9]*pad+MLONE[::-1]+EXT1+[0]*300; h=pad+len(MLONE)
    # mg0: stop at A, W[h-1] is boundary(9) i.e. h==pad, and next 4 zero
    r=run_from(T,W,h,'C',lambda W,h,q,i: ('stop',h) if (q=='A' and h==pad and W[h:h+4]==[0,0,0,0]) else None)
    print(' mg0',r)
    Y=W[pad+4:]
    def show(Y): return ''.join(map(str,Y)).rstrip('0')
    print('  Y0 ',show(Y))
    for k in range(8):
        W=[9]*pad+[1,1]+Y; 
        # stop when A with [1] behind at h==pad+1 and 0000 ahead  => chain step ; or C at h where left part complete? detect 'C' reading beyond...
        def stop(W,h,q,i):
            if i>0 and q=='A' and h==pad+1 and W[pad]==1 and W[h:h+4]==[0,0,0,0]: return ('chain',i)
            return None
        r=run_from(T,W,pad,'C',stop)
        if r[0]=='chain':
            Y=W[pad+5:]; print('  Y%d'%(k+1),show(Y),r)
        else:
            print('  end',r); 
            print('  tape',''.join('.' if x==9 else str(x) for x in W).rstrip('0')); break
for tm,ext in [('1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA',[0,1,1,1]),('1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA',[0,0,1,1,1,1])]:
    print(tm); go(tm,ext)
