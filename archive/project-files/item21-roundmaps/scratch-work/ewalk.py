import sys
from sim3 import parse, S, M3
def trace(word, maxn=200000):
    T=parse(M3); tape={i:1 for i,c in enumerate(word) if c=='1'}; h=0; q='E'; n=0; prevq=None
    while n<maxn:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: print('HALT'); return
        if q in 'EB' and q!=prevq or (q=='E' and n%1==0 and False):
            lo=min(min(tape),h); hi=max(max(tape),h)
            print(q, n, ''.join(('['+str(tape.get(i,0))+']') if i==h else str(tape.get(i,0)) for i in range(lo,hi+1)))
        prevq=q
        w,d,q=t
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1
        if q=='E' and h<min(tape): 
            print('END', n, ''.join(str(tape.get(i,0)) for i in range(h,max(tape)+1))); return
a,*cs=map(int,sys.argv[1:])
trace(S(a,cs))
