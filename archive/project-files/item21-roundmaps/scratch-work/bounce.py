import sys,re
from sim3 import parse, S, A, M3
def comp(s):
    # compress runs of 10 and 1110
    return re.sub(r'(?:10){3,}', lambda m:'(10)^%d '%(len(m.group(0))//2), s)
def trace(word, maxn=400000):
    T=parse(M3); tape={i:1 for i,c in enumerate(word) if c=='1'}; h=0; q='E'; n=0; last=None
    hmax=max(tape)
    while n<maxn:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: print('HALT'); return
        w,d,nq=t
        # print when direction flips from right to left at the right end region
        if last=='R' and d==-1:
            lo=min(min(tape),h); hi=max(max(tape),h)
            print(q,n,comp(''.join(str(tape.get(i,0)) for i in range(lo,h)))+' '+q+'> '+comp(''.join(str(tape.get(i,0)) for i in range(h,hi+1))))
        last='R' if d==1 else 'L'
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1; q=nq
        if q=='E' and h<min(tape):
            print('END', n, comp(''.join(str(tape.get(i,0)) for i in range(h,max(tape)+1)))); return
a,*cs=map(int,sys.argv[1:])
trace(S(a,cs))
