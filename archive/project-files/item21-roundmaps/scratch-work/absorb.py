import sys,re
from sim3 import parse, S, A, M3
def comp(s):
    s=re.sub(r'(?:1110){2,}', lambda m:'(1110)^%d '%(len(m.group(0))//4), s)
    return re.sub(r'(?:10){3,}', lambda m:'(10)^%d '%(len(m.group(0))//2), s)
def trace(word, pat, maxn=10**6):
    T=parse(M3); tape={i:1 for i,c in enumerate(word) if c=='1'}; h=0; q='E'; n=0
    while n<maxn:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: print('HALT'); return
        lo=min(min(tape),h); hi=max(max(tape),h)
        R=''.join(str(tape.get(i,0)) for i in range(h,hi+1)); L=''.join(str(tape.get(i,0)) for i in range(lo,h))
        if q=='E' and re.fullmatch(pat,R): print(n, comp(L),'E>',comp(R))
        w,d,nq=t
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1; q=nq
        if q=='E' and h<min(tape):
            print('END', n, comp(''.join(str(tape.get(i,0)) for i in range(h,max(tape)+1)))); return
args=sys.argv[1:]
pat=args[0]; a,*cs=map(int,args[1:])
trace(S(a,cs),pat)
