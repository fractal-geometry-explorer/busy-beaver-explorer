# adversary game: cells left of p explicit; adversary returns head at p-1 in chosen state
import sys, itertools
from collections import deque
M="1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---"
T={}
for s,part in enumerate(M.split('_')):
    for r in range(2):
        x=part[3*r:3*r+3]
        T[(s,r)]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
def alt(start,n): return [(start+i)%2 for i in range(n)]
def game(tape, returns, maxlen=200, maxn=10**6):
    # tape: list of cells (index 0 = leftmost visited); left of it zeros. head at 0 in A? start: A at left end
    start=(tuple(tape),0,0)  # head pos 0 state A
    seen={start}; dq=deque([start]); n=0
    while dq:
        tp,h,st=dq.popleft(); n+=1
        if n>maxn: return 'budget'
        tp=list(tp)
        # bad: state A or B reading 1 with only zeros to the left
        if st in (0,1) and tp[h]==1 and not any(tp[:h]): return ('BAD',tp,h,st)
        t=T[(st,tp[h])]
        if t is None: continue
        w,d,s2=t; tp[h]=w; h2=h+d
        if h2<0:
            tp=[0]+tp; h2=0
            # drop? keep
        if len(tp)>maxlen: continue
        p=len(tp)
        if h2>=p:
            for r in returns:
                c=(tuple(tp),p-1,r)
                if c not in seen: seen.add(c); dq.append(c)
        else:
            c=(tuple(tp),h2,s2)
            if c not in seen: seen.add(c); dq.append(c)
    return 'safe',len(seen)
if __name__=='__main__':
    r0=int(sys.argv[1]); r1=int(sys.argv[2])
    tape=alt(0,r0)
    # r1 starts with doubled cell
    last=tape[-1]; tape+=alt(last,r1)
    for k in range(1,6):
        for ret in itertools.combinations([0,1,2,3,5],k):
            res=game(tape,ret,maxlen=r0+r1+40)
            print(''.join('ABCDEF'[x] for x in ret), res if isinstance(res,str) or res[0]=='safe' else (res[0],res[2],len(res[1])))
