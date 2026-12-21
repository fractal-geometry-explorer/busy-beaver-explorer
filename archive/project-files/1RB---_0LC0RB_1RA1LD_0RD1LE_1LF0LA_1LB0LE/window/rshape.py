import sys, random; sys.path.insert(0,'.')
from vx import VX,M1,Halt
from epochmap import epoch_map
T={'a':'0110','b':'0010','D':'1100'}
TOK={'0110':'a','0010':'b','1100':'D','0000':'z'}
def toks(s):
    s=s.rstrip('0'); s+='0'*((-len(s))%4)
    return [TOK.get(s[i:i+4]) for i in range(0,len(s),4)]
def prof(ts):
    B=0; out=[]
    for t in ts: B+= 1 if t=='D' else -1; out.append(B)
    return out
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3]); pD=float(sys.argv[4]); lo=int(sys.argv[5])
stats={}
for trial in range(N):
    ts=['a']; B=-1
    while len(ts)<L:
        t='D' if random.random()<pD else random.choice('ab')
        if t!='D' and B-1<lo: t='D'
        ts.append(t); B+= 1 if t=='D' else -1
    # come down to 0 then 17 top digits
    while B>0: ts.append(random.choice('ab')); B-=1
    ts+= [random.choice('ab') for _ in range(17)]
    X=''.join(T[t] for t in ts)
    try:
        first,Y=epoch_map(X)
        nt=toks(Y)
        if None in nt: r='impure'
        else:
            p=prof(nt); r='ok minB_inner=%d final=%d'%(min(p[:-1]),p[-1]) if min(p[:-1])>p[-1] else 'ok but inner min %d <= final %d'%(min(p[:-1]),p[-1])
            r=r.split(' minB')[0] if r.startswith('ok minB') else r
    except Halt as h: r='HALT'
    except RecursionError: r='rec'
    stats[r]=stats.get(r,0)+1
print(stats)
