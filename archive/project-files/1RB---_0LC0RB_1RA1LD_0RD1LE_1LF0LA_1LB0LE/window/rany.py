import sys, random; sys.path.insert(0,'.')
from vx import VX,M1,Halt
from epochmap import epoch_map
T={'a':'0110','b':'0010','D':'1100','z':'0000'}
TOK={'0110':'a','0010':'b','1100':'D','0000':'z'}
def toks(s):
    s=s.rstrip('0'); s+='0'*((-len(s))%4)
    return [TOK.get(s[i:i+4]) for i in range(0,len(s),4)]
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); Lmax=int(sys.argv[3]); alpha=sys.argv[4]; first=sys.argv[5]
stats={}; ex={}
for trial in range(N):
    ts=list(first)+[random.choice(alpha) for _ in range(random.randint(0,Lmax))]
    X=''.join(T[t] for t in ts); r='ok'
    try:
        _,Y=epoch_map(X); nt=toks(Y)
        r='impure' if None in nt else 'ok first=%s'%nt[0]
    except Halt: r='HALT'
    except RecursionError: r='rec'
    stats[r]=stats.get(r,0)+1; ex.setdefault(r,''.join(ts))
for k,v in sorted(stats.items()): print(k,v, ex[k][:90])
