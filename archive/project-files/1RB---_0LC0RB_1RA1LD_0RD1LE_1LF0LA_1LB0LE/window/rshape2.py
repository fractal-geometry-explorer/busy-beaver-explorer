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
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3]); pD=float(sys.argv[4]); lo=int(sys.argv[5]); EP=int(sys.argv[6]); top=int(sys.argv[7])
stats={}; ex={}
for trial in range(N):
    ts=list(sys.argv[8]) if len(sys.argv)>8 else [random.choice('ab')]; B=sum(1 if t=='D' else -1 for t in ts)
    while len(ts)<L:
        t='D' if random.random()<pD else random.choice('ab')
        if t!='D' and B-1<lo: t='D'
        ts.append(t); B+= 1 if t=='D' else -1
    while B>0: ts.append(random.choice('ab')); B-=1
    ts+= [random.choice('ab') for _ in range(top)]
    X=''.join(T[t] for t in ts); r='ok'
    for ep in range(EP):
        try:
            first,X=epoch_map(X)
            nt=toks(X)
            if None in nt: r='impure@%d'%ep; break
            if nt[0]=='D': r='firstD@%d'%ep; break
        except Halt as h: r='HALT@%d'%ep; break
        except RecursionError: r='rec'; break
    if r=='ok':
        p=prof(toks(X)); r='ok final=%d innermin=%d'%(p[-1],min(p[:-1]))
    stats[r]=stats.get(r,0)+1; ex.setdefault(r,''.join(ts))
for k,v in sorted(stats.items()): print(k,v, ex[k][:80])
