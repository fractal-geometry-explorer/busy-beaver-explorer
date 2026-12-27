"""Learn the turn rule ("walls") of a machine: arriving state plus k cells each side of the turning cell."""
import sys, subprocess, os, collections
HERE=os.path.dirname(os.path.abspath(__file__))
def walls(tm, k, N=30000000, H=8):
    env=dict(os.environ, BACK='1', TURNK=str(k), TURNSHOW=str(k))
    o=subprocess.run([os.path.join(HERE,'xseq'),tm,str(N),str(H),'30'],capture_output=True,text=True,env=env,cwd=os.environ.get('TMPDIR','/tmp')).stdout
    amb={}; W=[]
    for l in o.splitlines():
        p=l.split()
        if p[0]=='TK' and int(p[2])==k: amb[p[1]]=(int(p[6]),int(p[8]))
        if p[0]=='TW':
            d=p[1]; key=p[2]; q=key[0]; b,a=key[1:].split('|')
            if d=='R': tape=b[::-1]+'['+a[0]+']'+a[1:]
            else: tape=a[1:][::-1]+'['+a[0]+']'+b
            W.append((d,q,tape,int(p[4]),int(p[6])))
    return amb,W
if __name__=='__main__':
    tm=sys.argv[1]
    for d,k in zip('RL',map(int,sys.argv[2:4])):
        amb,W=walls(tm,k)
        Wd=sorted([w for w in W if w[0]==d],key=lambda w:-w[4])
        print(f'{d} sweeps, k={k}: ambiguous turns {amb[d][0]} of {amb[d][1]}, {len(Wd)} walls')
        for w in Wd[:int(os.environ.get("TOP","8"))]: print(f'   state {w[1]} arriving  {w[2]}   turns {w[4]}, passed {w[3]}')

KS=(2,4,8,16,24)
def best(tm, N=30000000, H=8):
    """Smallest window k (cells each side) at which the turn rule has no conflict, per direction; with its walls."""
    env=dict(os.environ, BACK='1', TURNK='24')
    o=subprocess.run([os.path.join(HERE,'xseq'),tm,str(N),str(H),'30'],capture_output=True,text=True,env=env,cwd=os.environ.get('TMPDIR','/tmp')).stdout
    stats=collections.defaultdict(dict)
    for l in o.splitlines():
        p=l.split()
        if p[0]=='TK': stats[p[1]][int(p[2])]=(int(p[6]),int(p[8]))
    res={}
    for d in 'RL':
        k=next((k for k in KS if stats[d][k][0]==0),8)
        amb,W=walls(tm,k,N,H)
        Wd=sorted([w for w in W if w[0]==d],key=lambda w:-w[4])
        res[d]=dict(k=k,amb=stats[d][k][0],turns=stats[d][k][1],walls=Wd,curve={kk:stats[d][kk][0] for kk in KS})
    return res
def is_end(d,tape):
    i=tape.index('['); beyond=tape[i+3:] if d=='R' else tape[:i]
    return set(beyond)<={'0'}
