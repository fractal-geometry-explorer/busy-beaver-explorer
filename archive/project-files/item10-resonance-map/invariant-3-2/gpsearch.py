import sys, itertools, subprocess, os
from concurrent.futures import ThreadPoolExecutor
def base(g1,forms,ratio=2/3):
    P1=8+4*g1+(2 if forms[0]=='5' else 0); Y=3*P1
    pos=8; gaps=[]
    for j,f in enumerate(forms):
        D=(Y-P1)*ratio**j
        P=Y-D; s=P-(2 if f=='5' else 0)
        g=max(1,round((s-pos)/4)); gaps.append(g); pos=pos+4*g+(6 if f=='5' else 2)
    return gaps
K=int(sys.argv[2]); g1=int(sys.argv[1]); R=int(sys.argv[3]) if len(sys.argv)>3 else 3
jobs=[]
for forms in itertools.product('15',repeat=K):
    forms=''.join(forms); b=base(g1,forms)
    if b[0]!=g1 and forms[0]=='1': pass
    jobs.append((forms,b))
def run(j):
    forms,b=j
    env=dict(os.environ,GR=','.join([str(R)]*K),BASE=','.join(map(str,b)),WF=forms)
    r=subprocess.run(['./ss',str(K),'1','1',os.environ.get('LIM','30000000')],env=env,capture_output=True,text=True)
    st=r.stderr.strip().split('\n')[0].split()[-4:]
    return forms,b,r.stdout,list(map(int,st))
tot=[0,0,0,0];halts=[]
with ThreadPoolExecutor(4) as ex:
    for forms,b,out,st in ex.map(run,jobs):
        tot=[a+c for a,c in zip(tot,st)]
        for l in out.split('\n'):
            if l.startswith('HALT') or l.startswith('S3'): halts.append(l)
print('g1',g1,'K',K,'stages',tot,'halting rows',len(halts))
for h in halts[:10]: print(h)
