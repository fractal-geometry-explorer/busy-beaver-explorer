import subprocess,sys,os,re,json,ast
from concurrent.futures import ThreadPoolExecutor
HERE=os.path.dirname(os.path.abspath(__file__))
tapes={}
for l in open(sys.argv[1]):
    m,rest=l.split(' ',1); tapes[m]=ast.literal_eval(rest.strip())
iters=sys.argv[2] if len(sys.argv)>2 else '100000000'
tmo=int(sys.argv[3]) if len(sys.argv)>3 else 90
slic=sys.argv[4].split(',') if len(sys.argv)>4 else ['fix16']
mult=[int(x) for x in sys.argv[5].split(',')] if len(sys.argv)>5 else [1,2]
jobs=[]
for m,t in tapes.items():
    if t[0]!='ok': continue
    _,n,Lr,Rr=t
    for side,r in (('L',Lr),('R',Rr)):
        if r[0]<100: continue
        for k in mult:
            p=r[1]*k
            if p>40: continue
            for sp in slic: jobs.append((m,side,p,sp))
    for sp in slic: jobs.append((m,'N',1,sp))
def run(j):
    m,side,p,sp=j
    try:
        o=subprocess.run([HERE+'/cstk',m,'10000000',side,str(p),sp,'8','40',iters],capture_output=True,text=True,timeout=tmo).stdout.strip()
    except subprocess.TimeoutExpired: o=f'{m} TIMEOUT'
    return j,o
with ThreadPoolExecutor(int(os.environ.get('NJ','3'))) as ex:
    for j,o in ex.map(run,jobs):
        print(*j,'::',o,flush=True)
