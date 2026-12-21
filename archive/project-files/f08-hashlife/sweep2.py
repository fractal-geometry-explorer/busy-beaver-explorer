import subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor
HERE=os.path.dirname(os.path.abspath(__file__))
ms=open(sys.argv[1]).read().split()
iters=sys.argv[2]; tmo=int(sys.argv[3])
done=set(tuple(l.split(' :: ')[0].split()) for l in open(os.environ['SKIP']) if ' :: ' in l) if os.environ.get('SKIP') else set()
jobs=[(m,s,mw,fx) for m in ms for s in 'LR' for mw in (1,6,12) for fx in ('fix16','fix32') if (m,s,str(mw),fx) not in done]
def run(j):
    m,s,mw,fx=j
    env=dict(os.environ,MINW=str(mw))
    try: o=subprocess.run([HERE+'/mstk',m,'10000000',s,fx,iters],capture_output=True,text=True,timeout=tmo,env=env).stdout.strip()
    except subprocess.TimeoutExpired: o=f'{m} TIMEOUT sep= log10=0'
    return j,o.replace(' fix=',' sep=')
with ThreadPoolExecutor(int(os.environ.get('NJ','3'))) as ex:
    for j,o in ex.map(run,jobs): print(*j,'::',o,flush=True)
