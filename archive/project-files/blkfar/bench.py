import json,subprocess,os,sys
from multiprocessing import Pool
d=json.load(open('/mnt/project-files/benchmark/decided.json'))['machines']
items=d if isinstance(d,list) else [dict(v,tm=k) for k,v in d.items()]
OUT=sys.argv[1]; done=set()
if os.path.exists(OUT): done={json.loads(l)['tm'] for l in open(OUT)}
def f(x):
    tm=x.get('tm') or x.get('machine')
    try: o=subprocess.run(['python3','/home/user/blk/one.py',tm],capture_output=True,text=True,timeout=400,env=dict(os.environ,WMAXR='8',BUDGET='300')).stdout
    except subprocess.TimeoutExpired: o='result TIMEOUT'
    return {'tm':tm,'verdict':x.get('verdict'),'method':x.get('method'),'out':o.strip()[-300:]}
todo=[x for x in items if (x.get('tm') or x.get('machine')) not in done]
with Pool(4) as p, open(OUT,'a') as fo:
    for r in p.imap_unordered(f,todo):
        fo.write(json.dumps(r)+'\n'); fo.flush()
