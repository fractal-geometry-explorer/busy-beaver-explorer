# drun.py CANDIDATES OUT.jsonl : detect.py on every machine of a list, four at a time
import sys,json,subprocess
from multiprocessing import Pool
ms=[l.strip() for l in open(sys.argv[1]) if l.strip()]
def go(m):
    r=subprocess.run(['python3','detect.py',m],capture_output=True,text=True,timeout=1800)
    return r.stdout.strip() or json.dumps({'m':m,'err':r.stderr[-300:]})
with Pool(4) as p, open(sys.argv[2],'w') as f:
    for x in p.imap_unordered(go,ms): f.write(x+'\n'); f.flush()
