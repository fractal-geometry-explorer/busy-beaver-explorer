# Gateway repair (lead 13, 5 Dec 2026). Run from a folder holding ngramgw (gcc -O2 -o ngramgw tools/c/ngramgw.c),
# main.exe and far_actions.txt (tools/py/mutmap/), and gw118.json (machines with one gateway transition, from
# mutation-map.json and the raw verdicts /mnt/project-files/mutation-map/res.json).
import json, subprocess, re
from multiprocessing import Pool
from collections import Counter
G=json.load(open('gw118.json'))
NG={'ng2':['2'],'ng3':['3'],'ng4':['4'],'ng5':['5'],'ng2-H1':['2','-H','1'],'ng3-H1':['3','-H','1'],'ng3-U':['3','-U']}
def job(o):
    m,t=o['m'],o['t']
    ds=[v[2:] for v in o['settled'].values() if v[2:] in NG]
    if not ds: return (m,t,None)
    d=Counter(ds).most_common(1)[0][0]
    fn=f'/tmp/d_{m}.txt'
    out=subprocess.run(['./ngramgw',m]+NG[d]+['-g',t,'-P','4','-w',fn,'-s','2000000','-m','4000000'],capture_output=True,text=True,timeout=300).stdout
    lines=[l for l in open(fn) if not l.startswith('#')] if 'UNKNOWN' in out else []
    ph=[int(re.search(r'/p(\d)',l).group(1)) for l in lines]
    fu=re.search(r'first_unreal_step (-?\d+)',out)
    return (m,t,{'d':d,'res':re.search(r'result (\w+)',out).group(1),'len':len(lines),'final_phase':ph[-1] if ph else None,'max_phase':max(ph) if ph else None,'first_unreal':int(fu.group(1)) if fu else None})
with Pool(4) as p: R=p.map(job,G)
json.dump(R,open('diag.json','w'),indent=0)
c=Counter((r[2]['final_phase'],r[2]['max_phase']) for r in R if r[2]); print('final,max phase',c)
print('no ngram setting',sum(1 for r in R if not r[2]))
