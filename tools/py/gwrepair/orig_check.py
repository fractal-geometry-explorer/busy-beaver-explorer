# Gateway repair (lead 13, 5 Dec 2026). Run from a folder holding ngramgw (gcc -O2 -o ngramgw tools/c/ngramgw.c),
# main.exe and far_actions.txt (tools/py/mutmap/), and gw118.json (machines with one gateway transition, from
# mutation-map.json and the raw verdicts /mnt/project-files/mutation-map/res.json).
import json, subprocess, tempfile, os, sys
from multiprocessing import Pool
acts=[l.strip() for l in open('far_actions.txt') if l.strip()]
NG={'ng2':['2'],'ng3':['3'],'ng4':['4'],'ng5':['5'],'ng2-H1':['2','-H','1'],'ng3-H1':['3','-H','1'],'ng3-U':['3','-U']}
def job(a):
    m,v=a; d=v[2:]
    if d.startswith('far'):
        fn=tempfile.mktemp(suffix='.job'); open(fn,'w').write(m+' '+acts[int(d[3:])]+'\n')
        try:
            p=subprocess.run(['./main.exe','exec',fn],capture_output=True,text=True,timeout=600)
            ok = p.returncode==0 and 'failed:' not in p.stderr
            res='NONHALT' if ok else 'FAIL'
        except subprocess.TimeoutExpired: res='TIMEOUT'
        os.unlink(fn); return (m,v,res)
    try:
        o=subprocess.run(['./ngramcps',m]+NG[d]+['-m','20000000'],capture_output=True,text=True,timeout=600).stdout
        res=[l.split()[1] for l in o.splitlines() if l.startswith('result')][0]
    except subprocess.TimeoutExpired: res='TIMEOUT'
    return (m,v,res)
G=json.load(open('gw118.json'))
tasks=sorted({(o['m'],v) for o in G for v in o['settled'].values()})
with Pool(4) as p: out=p.map(job,tasks)
json.dump(out,open('orig_check.json','w'))
from collections import Counter; print(Counter(r for _,_,r in out)); print([x for x in out if x[2]=='NONHALT'])
