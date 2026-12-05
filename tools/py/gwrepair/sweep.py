# Gateway repair (lead 13, 5 Dec 2026). Run from a folder holding ngramgw (gcc -O2 -o ngramgw tools/c/ngramgw.c),
# main.exe and far_actions.txt (tools/py/mutmap/), and gw118.json (machines with one gateway transition, from
# mutation-map.json and the raw verdicts /mnt/project-files/mutation-map/res.json).
import json, subprocess, sys, itertools
from multiprocessing import Pool
G=json.load(open('gw118.json'))
WIN=[['2'],['3'],['4'],['5'],['2','-U'],['3','-U']]
AUG=[['-P','1','-S'],['-P','2','-S'],['-P','4','-S'],['-P','8','-S'],['-P','2','-S','-H','1']]
def job(a):
    m,t,w,g=a
    try:
        o=subprocess.run(['./ngramgw',m]+w+['-g',t]+g+['-m','4000000'],capture_output=True,text=True,timeout=120).stdout
        r=[l.split()[1] for l in o.splitlines() if l.startswith('result')]
        r=r[0] if r else 'ERR'
    except subprocess.TimeoutExpired: r='TIMEOUT'
    return (m,t,' '.join(w),' '.join(g),r)
tasks=[(o['m'],o['t'],w,g) for o in G for w in WIN for g in AUG]
out=[]
with Pool(4) as p:
    for i,x in enumerate(p.imap_unordered(job,tasks,chunksize=2)):
        out.append(x)
        if x[4]=='NONHALT': print('HIT',x,flush=True)
json.dump(out,open('sweep2.json','w'))
from collections import Counter; print(Counter(x[4] for x in out))
