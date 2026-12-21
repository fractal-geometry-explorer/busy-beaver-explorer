import json, subprocess, sys, itertools
from multiprocessing import Pool
G=json.load(open('gw118.json'))
WIN=[['2'],['3'],['4'],['5'],['6'],['2','-H','1'],['3','-H','1'],['2','-U'],['3','-U'],['4','-U']]
AUG=[['-P','1'],['-P','2'],['-P','4'],['-K','1'],['-K','2'],['-K','4'],['-P','2','-K','2'],['-P','8','-K','4']]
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
json.dump(out,open('sweep1.json','w'))
from collections import Counter; print(Counter(x[4] for x in out))
