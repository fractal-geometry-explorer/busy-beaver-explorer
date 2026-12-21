import json, sys
from multiprocessing import Pool
from verify2 import run
d=json.load(open('cls_k32.json'))
cand=[o for o in d if not o['tags'] and o['score']>=10 and o['sim']>=0.1]
def f(o):
    o['v']=run(o['a'],o['b']); return o
with Pool(4) as p: out=list(p.imap_unordered(f,cand,chunksize=1))
json.dump(out,open('vall.json','w'),indent=0)
