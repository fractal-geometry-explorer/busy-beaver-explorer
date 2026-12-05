"""Run the counter from turn 1000 and record, each time it reaches one block further left, the turn, step count,
block length N and remaining reserve. Writes growth.json.

usage: python3 growth.py 118      # about 20 minutes
"""
import json
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from engine import *
lines=open(os.path.join(HERE,'dumps.txt')).read().split('\n')
T,S,N,bl=load_dump(lines[0],margin=0)
K=len(bl); k=1; ph=N%6
maxk=int(sys.argv[1]); rows=[]
sym={6:'a',7:'b'}
while k<=maxk:
    sid=from_blocks(bl[K-k:]); nsid,ph,st=run(k,sid,ph)
    six=st[1]*N+st[2]; S+=six//6; N+=3*st[0]; T+=st[0]
    bl=bl[:K-k]+to_blocks(nsid)
    w=''.join(sym.get(x,'?') for x in bl); pi=w.index('a'*14+'b')+15; j=pi
    while bl[j]==6: j+=1
    rows.append({"reach_blocks":k,"turns":T,"steps":S,"N":N,"reserve":j-pi})
    k+=1
json.dump(rows,open(os.path.join(HERE,'growth.json'),'w'))
for r in rows[39::10]: print(r)
