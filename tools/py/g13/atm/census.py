"""Census of the moves outside the rules of the arithmetic machine.  Random round starts of two to four blocks (first
block from 1, later blocks from 3, up to <max block>) are run for <rounds> rounds (at most 20,000 moves); prints how
often each short-run rule is used and, by kind, how many starts leave the rules, with the first example of each
(start, rounds done, stack, frame flag, blocks).

usage: python3 tools/py/g13/atm/census.py <0|1> <starts> <max block> <rounds>"""
import collections
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atm import *
mi=int(sys.argv[1]); P=list(MACHINES.values())[mi]; N=int(sys.argv[2]); hi=int(sys.argv[3]); rounds=int(sys.argv[4])
random.seed(7); kinds=collections.Counter(); ex={}; used=collections.Counter()
for _ in range(N):
    k=random.choice([2,2,3,4]); B0=[random.randint(1,hi)]+[random.randint(3,hi) for _ in range(k-1)]
    S=[];frame=False;B=list(B0);r=0;mv=0
    try:
        while r<rounds and mv<20000:
            mv+=1
            kind,frame,_=step(S,frame,B,P)
            if '_end' in kind or '_mark' in kind and kind not in('pop_mark','pop0_mark') or kind.endswith('_seam') and kind!='pop_seam': used[kind]+=1
            if not S and not frame: r+=1
        if mv>=20000: kinds['long']+=1; ex.setdefault('long',B0)
    except Degenerate as e:
        key=str(e).split(' of ')[0] if 'landing' in str(e) or 'crossing' in str(e) else str(e)
        kinds[key]+=1; ex.setdefault(key,(B0,r,[list(x) for x in S],frame,list(B)))
print('starts',N,'blocks up to',hi,'rounds',rounds)
print('short-run rules used:',dict(used))
for k,v in kinds.most_common(): print(v,k,ex[k])
