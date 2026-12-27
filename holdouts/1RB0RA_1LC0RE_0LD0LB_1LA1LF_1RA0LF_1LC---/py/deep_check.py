"""Compare c/deep.cpp with the plain run-length simulator on random tapes: same halting step, or neither halts.

usage: g++ -O2 -std=c++17 -o deep c/deep.cpp -lgmpxx -lgmp ; python3 py/deep_check.py ./deep SEED N
"""
import os
import random
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runs as R
from multiprocessing import Pool
def tr(l):
    s=R.start(l)
    for _ in range(40000):
        if not s.step(): return s.steps+1
    return -s.steps
if __name__=='__main__':
    rng=random.Random(int(sys.argv[2])); n=int(sys.argv[3])
    tapes=[[rng.randint(3,40)]+[rng.randint(1,rng.choice((8,20,60))) for _ in range(rng.randint(1,9))] for _ in range(n)]
    out=subprocess.run([sys.argv[1],'list','3000'],input='\n'.join(' '.join(map(str,t)) for t in tapes)+'\n',capture_output=True,text=True).stdout.split('\n')
    with Pool(3) as p: ref=p.map(tr,tapes,20)
    ok=bad=late=h=0
    for t,o,r in zip(tapes,out,ref):
        if r>0:
            h+=1
            if o=='halt %d'%r: ok+=1
            else: bad+=1; print('BAD',t,r,o)
        elif o.startswith('halt'):
            if int(o.split()[1])>-r: late+=1
            else: bad+=1; print('BAD2',t,r,o)
        else: ok+=1
    print(n,'tapes',h,'halts; agree',ok,'fast finds a later halt',late,'bad',bad)
