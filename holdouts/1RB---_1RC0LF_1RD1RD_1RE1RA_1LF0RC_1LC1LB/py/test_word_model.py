"""Test of word_model.g_model against the machine on random words.

usage: gcc -O2 -o ../c/wordstep ../c/wordstep.c && python3 test_word_model.py [N]

A word a | m1 ... mj is the tape 1^(3a) 0 1^(3m1+2) 0 ... 1^(3mj+2) 0; one more block 1^2 0 (one clock digit) is put
after it and the machine is run from C>0 at the right end to its next visit of a new cell on the right in state C.
The word found there is compared with g_model. Words on which the scan reaches the left end are only counted.
"""
import os,random,subprocess,sys
from collections import Counter
from word_model import g_model
HERE=os.path.dirname(os.path.abspath(__file__))
M='1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB'
def cells(a,ms): return '1'*(3*a)+'0'+''.join('1'*(3*m+2)+'0' for m in ms)
def slots(a,ms):
    s=[a]
    for m in ms: s.append(s[-1]+m+1)
    return s
def tolist(t):
    t=t.lstrip('0')
    if not t.endswith('0'): return None
    bl=[len(x) for x in t[:-1].split('0')]
    if bl[0]%3 or any(x%3!=2 for x in bl[1:]): return None
    return bl[0]//3,[(x-2)//3 for x in bl[1:]]
def main(n):
    random.seed(11); jobs=[]
    for t in range(n):
        pre=random.choice([[1,1,2,0,0],[1,1,2,0],[],[3],[1],[2,2],[0]])
        al=random.choice([[0,1,2,3,4,5,6,7,8],[0,1,1,1,2],[0,0,0,1,2,5],[1,1,1,3,0]])
        jobs.append((random.choice([4,4,1,5,2,3,6,7]),pre+[random.choice(al) for _ in range(random.randint(1,14))]))
    inp=''.join(cells(a,ms)+'110 -\n' for a,ms in jobs)
    out=subprocess.run([os.path.join(HERE,'..','c','wordstep'),M,'C','10000000','1'],input=inp,capture_output=True,text=True).stdout.strip().split('\n')
    c=Counter()
    for (a,ms),o in zip(jobs,out):
        o=o.split(); m=g_model(slots(a,ms))
        if m[0]!='ok': c['scan reaches the left end, machine: '+o[0]]+=1; continue
        r=tolist(o[2][:-6]) if o[0]=='ok' and o[2].endswith('110110') else None
        c['agree' if r is not None and slots(*r)==m[1] else 'DISAGREE']+=1
    for k,v in sorted(c.items()): print(v,k)
    return c['DISAGREE']==0
if __name__=='__main__':
    sys.exit(0 if main(int(sys.argv[1]) if len(sys.argv)>1 else 20000) else 1)
