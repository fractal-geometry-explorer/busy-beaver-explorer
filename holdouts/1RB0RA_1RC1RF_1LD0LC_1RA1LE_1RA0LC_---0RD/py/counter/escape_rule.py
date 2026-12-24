"""When does a marker escape at the unwinding? A 10-state automaton on the ternary digits.

After the last reflection the tape right of the mirror is: 20 cells that depend on x = M mod 27 (M = number of
reflections - 1), then the digits of e = floor(2M/27) as the run shows them (first digit ACB[e mod 3], then
floor(2e/3) in base 3, low digit first; A = 0, B = 1, C = 2). Start in START[x], read the digits from the low end;
the marker escapes through the rest of the block exactly when the automaton ends in state 3.

escape_rule.py learn L     run the machine for every x and every digit word up to L digits (27 * 3^L runs), rebuild the
                           automaton from the futures of the prefixes and compare with the table below
escape_rule.py check A B   run the machine for every M in A..B-1 and compare with the table
escape_rule.py widths A B  the widths A..B of the real run at which the table predicts an escape (first frozen block)
"""
import sys,os,itertools,collections,subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fast import BIN,INNER
from verify2 import rundigits,OUT
from hybrid3 import build
START=[0,0,4,5,0,0,1,8,5,4,5,1,4,4,0,8,4,0,5,0,8,4,5,5,1,1,4]
TRANS=[[0,0,1],[2,3,4],[0,1,2],[3,4,4],[1,2,2],[6,7,7],[4,4,6],[2,2,3],[7,9,1],[4,6,7]]
def predict(x,word):
    s=START[x]
    for d in word: s=TRANS[s]['ABC'.index(d)]
    return s==3
K=12
_Z=None
def zone():
    """the tape beyond the 20 cells at return 1: 149 tokens of the first block, then the rest (taken from a run)"""
    global _Z
    if _Z is None:
        t=build(dict(kind='ext',L='',k=K,C=2**(K+1)-2,Y='1101'*150+'0011101110',n=40))
        o=subprocess.run([BIN+'gsimx',t[:-2]+'111^0','C',str(6*K-4)],capture_output=True,text=True).stdout.split()
        S=o[3][o[3].index('^')+1:]; m=0
        while S[20+4*m:24+4*m]=='1001': m+=1
        _Z=(m,S[20+4*m:])
    return _Z
def oracle(x,word):
    """run the machine from the all-ones counter with this tape on its right; True if a marker ran through the block"""
    m,Z=zone()
    tape='110110'*K+'^'+INNER[x]+''.join(OUT[c] for c in word)+'1001'*(m-len(word))+Z
    p=subprocess.run([BIN+'gsimk',tape,'D','2000000000','100000'],capture_output=True,text=True).stdout.strip().split('\n')[-1].split()
    assert p[0]=='EXT',p[0]
    return int(p[1])>30000        # without an escape the unwinding takes about 4,000 steps here, with one about 134,000
if __name__=='__main__':
    if sys.argv[1]=='learn':
        L=int(sys.argv[2]); esc={}
        for x in range(27):
            for n in range(L+1):
                for w in itertools.product('ABC',repeat=n):
                    if n and w[-1]=='A': continue
                    esc[(x,''.join(w))]=oracle(x,''.join(w))
        E=lambda x,w: esc[(x,w.rstrip('A'))]
        T=L-3; SUF=[''.join(s) for n in range(T+1) for s in itertools.product('ABC',repeat=n)]
        sig=lambda x,w: tuple(E(x,w+s) for s in SUF)
        for J in range(4):
            cl=collections.defaultdict(list)
            for x in range(27):
                for n in range(J+1):
                    for w in itertools.product('ABC',repeat=n): cl[sig(x,''.join(w))].append((x,''.join(w)))
            print('prefixes up to %d digits: %d different futures'%(J,len(cl)))
        nd=sum(len(set(sig(x,w+d) for x,w in ps if len(w)<3))>1 for ps in cl.values() for d in 'ABC')
        bad=sum(predict(x,w)!=v for (x,w),v in esc.items())
        print('runs',len(esc),'escapes',sum(esc.values()),'| transitions that are not determined:',nd,'| table wrong on',bad)
    elif sys.argv[1]=='check':
        a,b=int(sys.argv[2]),int(sys.argv[3]); bad=n=es=0
        for M in range(a,b):
            w=rundigits((2*M)//27)[0]; o=oracle(M%27,w); n+=1; es+=o; bad+=(o!=predict(M%27,w))
        print('runs',n,'escapes',es,'table wrong on',bad)
    else:
        a,b=int(sys.argv[2]),int(sys.argv[3])
        print([k for k in range(a,b+1) if predict((3*2**(k-1)-1)%27,rundigits((2*(3*2**(k-1)-1))//27,149)[0])])
