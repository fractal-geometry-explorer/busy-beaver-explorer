"""Run law for runs of any length, as a finite check (tenth pass). python3 runlaw_proof.py
Carry step: six transitions, each inside one 4-cell token, entering and leaving at its ends.
Entrance: the 24 inner cells and token 0, simulated with the rest of the run replaced by the carry step (an oracle)."""
import sys; sys.path.insert(0,'.')
from fast import INNER
INN=INNER if isinstance(INNER,list) else INNER.split()
M='1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD'.split('_')
T={}
for i,tr in enumerate(M):
    for b in (0,1):
        u=tr[3*b:3*b+3]; T['ABCDEF'[i],b]=None if u[0]=='-' else (u[0],1 if u[1]=='R' else -1,u[2])
def through(w,q,side):
    t=list(w); pos=0 if side=='L' else 3; n=0
    while 0<=pos<=3:
        tr=T[q,int(t[pos])]
        if tr is None: return 'HALT'
        t[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
        if n>100: return 'LOOP'
    return ('R' if pos>3 else 'L',q,''.join(t))
A,B,C='1001','1000','1011'
rules=[((A,'A','L'),('L','D',B)),((B,'A','L'),('L','D',C)),((C,'A','L'),('R','D','0110')),
       ((A,'D','L'),('L','E',A)),((B,'D','L'),('L','E',B)),((C,'D','L'),('L','E',C)),
       (('0110','E','R'),('R','A','0111')),(('0111','D','R'),('L','D',A))]
ok=all(through(*a)==b for a,b in rules)
print('carry step: %d transitions checked:'%len(rules),'OK' if ok else 'FAIL')
# Lemma (induction on the number of C digits at the bottom): a head entering a run of digits d0 d1 ... (low first) from the
# left in state A leaves it to the left in state D with the number increased by 1 (if the run has a digit other than C);
# entering in D it leaves in E with nothing changed.  Proof: d0 in {A,B}: rule 1 or 2.  d0 = C: rule 3 passes on in D,
# the next token bounces it back in E unchanged (rule 4-6), rule 7 sends it on in A with the token 0111, the rest of the
# run is incremented by induction and the head comes back in D, rule 8 turns 0111 into A (digit 0) and goes on left in D.
DIG={A:0,B:1,C:2}
def entrance_all(NB):
    t=list(INN[0]+A); pos=0; st='D'; hits=0; bounce=0; out=[]
    while bounce<NB:
        if pos==len(t):
            if st=='A': hits+=1; st='D'
            elif st=='D': st='E'
            else: raise AssertionError(st)
            pos-=1; continue
        tr=T[st,int(t[pos])]; t[pos]=tr[0]; pos+=tr[1]; st=tr[2]
        if pos==-1:
            assert st=='C'; pos=0; st='D'; bounce+=1; out.append((bounce,hits,''.join(t)))
    return out
from hybrid3 import rundigits, OUT
R=entrance_all(81*3+1)
# the left part (24 inner cells and token 0) is the same after 81 bounces, with 4 more hits into the rest of the run
per=[(R[i][2]==R[i+81][2], R[i+81][1]-R[i][1]) for i in range(81*2)]
print('entrance: left part periodic with period 81 bounces and 4 hits per period:', all(p==(True,4) for p in per))
bad=0
for b,h,s in R[:81*3]:
    B_=b+1                                  # rs2 counts bounces from 1
    e=(2*(B_-1))//27
    d,_=rundigits(e,30)
    pred=INN[(B_-1)%27]+OUT[d[0]]
    num=sum(DIG[OUT[x]]*3**j for j,x in enumerate(d[1:]))
    if s!=pred or h!=num: bad+=1
print('entrance against the excursion rule (inner cells, token 0, number in the rest) over 3 periods: %d of %d differ'%(bad,81*3))
