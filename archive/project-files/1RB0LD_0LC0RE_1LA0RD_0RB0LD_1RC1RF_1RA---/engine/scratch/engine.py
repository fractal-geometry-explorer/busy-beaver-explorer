"""Engine cells 0..2; left of cell 0: a Q2 responder (A/D-call -> returns C); right of cell 2: C-calls -> A or D.
Explore the engine from C on cell 0 over all right answers; report P2 windows and the states/words met."""
import sys, itertools
sys.path.insert(0,'/tmp/w/py')
from rcall import T
def run(w, s, p, answers, maxcalls=6, log=False):
    tape=list(map(int,w)); n=len(tape); k=0; seq=[]
    for step in range(10000):
        if p<0:   # left call
            if s not in 'AD': return ('BADLEFT', s, ''.join(map(str,tape)), seq)
            seq.append('L'+s); s='C'; p=0; continue
        if p>=n:
            if s!='C': return ('BADRIGHT', s, ''.join(map(str,tape)), seq)
            if k>=len(answers): return ('NEED', ''.join(map(str,tape)), seq)
            seq.append('R'+answers[k]); s=answers[k]; k+=1; p=n-1; continue
        c=tape[p]
        if s=='C' and c==0 and p+2<n and tape[p+1] and tape[p+2]: seq.append('P2@%d'%p)
        if (s,c)==('E',1): seq.append('E1@%d'%p)
        tr=T[(s,c)]
        if tr is None: return ('HALT',)
        tape[p]=tr[0]; p+=tr[1]; s=tr[2]
        if p==0 and s=='C' and len(seq)>0 and log: seq.append('|'+''.join(map(str,tape)))
    return ('LOOP',)
# find, for each engine word, what happens until C is back on cell 0 for the first time with the word changed/unchanged
def cycle(w):
    out=[]
    for na in range(0,4):
        for ans in itertools.product('AD',repeat=na):
            r=run(w,'C',0,ans,log=True)
            out.append((ans,r))
    return out
for w in ['010','110','100','000','011','111','001','101']:
    # one "event": from C on cell 0 until C next on cell 0
    res=set()
    for ans in itertools.product('AD',repeat=3):
        tape=list(map(int,w)); s='C'; p=0; k=0; seq=[]; first=True
        for step in range(1000):
            if p==0 and s=='C' and not first: break
            first=False
            if p<0:
                if s not in 'AD': seq.append('BADLEFT'+s); break
                seq.append('L'+s); s='C'; p=0; continue
            if p>=3:
                if s!='C': seq.append('BADRIGHT'+s); break
                seq.append('R'+ans[k]); s=ans[k]; k+=1; p=2; continue
            c=tape[p]
            if s=='C' and c==0 and p+2<3 and tape[p+1] and tape[p+2]: seq.append('P2')
            tr=T[(s,c)]
            if tr is None: seq.append('HALT'); break
            tape[p]=tr[0]; p+=tr[1]; s=tr[2]
        res.add((''.join(map(str,tape)), ' '.join(seq)))
    print(w, sorted(res))
