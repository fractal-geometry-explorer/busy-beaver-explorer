from sim import parse
from mlist import mlist
from tok import rle
M='1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---'
PT={}
def body(ml): return ''.join('01'*x+'1' for x in ml)
def half(ml, m=M, g=6, maxsteps=10**7, tail='', st='A'):
    """Enter with A> at left of body (L-form list ml, after a guard prefix of g counter stretches in R-form '100'),
    run until head first moves left of the body start. Return (state, guard cells, body tokens, steps)."""
    if m not in PT: PT[m]=parse(m)
    T=PT[m]
    pre='100'*g
    tape=[int(c) for c in pre+body(ml)+tail]+[0]*400
    b0=len(pre); pos=b0; s='ABCDEF'.index(st)
    for k in range(maxsteps):
        if pos<b0:
            return ('ABCDEF'[s], ''.join(map(str,tape[b0-6:b0])), rle(mlist(''.join(map(str,tape[b0:])).rstrip('0'))), k)
        if pos>=len(tape)-2: tape+=[0]*400
        t=T[(s,tape[pos])]
        if t is None: return ('HALT',k)
        tape[pos]=t[0];pos+=t[1];s=t[2]
    return ('TIMEOUT',)
if __name__=='__main__':
    import sys
    for a in sys.argv[1:]:
        print(a,'=>',half(eval(a)))
