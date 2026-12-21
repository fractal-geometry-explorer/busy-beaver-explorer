# Grammar: c HEAD (X^{>=2} SEP)* X^{>=2} TAIL ; TAIL = (Y | TF)* '13' with no TF TF adjacency ; also ONLY words.
import sys,json
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/py'); import stack
cfg=json.load(open(sys.argv[1])); VMAX=9
TOKS=[]   # (string, kind)
for s in cfg['H']:
    if s: TOKS.append((s,'H'))
for s in cfg['S']: TOKS.append((s,'S'))
for s in cfg['TF']: TOKS.append((s,'TF'))
TOKS.append(('13','X')); TOKS.append(('14','Y'))
CS=cfg['c']
# boundary states: ('h',) after c expecting head; ('b',g) body with g X's since last sep (cap 2); ('t',last) tail; ('e',) after final 13 of tail
def allowed(b,kind):
    if b[0]=='h': return ('b',0) if kind=='H' else None
    if b[0]=='n': return (('b',2) if b[1]<=1 else ('n',b[1]-1)) if kind=='X' else None
    if b[0]=='b':
        g=b[1]
        if kind=='X': return ('b',min(2,g+1))
        if kind=='S': return ('b',0) if g>=2 else None
        if kind in('Y','TF'): return ('t',kind) if g>=2 else None
        return None
    if b[0]=='t':
        if kind=='Y': return ('t','Y')
        if kind=='TF': return ('t','TF') if b[1]!='TF' else None
        if kind=='X': return ('e',)
        return None
    return None
def nfa_step(states,x):
    out=set()
    for st in states:
        if st[0]=='c':
            if x in CS: out.add(('h',) if x in (1,4) else ('n',cfg.get('need',3)))
            continue
        if st[0]=='in':
            _,ti,pos,nb=st; s=TOKS[ti][0]
            if x!='$' and s[pos]==str(x):
                out.add(nb if pos+1==len(s) else ('in',ti,pos+1,nb))
            continue
        # boundary; epsilon: empty head
        bs=[st]
        if st[0]=='h': bs.append(('b',0))
        for b in bs:
            if x=='$':
                if b[0]=='b' and b[1]>=2: out.add(('acc',))   # word ends with X^{>=2}
                if b[0]=='e': out.add(('acc',))
                continue
            for ti,(s,kind) in enumerate(TOKS):
                if s[0]!=str(x): continue
                nb=allowed(b,kind)
                if nb is None: continue
                if kind=='H': nb=('b',0)
                out.add(nb if len(s)==1 else ('in',ti,1,nb))
    return frozenset(out)
