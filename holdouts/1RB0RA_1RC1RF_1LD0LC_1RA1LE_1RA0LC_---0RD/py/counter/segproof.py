"""Segment simulator (eleventh pass): a stall run entry by entry as a finite system.
Segment simulator: a tape of literal cells and symbolic blocks, each block replaced by a lemma.
  ['pass', w, n]  n copies of a 4-cell word w, entered only where (w, state, direction) is a strict translated cycle
  ['run', v, n]   a run of n digit tokens 1001/1000/1011 holding v (run law): from the left in A one hit (back in D),
                  in D back in E; while v == 0 it is also the pass block 1001
  ['bin', v, k]   k binary digit tokens 100110/110110 holding v, high digit first (counter step): from the right in C,
                  v+1 and back to the right in D
  ['plain', v, n] a plain base-3 number in the other alignment (0110/0010/1110), the lowest digit kept literal:
                  from the left in B, v+1 and back in E if the lowest digit was 1, else in C
Each rule is a step of lemmas.py, proved there for any length. Anything else raises Fail: the stage is then not covered.
If the literal cells repeat after some entries, the stage's law (count and numbers growing by fixed amounts per period)
holds for every length of every block and number, as long as no number or counter fills."""
import re
M='1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD'.split('_')
T={}
for i,tr in enumerate(M):
    for b in (0,1):
        u=tr[3*b:3*b+3]; T['ABCDEF'[i],b]=None if u[0]=='-' else (u[0],1 if u[1]=='R' else -1,u[2])
_TC={}
def tcycle(w,q,d):
    k=(w,q,d)
    if k in _TC: return _TC[k]
    t=list(w); pos=0 if d>0 else 3; st=q; n=0; r=None
    while 0<=pos<=3 and n<=64:
        tr=T[st,int(t[pos])]
        if tr is None: break
        t[pos]=tr[0]; pos+=tr[1]; st=tr[2]; n+=1
    if ((d>0 and pos==4) or (d<0 and pos==-1)) and st==q: r=''.join(t)
    _TC[k]=r; return r
class Fail(Exception): pass
PEELING=False
END=1
PEEL=[0]
def peel(segs,si):
    """make the lowest digit of number block segs[si] literal (it joins the literal on its left)"""
    s=segs[si]
    if s[0]=='run': tok={0:'1001',1:'1000',2:'1011'}[s[1]%3]
    elif s[0]=='plain': tok={0:'0110',1:'0010',2:'1110'}[s[1]%3]
    else: raise Fail('cannot peel '+s[0])
    if s[2]<=1: raise Fail('peeled a whole number')
    s[1]//=3; s[2]-=1; segs[si-1][1].extend(tok); PEEL[0]+=1
def step_block(s,side,st):
    """head enters block s from side ('L'/'R') in state st: returns (exit side, state)"""
    if s[0]=='run':
        if side=='L' and st=='A':
            if s[1]+1>=3**s[2]: raise Fail('run full')
            s[1]+=1; return 'L','D'
        if side=='L' and st=='D': return 'L','E'
        if s[1]==0:
            w=tcycle('1001',st,1 if side=='L' else -1)
            if w is None: raise Fail('run v=0 entered from %s in %s'%(side,st))
            s[:]=['pass',w,s[2]]; return ('R' if side=='L' else 'L'),st
        raise Fail('run v=%d entered from %s in %s'%(s[1],side,st))
    if s[0]=='pass':
        if s[1]=='1001' and side=='L' and st in 'AD' and s[3:4]!=['plain']:
            s[:]=['run',0,s[2]]; return step_block(s,side,st)
        if s[1]=='0110' and side=='L' and st=='B':
            s[:]=['plain',0,s[2]]; return step_block(s,side,st)
        w=tcycle(s[1],st,1 if side=='L' else -1)
        if w is None: raise Fail('block %s entered from %s in %s'%(s[1],side,st))
        s[1]=w; return ('R' if side=='L' else 'L'),st
    if s[0]=='plain':
        if side=='L' and st=='B':
            if s[1]+1>=3**s[2]: raise Fail('plain number full')
            d0=s[1]%3; s[1]+=1; return 'L',('E' if d0==1 else 'C')
        if s[1]==0:
            w=tcycle('0110',st,1 if side=='L' else -1)
            if w is None: raise Fail('plain v=0 entered from %s in %s'%(side,st))
            s[:]=['pass',w,s[2]]; return ('R' if side=='L' else 'L'),st
        raise Fail('plain v=%d entered from %s in %s'%(s[1],side,st))
    if s[0]=='bin':
        if side=='R' and st=='C':
            if s[1]+1>=2**s[2]: raise Fail('binary counter full')
            s[1]+=1; return 'R','D'
        raise Fail('binary counter entered from %s in %s'%(side,st))
def forward(segs,si,side,st):
    """a full number hit from the left passes the hit on to the next segment and becomes 0 (run law: probe in D, then
    hit in A, back in D; plain: hit in B, back in C or E, then back in C). Returns (exit side, state) or None."""
    s=segs[si]
    if side!='L' or si+1>=len(segs) or segs[si+1][0]!='lit': return None
    def sub(q):
        a,b,q2=run(segs[si+1:],0,0,q,lambda *x:False)
        if a>=0: raise Fail('a carry out of a number ran to the right end')
        return q2
    if s[0]=='run' and st=='A' and s[1]==3**s[2]-1:
        if sub('D')!='E': raise Fail('carry out of a run: probe not answered in E')
        if sub('A')!='D': raise Fail('carry out of a run: hit not answered in D')
        s[1]=0; return 'L','D'
    if s[0]=='plain' and st=='B' and s[1]==3**s[2]-1:
        q=sub('B')
        if q not in ('C','E'): raise Fail('carry out of a plain number answered in '+q)
        s[1]=0; return 'L','C'
    return None
def run(segs,si,pos,st,stop,maxsteps=10**7):
    """head on cell pos of literal segment si in state st; run until stop(si,pos,st) holds after a move, or the head
    leaves the tape segments (returns si = -1 or len(segs))"""
    n=0
    while True:
        n+=1
        if n>maxsteps: raise Fail('LOOP')
        cells=segs[si][1]
        tr=T[st,int(cells[pos])]
        if tr is None: raise Fail('HALT')
        cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]
        while not (0<=pos<len(segs[si][1])):
            go='R' if pos>=len(segs[si][1]) else 'L'
            si+=1 if go=='R' else -1
            if si<0 or si>=len(segs): return si,None,st
            if segs[si][0]!='lit':
                full=forward(segs,si,'L' if go=='R' else 'R',st)
                if full is not None:
                    go,st=full; si+=1 if go=='R' else -1
                    if si<0 or si>=len(segs): return si,None,st
                    pos=0 if go=='R' else len(segs[si][1])-1; continue
                try: go,st=step_block(segs[si],'L' if go=='R' else 'R',st)
                except Fail:
                    if not (PEELING and go=='R' and segs[si][0] in ('run','plain')): raise
                    peel(segs,si); si-=1; pos=len(segs[si][1])-4; continue
                si+=1 if go=='R' else -1
                if si<0 or si>=len(segs): return si,None,st
                if segs[si][0]!='lit': raise Fail('two blocks side by side')
            pos=0 if go=='R' else len(segs[si][1])-1
        if stop(si,pos,st): return si,pos,st
def parse(t):
    """segments of a tape string (no ^): binary counter digits after an optional 10110, runs of at least 10 copies of
    1101 or 1001"""
    segs=[]; i=0
    m=re.match(r'(10110|)((?:1[01]0110)+)',t)
    if m and len(m.group(2))>=12:
        if m.group(1): segs.append(['lit',list(m.group(1))])
        d=m.group(2); v=int(''.join('1' if d[j+1]=='1' else '0' for j in range(0,len(d),6)),2)
        segs.append(['bin',v,len(d)//6]); i=m.end()
    cur=i
    for mm in re.finditer(r'(?:1101){10,}|(?:1001){10,}',t[i:]):
        a=i+mm.start(); b=i+mm.end()
        w=t[a:a+4]; e_=END if w!='1001' else 0
        a+=4*e_; b-=4*END                       # the end copies of a passed block stay literal: their crossings can differ
        segs.append(['lit',list(t[cur:a])])
        w=t[a:a+4]; segs.append(['run',0,(b-a)//4] if w=='1001' else ['pass',w,(b-a)//4]); cur=b
    segs.append(['lit',list(t[cur:])])
    return segs

PT={'0110':0,'0010':1,'1110':2}
def parse_plain(t):
    """like parse, but each 1001 run is read in the other alignment (copies of 0110 two cells later), extended to the
    left over plain base-3 digits 0110/0010/1110: one plain number, low digit first"""
    segs=parse(t)
    out=[]
    for s in segs:
        if s[0]=='run' and out and out[-1][0]=='lit':
            lit=out[-1][1]; n=s[2]
            # the run's cells: '1001'*n; shifted by 2: '10' + '0110'*(n-1) + '01'
            tail=['0','1']; lit=lit+['1','0']
            digs=[]
            while len(lit)>=4 and ''.join(lit[-4:]) in PT: digs.insert(0,''.join(lit[-4:])); lit=lit[:-4]
            if not any(PT[d] for d in digs): out.append(s); continue   # no nonzero plain digit in front: keep it a run
            lit=lit+list(digs[0]); digs=digs[1:]       # the lowest digit stays literal (it is handled like token 0)
            v=0
            for d in reversed(digs): v=3*v+PT[d]
            out[-1]=['lit',lit]; out.append(['plain',v,len(digs)+n-1]); out.append(['lit',tail]); continue
        if s[0]=='lit' and out and out[-1][0]=='lit': out[-1]=['lit',out[-1][1]+s[1]]; continue
        out.append(s)
    return out
