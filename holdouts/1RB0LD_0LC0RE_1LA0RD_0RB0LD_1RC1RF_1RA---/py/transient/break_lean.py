"""Generate lean/Break.lean: the break table of an overflow cascade (README "The overflow of a whole chain").

Each lemma is one region (digit 1 `1010`, multiplier `110`) in front of a tape whose break script answers D, F or C.
The proof is written by simulating the machine on the region's cells with the tapes behind kept abstract: every
step between calls is a `rfl` block, every call into an abstract tape comes from a hypothesis (a break script, Q0
or Q2 calls), and the alternatives of a Q0 call become `rcases` branches.

    python3 break_lean.py    # writes ../../lean/Break.lean
"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import cascade_auto as ca
T=ca.T
def bexp(cells,base):
    s=base
    for c in reversed(cells): s='cons %s (%s)'%('true' if c else 'false',s)
    return s
class G:
    def __init__(s): s.n=0; s.lines=[]
    def fresh(s,p): s.n+=1; return '%s%d'%(p,s.n)
class Prov:
    """call providers: dict base -> dict state -> handler(gen, Rexpr, indent) -> list of (pre_lines, term, cells, newbase)"""
    def __init__(s): s.p={}
    def add(s,base,state,alts): s.p.setdefault(base,{})[state]=alts
def cfg(left,lbase,right,state):
    return '⟨%s, %s, .%s⟩'%(bexp(left,lbase),bexp(right,'R'),state)
def run(g,prov,left,lbase,right,state,ind,chain,finish):
    """emit lines into g.lines; on completion call finish(ind, chain, left, lbase, state)"""
    left=list(left); right=list(right); n=0
    start=cfg(left,lbase,right,state)
    while True:
        if not right:   # head on R: the call is over
            if n:
                h=g.fresh('h'); g.lines.append(ind+'have %s : steps %d %s = some %s := rfl'%(h,n,start,cfg(left,lbase,right,state)))
                chain=chain+[h]
            return finish(ind,chain,left,lbase,state)
        tr=T[(state,right[0])]
        if tr is None: raise Exception('halt')
        w,mv,ns=int(bool(tr[0])),tr[1],tr[2]
        if mv==1:
            left=[w]+left; right=right[1:]; state=ns; n+=1
        else:
            if left:
                right=[left[0],w]+right[1:]; left=left[1:]; state=ns; n+=1
            else:
                # call into lbase in state ns with right cells [w]+right[1:]
                n+=1
                Rc=[w]+right[1:]
                Rexp=bexp(Rc,'R')
                h=g.fresh('h')
                g.lines.append(ind+'have %s : steps %d %s = some ⟨tail (%s), cons ((%s) 0) (%s), .%s⟩ := rfl'%(h,n,start,lbase,lbase,Rexp,ns))
                chain=chain+[h]
                alts=prov.p.get(lbase,{}).get(ns)
                if alts is None: raise Exception('no provider for call %s into %s'%(ns,lbase))
                alts=alts(g,Rexp,ind)
                if len(alts)==1:
                    pre,term,cells,nb,ans=alts[0]
                    for l in pre: g.lines.append(ind+l)
                    c=g.fresh('c'); g.lines.append(ind+'obtain ⟨%s, %s⟩ := %s'%(g.fresh('n'),c,term))
                    return run(g,prov,cells,nb,Rc,ans,ind,chain+[c],finish)
                else:
                    head,branches=alts[1],alts[2]
                    g.lines.append(ind+head)
                    for (pre,term,cells,nb,ans,comment) in branches:
                        g.lines.append(ind+'· -- '+comment)
                        for l in pre: g.lines.append(ind+'  '+l)
                        c=g.fresh('c'); g.lines.append(ind+'  obtain ⟨%s, %s⟩ := %s'%(g.fresh('n'),c,term))
                        run(g,prov,cells,nb,Rc,ans,ind+'  ',chain+[c],finish)
                    return
def chainexpr(chain):
    e=chain[0]
    for c in chain[1:]: e='sx (%s) %s'%(e,c)
    return e
# ---- providers
def q0_fact(prov,base,fact,nxt,g0):
    """fact : Q0 base nxt"""
    def onD(g,R,ind): return [([],'%s.1 (%s)'%(fact,R),[],base,'B')]
    def onC(g,R,ind):
        a=g.fresh('a'); b=g.fresh('b'); lm=g.fresh('Lm')
        # second C into lm handled by registering provider for lm
        prov.add(lm,'C',lambda g2,R2,ind2:[([],'%s (%s)'%(b,R2),[],nxt,'E')])
        return ['branch','rcases %s.2 with %s | ⟨%s, %s, %s⟩'%(fact,a,lm,a,b),
                [([],'%s (%s)'%(a,R),[],nxt,'E','the C-call returns E'),
                 ([],'%s (%s)'%(a,R),[],lm,'B','the C-call returns B, then a second C-call returns E')]]
    prov.add(base,'D',onD); prov.add(base,'C',onC)
def q2_fact(prov,base,fact,nxt):
    prov.add(base,'A',lambda g,R,ind:[([],'%s.1 (%s)'%(fact,R),[],nxt,'C')])
    prov.add(base,'D',lambda g,R,ind:[([],'%s.2 (%s)'%(fact,R),[],nxt,'C')])
def q0d_fact(prov,base,fact,nxt):
    prov.add(base,'D',lambda g,R,ind:[([],'%s.1 (%s)'%(fact,R),[],base,'B')])
    prov.add(base,'C',lambda g,R,ind:[([],'%s.2 (%s)'%(fact,R),[],nxt,'D')])
def brk_fact(prov,base,fact,xcells,xbase,a):
    prov.add(base,'D',lambda g,R,ind:[([],'%s.1 (%s)'%(fact,R),[],base,'B')])
    prov.add(base,'C',lambda g,R,ind:[([],'%s.2 (%s)'%(fact,R),list(xcells),xbase,a)])

def cells_of(word): return [int(c) for c in reversed(word)]   # word as written -> nearest-first
def lemma(name,doc,region,binders,setup,provs,result):
    """result: 'brk' or 'q0'. provs: function(prov) registering providers. returns lean text"""
    W=cells_of(region)
    out=[]
    def do_call(state):
        g=G(); g.lines=[]; prov=Prov(); provs(prov)
        finals=[]
        def fin(ind,chain,left,lbase,st):
            finals.append((tuple(left),lbase,st))
            g.lines.append(ind+'exact ⟨_, %s⟩'%chainexpr(chain))
        run(g,prov,W[1:],'L',[W[0]],state,'    ',[],fin)
        return g.lines,finals
    dl,df=do_call('D')
    assert all(f==(tuple(W),'L','B') for f in df),(name,df)
    cl,cf=do_call('C')
    assert len(set(cf))==1,(name,cf)
    left,base,ans=cf[0]
    W2=bexp(list(left),base)
    second=None
    if result=='brk':
        concl='Brk .%s (%s) (%s)'%(ans,bexp(W,'L'),W2); ref='refine ⟨?_, ?_⟩'
    else:
        if ans=='E': concl='Q0 (%s) (%s)'%(bexp(W,'L'),W2); ref='refine ⟨?_, Or.inl ?_⟩'
        else: raise Exception((name,'q0 answer',ans))
    txt=['/-- %s -/'%doc,'theorem %s %s :\n    %s := by'%(name,binders,concl)]
    txt+=['  '+l for l in setup]
    txt.append('  '+ref)
    for lines in (dl,cl):
        txt.append('  · show Call _ _ _ _'); txt.append('    intro R')
        txt+=lines
    return '\n'.join(txt)+'\n',ans,W2
T6={0:'0010',1:'1010'}
L=[]
L.append(lemma('bk_d_one','A digit 1 `1010` in front of a tape whose break answers D: the break passes up as D, the digit becomes `0010`.',
  '1010','(L X : Tape) (h : Brk .D L X)',[],lambda p: brk_fact(p,'L','h',[],'X','D'),'brk'))
for a in 'FC':
    def pv(p,a=a):
        brk_fact(p,'L','h',[],'X',a); q2_fact(p,'X','q1','X1'); q2_fact(p,'X1','q2','X2')
    L.append(lemma('bk_%s_one'%a.lower(),'A digit 1 in front of a tape whose break answers %s: two Q2 calls into the broken tape, the break passes up as D, the digit becomes the Q0d multiplier `1010`.'%a,
      '1010','(L X X2 : Tape) (h : Brk .%s L X) (hq : Pn Q2 2 X X2)'%a,['obtain ⟨X1, q1, q2⟩ := pn2 hq'],pv,'brk'))
for b in (0,1):
    L.append(lemma('bk_d_t1_t6_%d'%b,'`110` straight on a broken tape whose first row is `%s`: the pair re-reads as `001`/`101` and `1010`, answering D.'%T6[b],
      '110','(L X : Tape) (h : Brk .D L (%s))'%bexp(cells_of(T6[b]),'X'),[],lambda p,b=b: brk_fact(p,'L','h',cells_of(T6[b]),'X','D'),'brk'))
L.append(lemma('bk_d_t1_t7','`110` straight on a broken tape whose first row is the multiplier `1010`.',
  '110','(L X : Tape) (h : Brk .D L (%s))'%bexp(cells_of('1010'),'X'),[],lambda p: brk_fact(p,'L','h',cells_of('1010'),'X','D'),'brk'))
def pv1(p,a,post):
    q0_fact(p,'L','q','L1',None); brk_fact(p,'L1','h',[],'X',a)
    if post: q2_fact(p,'X','r1','X1'); q2_fact(p,'X1','r2','X2')
def pv2(p,a,post):
    q0_fact(p,'L','q1','L1',None); q0_fact(p,'L1','q2','L2',None); brk_fact(p,'L2','h',[],'X',a)
    if post: q2_fact(p,'X','r1','X1'); q2_fact(p,'X1','r2','X2')
L.append(lemma('bk_d_t1_1','`110` whose second call breaks with D.','110','(L L1 X : Tape) (hp : Pn Q0 1 L L1) (h : Brk .D L1 X)',
  ['have q := pn1 hp'],lambda p: pv1(p,'D',False),'brk'))
L.append(lemma('bk_d_t1_2','`110` whose third call breaks with D.','110','(L L2 X : Tape) (hp : Pn Q0 2 L L2) (h : Brk .D L2 X)',
  ['obtain ⟨L1, q1, q2⟩ := pn2 hp'],lambda p: pv2(p,'D',False),'brk'))
L.append(lemma('ab_f_t1_0','`110` whose first call breaks with F absorbs the break: the junction.','110','(L X : Tape) (h : Brk .F L X)',
  [],lambda p: brk_fact(p,'L','h',[],'X','F'),'q0'))
L.append(lemma('ab_c_t1_0','`110` whose first call breaks with C absorbs the break after one Q2 call.','110','(L X X1 : Tape) (h : Brk .C L X) (hq : Pn Q2 1 X X1)',
  ['have r1 := pn1 hq'],lambda p: (brk_fact(p,'L','h',[],'X','C'), q2_fact(p,'X','r1','X1')),'q0'))
for a in 'FC':
    L.append(lemma('ab_%s_t1_1'%a.lower(),'`110` whose second call breaks with %s absorbs the break after two Q2 calls.'%a,'110',
      '(L L1 X X2 : Tape) (hp : Pn Q0 1 L L1) (h : Brk .%s L1 X) (hq : Pn Q2 2 X X2)'%a,
      ['have q := pn1 hp','obtain ⟨X1, r1, r2⟩ := pn2 hq'],lambda p,a=a: pv1(p,a,True),'q0'))
    L.append(lemma('bk_%s_t1_2'%a.lower(),'`110` whose third call breaks with %s.'%a,'110',
      '(L L2 X X2 : Tape) (hp : Pn Q0 2 L L2) (h : Brk .%s L2 X) (hq : Pn Q2 2 X X2)'%a,
      ['obtain ⟨L1, q1, q2⟩ := pn2 hp','obtain ⟨X1, r1, r2⟩ := pn2 hq'],lambda p,a=a: pv2(p,a,True),'brk'))
L.append(lemma('jn_q0','The junction `110` in front of a Q2 tape is a Q0 digit holding 3: one Q0 call makes two Q2 calls and leaves `000`.','110',
  '(L X2 : Tape) (hq : Pn Q2 2 L X2)',['obtain ⟨X1, r1, r2⟩ := pn2 hq'],lambda p: (q2_fact(p,'L','r1','X1'), q2_fact(p,'X1','r2','X2')),'q0'))
HEAD = "import Machine\nimport ChainRules\nimport Chain\nimport Overflow\nimport ReType\nimport ReChain\n\n/-!\n# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: the break table (generated by py/transient/break_lean.py)\n\nWhen an overflow's carry runs off the far end of the chain, the call that went furthest comes back with an\nabnormal answer (D, F or C instead of E), and that answer travels back toward the engine region by region. Each\nlemma here is one entry of the table: a region (digit 1 `1010`, or the multiplier `110` with 0, 1 or 2 normal\ncalls before the one that breaks) in front of a tape whose break script answers `a`; the result is either a break\nscript with a new answer in front of a re-typed tape, or a normal Q0 call (the break is absorbed). Words are written\nas on the tape; the cell next to the head is the last one. Kernel only.\n-/\n\nnamespace H122751\n\nopen TM\n\n/-- A break script: a D-call that changes nothing and returns B, then a C-call that returns `a` (for Q0 an\nabnormal answer when `a` is not E or B) and leaves `X`. -/\ndef Brk (a : St) (L X : Tape) : Prop := Call L .D L .B ∧ Call L .C X a\n\ntheorem pn1 {P : Tape → Tape → Prop} {L L' : Tape} (h : Pn P 1 L L') : P L L' := by\n  obtain ⟨L1, h1, h2⟩ := h\n  have h2' : L1 = L' := h2\n  subst h2'; exact h1\n\ntheorem pn2 {P : Tape → Tape → Prop} {L L' : Tape} (h : Pn P 2 L L') : ∃ L1, P L L1 ∧ P L1 L' := by\n  obtain ⟨L1, h1, L2, h2, h3⟩ := h\n  have h3' : L2 = L' := h3\n  subst h3'\n  exact ⟨L1, h1, h2⟩\n\n"
out = os.path.join(here, '..', '..', 'lean', 'Break.lean')
with open(out, 'w') as f:
    f.write(HEAD + '\n'.join(t for t, ans, w2 in L) + '\nend H122751\n')
print('wrote', out, len(L), 'lemmas')
