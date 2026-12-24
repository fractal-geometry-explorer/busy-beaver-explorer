"""Generate Zone.lean: the bottom of the second counter of 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA--- while it feeds
on its stock (../README.md, section "The bottom of the second counter").

usage: python3 zone_rules.py > Zone.lean        (python3 zone_rules.py list   prints the moves only)

Tape, left to right:  ... marker block X  w^m  B  row of the live counter,  with w = a u (a = 10, u = 101011),
X = a 1^6 a 1^8 u a^2 u 1^4 a^2 u, and B the bottom: a short string that changes at every carry out of the row.
A carry reaches the bottom as the packet E> 1000111110 after it passed the lowest item of the row: a marker at digit 3
(a 1^6 a u 1^4) with its block u^n, or the inert string K.  Each move is stated with that item included:
    w^(m+c) B (a 1^6 a u 1^4) u^n  packet   ->   w^(m+c') B' [new items] a^7 u^(n+2) D>
    w^(m+c) B K                    packet   ->   w^(m+c') B' [new items] K u D>
The script finds the moves by running the machine symbolically from the first bottom until the bottoms repeat
(18 moves, 11 words of the stock, two new levels and one K per round) and proves each one in Lean along that run.
In one move of the round the packet does not turn in the bottom: it crosses the whole stock and X and steps the
marker on the far left (bottom_1 for that marker at digit 2, bottom_1_d0 and bottom_1_d1 for digits 0 and 1; at
digit 3 the packet goes on to the left, bottom_1_pass, and bottom_1_back is its way back).
Also here: the inert strings of the oldest levels of the second counter (pass_I5 ... back_I11).
"""
import os,sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
import bbtools.symtm as sy
from bbtools.symtm import Config, Rep, TouchContext, run, prove, rules_file
from bbtools.machine import Machine
sy.MAX_CARRY=16          # crossing a word w of the stock moves a 9-cell word along
MS="1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---"; M=Machine.parse(MS)
U="101011"; A="10"; W=A+U
def cells(s):
    out=''
    for x in s.split():
        k,_,n=x.partition('^'); out+={'u':U,'a':A,'1':'1','0':'0','w':W}[k]*int(n or 1)
    return out
def sp(c): return ' '.join(c)
def compress(c):
    out=[]; i=0
    while i<len(c):
        for k,pat in (('u',U),('a',A)):
            if c.startswith(pat,i): out.append(k); i+=len(pat); break
        else: out.append(c[i]); i+=1
    res=[]
    for k in out:
        if res and res[-1][0]==k: res[-1][1]+=1
        else: res.append([k,1])
    return ' '.join(k if n==1 else f'{k}^{n}' for k,n in res) or '(empty)'
S=[cells(x) for x in ('a^7','a^4 u 1^4','a 1^6 a^4','a 1^6 a u 1^4')]
K=cells('a^2 u 1^4 u 1^6 u a 1^6 a 1^8 u^2 a^4 u a u a 1^8 a^2 u 1^6')
X=cells('a 1^6 a 1^8 u a^2 u 1^4 a^2 u')
P='E> 1 0 0 0 1 1 1 1 1 0'
B0=cells('a 1^12 a^2 u 1^6 u')
C=14
def move(B,kind,far):
    """one carry into bottom B.  far: state the tape left of the stock (needed when the packet crosses it)."""
    left=f"L {sp(S[2])} ({U})^k {sp(X)}" if far else "L"
    item=f"{sp(S[3])} ({U})^n" if kind=='lev' else sp(K)
    start=' '.join(f"{left} ({W})^m+{C} {sp(B)} {item} {P} R".split())
    cfg=Config.parse(start)
    try: run(M,cfg,lambda c:False,max_moves=400000)
    except TouchContext: pass
    if not (cfg.state==3 and len(cfg.right)==1): return None       # the packet went into the left context
    L=cfg.left
    iw=[i for i,t in enumerate(L) if isinstance(t,Rep) and 'm' in str(t.n)]; assert len(iw)==1
    iw=iw[0]; r=(W+W).find(''.join(map(str,L[iw].word))); assert r>=0
    ir=[i for i,t in enumerate(L) if isinstance(t,Rep) and 'n' in str(t.n)]
    lit=''.join(map(str,L[iw+1:(ir[0] if ir else len(L))]))      # cells right of the stock, up to the symbolic block
    used=C-int(str(L[iw].n).replace('m+','').replace('m','0') or 0)
    # the run may write the stock as a rotation x of w:  ..w[:r] x^k  =  ..w^k w[:r]
    if r: lit=W[:r]+lit
    while lit.startswith(W): lit=lit[8:]; used-=1
    if ir:
        ru=(U+U).find(''.join(map(str,L[ir[0]].word)))
        if ru: assert lit.endswith(U[:ru]); lit=lit[:-ru]
        assert lit.endswith(S[0]); lit=lit[:-len(S[0])]
    else:
        assert lit.endswith(K+U); lit=lit[:-len(K+U)]
    items=[]
    while True:
        n=0
        while lit.endswith(U): lit=lit[:-6]; n+=1
        hit=False
        if n>=1:
            for d,sc in enumerate(S):
                if lit.endswith(sc): items.append(f"a marker at digit {d} with a block of {n}"); lit=lit[:-len(sc)]; hit=True; break
            if not hit and lit.endswith(K): items.append("a string K"); lit=lit[:-len(K)]+U*(n-1); hit=True; nextkind='K'
        if not hit: lit+=U*n; break
    return dict(start=start,end=str(cfg),steps=str(cfg.steps),used=used,B2=lit,items=items[::-1],far=far)
def moves():
    out=[]; B,kind=B0,'lev'
    while True:
        r=move(B,kind,False) or move(B,kind,True)
        r.update(B=B,kind=kind); out.append(r)
        B=r['B2']
        if r['items']: kind='K' if r['items'][0]=="a string K" else 'lev'
        if '-v' in sys.argv: sys.stderr.write(f"{len(out)} {kind} {compress(r['B'])} => {compress(B)} {r['items']} used {r['used']}\n")
        if (B==B0 and kind=='lev') or len(out)>40: return out
def far_moves():
    """Move 1 (the packet crosses the stock) for the other digits of the marker on the left: (name, start, end, doc)."""
    out=[]
    tail=f"({W})^m+{C} {sp(B0)} {sp(S[3])} ({U})^n {P} R"
    for d in (0,1):
        start=' '.join(f"L {sp(S[d])} ({U})^k {sp(X)} {tail}".split()); cfg=Config.parse(start)
        try: run(M,cfg,lambda c:False,max_moves=400000)
        except TouchContext: pass
        assert cfg.state==3 and len(cfg.right)==1
        out.append((f"bottom_1_d{d}",start,str(cfg),f"Bottom move 1 with the marker on the far left at digit {d}: the packet crosses the stock and the string X, the marker turns it (digit {d+1}), one word of the stock is used."))
    # digit 3: the packet goes on to the left with one word of the block there
    start=' '.join(f"L {sp(U)} {sp(S[3])} ({U})^k {sp(X)} {tail}".split()); cfg=Config.parse(start)
    try: run(M,cfg,lambda c:False,max_moves=400000)
    except TouchContext: pass
    assert cfg.state==4 and len(cfg.left)==1 and [str(t) for t in cfg.right[:10]]==list('0000111110')
    Y=' '.join(str(t) for t in cfg.right[10:-1])
    out.append(("bottom_1_pass",start,f"L {P} {Y} R","Bottom move 1 with the marker on the far left at digit 3, first half: the packet crosses the stock, the string X, the block and its marker, and goes on to the left with one word of the next block."))
    start=f"L D> {Y} R"; cfg=Config.parse(start)
    try: run(M,cfg,lambda c:False,max_moves=400000)
    except TouchContext: pass
    assert cfg.state==3 and len(cfg.right)==1, cfg
    out.append(("bottom_1_back",start,str(cfg),"Second half: the way back over what the first half left, up to the lowest marker of the live counter; the marker on the far left is then at digit 0 and the bottom is the same as after bottom_1."))
    return out
OLD={'I5':'a^2 u 1^4 u 1^6 u a 1^6 a 1^8 u^2 a^4 u a u a 1^8','I6':'a 1^6 a u a 1^8 u^2 a 1^6 a 1^8 u',
     'I7':'a 1^6 a 1^8 a^2 u 1^6 u','I8':'a^4 u a 1^8 u^2 a 1^6 a 1^8 u^2 a 1^6 a 1^8',
     'I11':'a^2 u 1^6 a 1^6 a 1^8 u^2 a 1^6 a 1^6 u 1^6 u'}
def inert_moves():
    """The inert strings before the markers of levels 5, 6, 7, 8 and 11 of the second counter (py/g2/start.txt; the
    younger levels have K or nothing): the packet passes each with one word of the block on the left, and the way
    back gives the string and the word again.  (name, start, end, doc)."""
    out=[]
    for name,txt in OLD.items():
        start=f"L {sp(U)} {sp(cells(txt))} {P} R"; cfg=Config.parse(start)
        try: run(M,cfg,lambda c:False,max_moves=400000)
        except TouchContext: pass
        assert cfg.state==4 and len(cfg.left)==1 and [str(t) for t in cfg.right[:10]]==list('0000111110')
        Y=' '.join(str(t) for t in cfg.right[10:-1])
        out.append((f"pass_{name}",start,f"L {P} {Y} R",f"The packet passes the inert string {name} = {txt} with one word of the block on its left."))
        start=f"L D> {Y} R"; cfg=Config.parse(start)
        try: run(M,cfg,lambda c:False,max_moves=400000)
        except TouchContext: pass
        assert cfg.state==3 and len(cfg.right)==1 and ''.join(str(t) for t in cfg.left[1:])==cells(txt)+U
        out.append((f"back_{name}",start,str(cfg),f"The way back over what the pass of {name} left: {name} and one word u."))
    return out
def main():
    mv=moves()
    if sys.argv[1:]==['list']:
        for i,r in enumerate(mv,1):
            print(i,'|',r['kind'],'|',compress(r['B']),'=>',compress(r['B2']),'| new:',', '.join(r['items']) or '-','| words used',r['used'],'| steps',r['steps'],'| crosses the stock' if r['far'] else '')
        print('words used in one round:',sum(r['used'] for r in mv))
        for name,a,b,doc in far_moves()+inert_moves(): print(name,'|',doc)
        return
    ths=[]
    for i,r in enumerate(mv,1):
        doc=(f"Bottom move {i} of {len(mv)}: the bottom {compress(r['B'])}, reached by the packet through "
             +("a marker at digit 3 with its block" if r['kind']=='lev' else "the inert string K")
             +f", becomes {compress(r['B2'])}"+(f"; new: {', '.join(r['items'])}" if r['items'] else "")
             +f"; {r['used']} word(s) of the stock used."
             +(" Here the packet crosses the whole stock and the string X and steps the marker on the far left from digit 2 to digit 3." if r['far'] else ""))
        try: ths.append(prove(M,f"bottom_{i}",r['start'],r['end'],doc=doc,count_first=True,max_seg=30,rotate=False)[0])
        except Exception as e:
            sys.stderr.write(f"FAIL bottom_{i}: {type(e).__name__} {str(e)[:300]}\n"); raise
    for name,a,b,doc in far_moves()+inert_moves():
        ths.append(prove(M,name,a,b,doc=doc,count_first=True,max_seg=30,rotate=False)[0])
    out=rules_file("Machine","H60438",ths,f"Bottom moves of the second counter of {MS}, generated by zone_rules.py; do not edit by hand.")
    # one word of the stock is crossed in 70 steps, proved by one rfl: deeper than Lean's default recursion limit
    sys.stdout.write(out.replace("open TM\n","open TM\n\nset_option maxRecDepth 8000\n",1))
main()
