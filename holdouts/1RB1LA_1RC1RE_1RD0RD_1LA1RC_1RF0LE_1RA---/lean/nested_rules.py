"""Generate Moves.lean: the tables and fixed-size moves behind Nested.lean, the nested counter of
1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA--- (../README.md, section "One nested counter").

usage: python3 nested_rules.py > Moves.lean

* INERT: every inert string of the start tape of the second counter (../py/g2/start.txt) that stands left of a word u
  and a marker, that the packet passes with one word of the block on its left and that the way back rebuilds.  Index 0 is K.
* XS: the strings between a stock and the counter on its left that behave the same way together with the stock.
* the 18 bottoms (found by zone_rules.py).  Moves 2 to 18 need only the last four words of the stock, so they are
  moves of a fixed number of cells.
* the conversion step at the end of a stock.
"""
import re,sys,os
_a=sys.argv; sys.argv=['zone_rules.py','none']
HERE=os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE,'zone_rules.py')).read().replace("\nmain()\n","\n"))
sys.argv=_a
V="111110"
INERT=['a^2 u 1^4 u 1^6 u a 1^6 a 1^8 u^2 a^4 u a u a 1^8 a^2 u 1^6']
XS=['a 1^6 a 1^8 u a^2 u 1^4 a^2 u','a 1^6 a 1^8 a^2 u 1^4 a^2 u','a^4 u a u a 1^8 a^4 u a 1^8 u a^2 u 1^6 u a^2 u 1^4 a^2 u']
def go(start):
    cfg=Config.parse(' '.join(start.split()))
    try: run(M,cfg,lambda c:False,max_moves=400000)
    except TouchContext: pass
    return cfg
def lits(ts): return ''.join(map(str,ts))
def passes(c):
    """the right-hand side after a clean pass to the left, or None"""
    return c.right[10:-1] if c.state==4 and len(c.left)==1 and lits(c.right[:10])=='0000111110' else None
def inert_y(txt):
    c=go(f"L {sp(U)} {sp(cells(txt))} {P} R"); Y=passes(c)
    if Y is None: return None
    b=go(f"L D> {sp(lits(Y))} R")
    return lits(Y) if b.state==3 and len(b.right)==1 and lits(b.left[1:])==cells(txt)+U else None
def find_inert():
    segs=re.split(r' ?u\^\d{2,} ?',open(os.path.join(HERE,'..','py','g2','start.txt')).read().strip())
    for seg in segs[:-1]:
        if 'w^' in seg: continue
        c=cells(seg)
        for m in S:
            if c.endswith(m): c=c[:-len(m)]; break
        else: continue
        if not c.endswith(U): continue        # no word u before the marker: not an item of the model
        c=c[:-6]
        if c and compress(c) not in INERT and inert_y(compress(c)): INERT.append(compress(c))
def lst(c,left): return '['+', '.join('true' if x=='1' else 'false' for x in (c[::-1] if left else c))+']'
def table(name,doc,rows,left):
    out=f"/-- {doc} -/\ndef {name} : Nat → List Bool\n"
    for i,r in enumerate(rows): out+=f"  | {i} => {lst(r,left)}\n"
    return out+"  | _ => []\n\n"
def main2():
    find_inert(); mv=moves(); ths=[]; data=''
    W4=sp(W*4)
    def thm(name,a,b,doc): ths.append(prove(M,name,a,b,doc=doc,count_first=True,max_seg=30,rotate=False)[0])
    data+=table('IL','The inert strings, as they lie left of the head; index 0 is K.',[cells(t) for t in INERT],True)
    data+=table('IY','What the packet leaves of each inert string.',[inert_y(t) for t in INERT],False)
    data+=table('XL','The strings between a stock and the counter on its left.',[cells(t) for t in XS],True)
    bots=[r['B'] for r in mv]
    data+=table('BL','The 18 bottoms: the string between a stock and the lowest item of the live counter.',bots,True)
    for i,t in enumerate(INERT):
        Y=sp(inert_y(t)); c=sp(cells(t))
        thm(f"ink_pass_{i}",f"L {sp(U)} {c} {P} R",f"L {P} {Y} R",f"The packet passes {t}.")
        thm(f"ink_back_{i}",f"L D> {Y} R",f"L {c} {sp(U)} D> R",f"The way back over {t}.")
    for i,r in enumerate(mv):
        if i==0: continue
        B=r['B']
        if r['kind']=='K': st=f"L {W4} {sp(B)} {sp(K)} {P} R"
        elif B.endswith(U): st=f"L {W4} {sp(B[:-6])} {P} R"
        else: st=f"L {W4} {sp(B)} {sp(S[3])} {P} R"
        e=go(st); assert e.state==3 and len(e.right)==1
        thm(f"bot_{i}",st,str(e),f"Bottom {i}: {compress(B)} becomes {compress(r['B2'])}; {r['used']} word(s) of the stock used.")
    ya=[];yc=set()
    for i,t in enumerate(XS):
        st=f"L {sp(U)} {sp(cells(t))} ({W})^m+4 {sp(B0[:-6])} {P} R"; c=go(st); Y=passes(c); assert Y
        k=[j for j,x in enumerate(Y) if isinstance(x,Rep)]; assert len(k)==1 and lits(Y[k[0]].word)=='01111111' and str(Y[k[0]].n)=='m+4'
        ya.append(lits(Y[:k[0]])); yc.add(lits(Y[k[0]+1:]))
        Ys=' '.join(map(str,Y)); thm(f"far_pass_{i}",st,f"L {P} {Ys} R","Bottom 0: the packet crosses the whole stock and the string left of it, with one word of the block there.")
        b=go(f"L D> {Ys} R"); assert b.state==3 and len(b.right)==1
        thm(f"far_back_{i}",f"L D> {Ys} R",str(b),"The way back: the string and the stock are rebuilt, one word of the stock is used, the bottom is number 1.")
    assert len(yc)==1
    data+=table('XY','What the packet leaves of each string left of a stock.',ya,False)
    data+=f"/-- What the packet leaves of bottom 0, right of the swept stock. -/\ndef YC : List Bool := {lst(yc.pop(),False)}\n\n"
    thm("back_v",f"L D> ({V})^n R",f"L ({U})^n D> R","Rightwards in D over a swept block.")
    z=' '.join('0'*12)
    c=go(f"L {sp(U*3)} D> {z} R"); Y=passes(c); assert Y and lits(Y)=='0'*12+'11111110'
    thm("conv_step",f"L {sp(U*3)} D> {z} R",f"L {P} {z} 1 1 1 1 1 1 1 0 R","The conversion at the end of a stock: at the front 0^12 three words u become one swept word w, and a packet leaves to the left.")
    out=rules_file("Machine","H60438",ths,f"Tables and fixed-size moves of the nested counter of {MS}, generated by nested_rules.py; do not edit by hand.")
    out=out.replace("open TM\n","open TM\n\nset_option maxRecDepth 8000\n\n"+data,1)
    sys.stdout.write(out)
    sys.stderr.write(f"{len(INERT)} inert strings, {len(ths)} theorems\n")
main2()
