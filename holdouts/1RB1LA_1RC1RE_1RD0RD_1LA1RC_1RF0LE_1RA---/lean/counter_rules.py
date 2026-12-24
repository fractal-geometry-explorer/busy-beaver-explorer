"""Generate Counter.lean: the moves of one trip of the base-4 counter of 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---
(../README.md, sections "Exact growth" and "The second counter"), proved along the symbolic run
(tools/py/bbtools/symtm.py).

usage: python3 counter_rules.py > Counter.lean

Words: u = 101011, v = 111110 (a swept u), a = 10.  The packet is `E> 1000111110`, twelve steps after
`a 1^6 D> 0 0`.  A checkpoint is `... a 1^7 A> 1 1`: the head has just written the new last 1 and stepped left.
Marker sets S (lower markers), T (top marker, first counter), T2 (top marker, second counter); digits 0..3.
phi(X) is X with u -> v and a -> 11: what a marker at digit 0 looks like while the head is left of it.
"""
import os,sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove, rules_file
M="1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---"
U="101011"; V="111110"; A="10"
def w(s):
    out=[]
    for x in s.split():
        k,_,n=x.partition('^'); n=int(n or 1)
        out.append({'u':U,'v':V,'a':A,'1':'1','0':'0'}[k]*n)
    return ' '.join(' '.join(o) for o in out)
def phi(s):
    out=[]
    for x in s.split():
        k,_,n=x.partition('^'); n=int(n or 1)
        out.append({'u':V,'a':'11'}[k]*n)
    return ' '.join(' '.join(o) for o in out)
SETS={'S':['a^7','a^4 u 1^4','a 1^6 a^4','a 1^6 a u 1^4'],
      'T':['a^4 u a^4','a^4 u a u 1^4','a^2 u 1^4 a^5','a^2 u 1^4 a^2 u 1^4'],
      'T2':['a u a^4','a u a u 1^4','a 1^6 a^5','a 1^6 a^2 u 1^4']}
P='E> 1 0 0 0 1 1 1 1 1 0'
R=[]
R.append(("sweep",f"L ({U})^n {P} R",f"L {P} ({V})^n R","The packet E> 1000111110 (twelve steps after a 1^6 D> 0 0) crosses a block of n words u leftwards, each u becoming 111110 behind it."))
R.append(("start",f"L {w('u a 1^7')} A> 1 1 Blank",f"L {P} {w('1^7')} Blank","Start of a trip: the head, at a checkpoint, turns the last word u and the tail into the packet."))
R.append(("finish",f"L D> {w('v 1^7')} 0 0 0 0 R",f"L {w('u a 1^7')} A> 1 1 R","End of a trip: the tail is rebuilt and the head is at the next checkpoint."))
R.append(("back_a",f"L D> (11)^n R",f"L (10)^n D> R","Rightwards in D, 11 becomes 10."))
for g,X in SETS.items():
    for d,gain in ((0,'v'),(1,'v v'),(2,'v')):
        R.append((f"turn_{g}{d}",f"L {w(X[d])} {P} R",f"L {w(X[d+1])} D> {w(gain)} R",f"The packet turns at digit {d} of marker set {g}: digit {d+1}, and {len(gain.split())} word(s) handed back."))
    if g=='T2':
        R.append(("pass_T2",f"L {w('u u')} {w(X[3])} {P} R",f"L {P} {w('0^6 1^2 v 1^8 v v')} R","The packet passes digit 3 of marker set T2: it takes two words from the block on the left and leaves 0^6 1^2 111110 1^8 and two words."))
        R.append(("back_T2",f"L {w('u u')} D> {w('0^6 1^2 v 1^8')} R",f"L {w('1^6 u 1^6')} {w(X[0])} D> R","Rightwards in D, what the pass of set T2 left becomes the inert string 1^6 u 1^6 and digit 0; two words of the block on the left are used."))
        continue
    R.append((f"pass_{g}",f"L {w('u')} {w(X[3])} {P} R",f"L {P} {phi(X[0])} {w('v v')} R",f"The packet passes digit 3 of marker set {g}: it leaves the swept image of digit 0 and two words, and takes one word from the block on the left."))
    R.append((f"back_{g}",f"L D> {phi(X[0])} R",f"L {w(X[0])} D> R",f"Rightwards in D, the swept image of digit 0 of set {g} becomes digit 0."))
TAIL0=w('a 1^7')+' A> 1 1 0 0 0 0 R'; TAIL1=w('a 1^7')+' A> 1 1 R'
INC={0:0,1:1,2:0}
for g in ('T','T2'):
    X=SETS[g]
    for d in (0,1,2):
        e='n+3' if INC[d]==0 else 'n+4'
        R.append((f"trip_{g}{d}",f"L {w(X[d])} ({U})^n+3 {TAIL0}",f"L {w(X[d+1])} ({U})^{e} {TAIL1}",f"A whole trip with the top marker (set {g}) at digit {d}: digit {d+1}, the block gains {INC[d]} word(s), for every block length."))
    for d in (0,1,2):
        e='m+3' if INC[d]==0 else 'm+4'
        if g=='T':
            R.append((f"carry_S{d}_T",f"L {w(SETS['S'][d])} ({U})^m+3 {w(X[3])} ({U})^n+3 {TAIL0}",f"L {w(SETS['S'][d+1])} ({U})^{e} {w(X[0])} ({U})^n+4 {TAIL1}",f"A whole trip with the top marker (set T) at digit 3 and the marker below (set S) at digit {d}: a carry, for all block lengths."))
        else:
            e2='m+2' if INC[d]==0 else 'm+3'
            R.append((f"carry_S{d}_T2",f"L {w(SETS['S'][d])} ({U})^m+5 {w(X[3])} ({U})^n+6 {TAIL0}",f"L {w(SETS['S'][d+1])} ({U})^{e2} {w('1^6 u 1^6')} {w(X[0])} ({U})^n+7 {TAIL1}",f"The same carry with the top marker in set T2: the inert string 1^6 u 1^6 appears before digit 0 and is made of three words of the lower block."))
S=SETS['S']
for d,g in ((0,1),(1,2),(2,1)):
    R.append((f"level_turn{d}",f"L {w(S[d])} ({U})^n {P} R",f"L {w(S[d+1])} ({U})^n+{g} D> R",f"A packet arriving at a block with its marker (set S) at digit {d}: the marker turns it, the block gains {g} word(s) (one of them is the word the packet took on its way)."))
R.append(("level_pass",f"L {w('u')} {w(S[3])} ({U})^n {P} R",f"L {P} {phi(S[0])} ({V})^n+2 R","A packet arriving at a block with its marker at digit 3: it goes on to the left with one word of the next block."))
R.append(("level_back",f"L D> {phi(S[0])} ({V})^n R",f"L {w(S[0])} ({U})^n D> R","The way back over a marker that was passed and its block."))
for g in ('T','T2'):
    X=SETS[g]
    for d,gg in ((0,0),(1,1),(2,0)):
        R.append((f"top_turn_{g}{d}",f"L {w(X[d])} ({U})^n+1 {TAIL0}",f"L {w(X[d+1])} ({U})^n+{1+gg} {TAIL1}",f"A trip that turns at the top marker (set {g}, digit {d})."))
R.append(("top_pass_T",f"L {w('u')} {w(SETS['T'][3])} ({U})^n+1 {TAIL0}",f"L {P} {phi(SETS['T'][0])} ({V})^n+2 {w('1^7')} 0 0 0 0 R","A trip with the top marker (set T) at digit 3, first half: the packet goes on below the top marker."))
R.append(("top_back_T",f"L D> {phi(SETS['T'][0])} ({V})^n+1 {w('1^7')} 0 0 0 0 R",f"L {w(SETS['T'][0])} ({U})^n+1 {TAIL1}","Second half: the way back over the top marker and block to the next checkpoint."))
R.append(("level_pass_e0",f"L {w(S[0])} {w(S[3])} ({U})^n {P} R",f"L {w(S[1])} {w(S[0])} ({U})^n+2 D> R","A packet arriving at a block with its marker at digit 3, when the marker below is at digit 0 with an empty block (as in the stock a^7 a^7 ...): the lower digit becomes 1, its block stays empty."))
R.append(("level_pass_e1",f"L {w(S[1])} {w(S[3])} ({U})^n {P} R",f"L {w(S[2])} {w('u')} {w(S[0])} ({U})^n+2 D> R","The same with the marker below at digit 1 with an empty block: digit 2 and a block of one word."))
JW=w('a 1^6 a u a 1^8 u a 1^6 a 1^8 a^2 u 1^6')
YJT="1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 1 1 1 1 1 1 1 0 0 0 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 1 1"
R.append(("top_pass_JT",f"L {w('u')} {JW} {w(SETS['T'][3])} ({U})^n+1 {TAIL0}",f"L {P} {YJT} ({V})^n+2 {w('1^7')} 0 0 0 0 R","The first counter has the fixed string J = a 1^6 a u a 1^8 u a 1^6 a 1^8 a^2 u 1^6 between its lower blocks and the top marker.  A trip with the top marker at digit 3, first half: the packet goes on below J, which is left in a swept form with runs of zeros."))
R.append(("top_back_JT",f"L {w('u')} D> {YJT} ({V})^n+1 {w('1^7')} 0 0 0 0 R",f"L {w('u')} {JW} {w(SETS['T'][0])} ({U})^n+1 {TAIL1}","Second half: the way back over the swept J (the head bounces off its zeros and touches the last word of the block below) and the top marker, to the next checkpoint."))
KW=w('a^2 u 1^4 u 1^6 u a 1^6 a 1^8 u^2 a^4 u a u a 1^8 a^2 u 1^6')
YK="1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 0 0 0 0 0 0 0 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 1 1 1 1 1 0 1 1 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 1 1 1 1 1 0 1 1 1 1 1 1 1 0 0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0 0 1 1 1 1 1 0"
R.append(("pass_K",f"L {w('u')} {KW} {P} R",f"L {P} {YK} R","The second counter has the inert string K = a^2 u 1^4 u 1^6 u a 1^6 a 1^8 u^2 a^4 u a u a 1^8 a^2 u 1^6 (followed by one word u) between some blocks and the next marker.  The packet passes K with one word of the block on the left and leaves a swept form with runs of zeros."))
R.append(("back_K",f"L D> {YK} R",f"L {KW} {w('u')} D> R","The way back over the swept K: K and one word u."))
def main():
    ths=[]
    for name,a,b,doc in R:
        try: ths.append(prove(M,name,a,b,doc=doc,count_first=True,max_seg=(30 if name.startswith(("level_pass_e","top_pass_JT","top_back_JT","pass_K","back_K")) else 60),rotate=False)[0])
        except Exception as e:
            sys.stderr.write(f"FAIL {name}: {type(e).__name__} {str(e)[:300]}\n"); raise
    sys.stdout.write(rules_file("Machine","H60438",ths,f"Counter rules of {M}, generated; do not edit by hand."))
main()
