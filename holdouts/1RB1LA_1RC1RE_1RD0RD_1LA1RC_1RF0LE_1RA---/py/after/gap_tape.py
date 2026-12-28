"""The real row at the start of a gap.  Without a word: the gap of 3 * 10^24 cells; the counter left of the string at the gap, the newest stock of words w, and the counter behind that stock.
erased: the gap of 8 * 10^23 cells, the first one behind which a packet erases a run of ones; the string at the gap, the run, the string behind it, and all blocks up to the next stock.

usage: python3 gap_tape.py [erased] > gap_tape.txt     (about 5 minutes; it stops at the gap)
The row is followed as by `after.py stocks 452211`.  One line for each block, nearest to the gap first: `u n string` (n words u, then the cells up to the next block), and `w m string` for the stock.
For `erased`, the first line is `g n string string`: n ones between the two strings.
"""
import re,sys
from after import *
class Found(Exception): pass
def tape(S,Bl):
    """the lines, from the first block to the last one in front of the next stock"""
    stocks=0; out=[]
    for i in range(len(S)-2,-1,-1):
        (q,m),E=S[i]; t=q
        big=[(j,p,int(x)) for (j,p),x in zip(m,E) if p==8 and x>10**18]
        if big: stocks+=1
        if stocks==2: return out
        assert len(big)==len(m)<2
        for j,p,x in big: t=t[:j]+q[j-p:j]*40+t[j:]
        t=t[::-1]
        if big:
            g=re.search('(11010101){40,}',t); out+=[('u',int(Bl[i]),t[:g.start()]),('w',len(g[0])//8-40+big[0][2],t[g.end():])]
        else: out.append(('u',int(Bl[i]),t))
def erased(S,Bl):
    """the lines, from the string at the gap to the last block in front of the next stock"""
    (q,((j,_),)),(x,)=S[-1]; F,G=q[j:],q[:j]; f,g=F.lstrip('1'),G.rstrip('1'); out=[('g',int(x)+len(q)-len(f)-len(g),f[::-1],g[::-1])]
    for i in range(len(S)-2,-1,-1):
        (q,m),_=S[i]
        if m: return out
        out.append(('u',int(Bl[i]),q[::-1]))
if __name__=='__main__':
    run=sys.argv[1:]==['erased']
    r,B=collapse_start(os.path.join(HERE,'452211.txt')); ck=r.ck
    def ck2(z):
        ck(z)
        if z<10**(23 if run else 24): return
        try: S,Bl=segs([(w,k) for w,k in r.s.L])
        except Overlap: return
        if S[-1][0][1] if run else Bl[-1]>10**20: print(f'gap of {int(z)} cells',file=sys.stderr); [print(*l) for l in (erased if run else tape)(S,Bl)]; raise Found()
    r.ck=ck2
    try: way_back(r,B,900,0); sys.exit('not far enough, give it more time')
    except Found: pass
