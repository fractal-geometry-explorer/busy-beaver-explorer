"""The real row at the start of a gap of 3 * 10^24 cells: the counter left of the string at the gap, the newest stock of words w, and the counter behind that stock.

usage: python3 gap_tape.py [SECONDS] > gap_tape.txt     (default 400; it stops at the gap)
The row is followed as by `after.py stocks 452211`.  One line for each block, nearest to the gap first: `u n string` (n words u, then the cells up to the next block), and `w m string` for the stock.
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
if __name__=='__main__':
    r,B=collapse_start(os.path.join(HERE,'452211.txt')); ck=r.ck
    def ck2(z):
        ck(z)
        if z<10**24: return
        try: S,Bl=segs([(w,k) for w,k in r.s.L])
        except Overlap: return
        if Bl[-1]>10**20: print(f'gap of {int(z)} cells',file=sys.stderr); [print(*l) for l in tape(S,Bl)]; raise Found()
    r.ck=ck2
    try: way_back(r,B,float(sys.argv[1]) if len(sys.argv)>1 else 400,0); sys.exit('not far enough, give it more time')
    except Found: pass
