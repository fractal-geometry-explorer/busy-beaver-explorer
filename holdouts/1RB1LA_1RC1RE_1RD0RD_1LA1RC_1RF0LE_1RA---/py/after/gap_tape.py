"""The real row at the start of a gap.  Without a word: the gap of 3 * 10^24 cells; the counter left of the string at the gap, the newest stock of words w, and the counter behind that stock.
erased: the gap of 8 * 10^23 cells, the first one behind which a packet erases a run of ones; the string at the gap, the run, the string behind it, and all blocks up to the next stock.

used: the gap of 3 * 10^33 cells, where the packets use up a run of ones; the digits behind it, two repeated words, and 47 more digits.

usage: python3 gap_tape.py [erased | used] > gap_tape.txt     (about 5 minutes; it stops at the gap)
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
def periods(s,W):
    """s = a + W*n + b with the first place where W stands three times"""
    i=s.index(W*3); n=0
    while s.startswith(W,i+len(W)*n): n+=1
    return s[:i],n,s[i+len(W)*n:]
def used(S,Bl):
    """the lines for the gap where the packets use up the run: g run, string, string behind it; u the digits; p a repeated word: copies, word, cells in front of it; t the cells behind the second word"""
    (q,((j,_),)),(x,)=S[-1]; F,G=q[j:],q[:j]; f,g=F.lstrip('1'),G.rstrip('1'); out=[('g',int(x)+len(q)-len(f)-len(g),f[::-1],g[::-1])]
    i=len(S)-2
    while not S[i][0][1]: out.append(('u',int(Bl[i]),S[i][0][0][::-1])); i-=1
    (q,((a,v),(b,w))),(m,n)=S[i]; I=q[b-w:b]; J=q[a-v:a]; A=8
    t=(q[:a]+J*A+q[a:b]+I*A+q[b:])[::-1]      # both words have A copies more here
    k=46; I=t[k:k+w]; assert I.startswith('110101')
    out.append(('u',int(Bl[i]),t[:k]))
    _,c,t=periods(t[k:],I); assert not _; out.append(('p',int(n)+c-A,I,''))
    k=next(k for k in range(len(t)) if t.startswith('110101',k) and t.startswith(t[k:k+v]*4,k)); W=t[k:k+v]; y,c,t=periods(t,W)
    out.append(('p',int(m)+c-A,W,y))
    out.append(('t',0,t)); i-=1
    while int(Bl[i])>900: out.append(('u',int(Bl[i]),S[i][0][0][::-1])); i-=1
    return out
if __name__=='__main__':
    run=sys.argv[1:]==['erased']; use=sys.argv[1:]==['used']; lines=used if use else erased if run else tape
    r,B=collapse_start(os.path.join(HERE,'452211.txt')); ck=r.ck
    def ck2(z):
        ck(z)
        if z<10**(33 if use else 23 if run else 24): return
        try: S,Bl=segs([(w,k) for w,k in r.s.L])
        except Overlap: return
        if len(S[-1][0][1])==1 if use else S[-1][0][1] if run else Bl[-1]>10**20: print(f'gap of {int(z)} cells',file=sys.stderr); [print(*l) for l in lines(S,Bl)]; raise Found()
    r.ck=ck2
    try: way_back(r,B,900,0); sys.exit('not far enough, give it more time')
    except Found: pass
