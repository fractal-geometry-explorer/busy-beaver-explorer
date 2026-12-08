import re,sys,json
from functools import lru_cache
sys.setrecursionlimit(1000000)
import os
T=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---','data','tails.json')))['tails']
W,V='110','100'
def bigL(Ls):
    Ls=list(Ls)
    while Ls:
        if len(Ls)>=4 and Ls[0]==(0,0) and Ls[1]==(0,0) and Ls[2]==(0,0) and Ls[3][0]==0 and Ls[3][1]>=6: Ls=Ls[4:]; continue
        a,b=Ls[0]
        if 8<=a+b-b%2: Ls=Ls[1:]; continue
        return False
    return True
def encs_parses(r):
    @lru_cache(None)
    def parse(pos):
        res=[]
        rest=r[pos:]
        for i,t in enumerate(T):
            if rest==t: res.append(((),i))
        a=0; q=pos
        while True:
            if r.startswith('11',q):
                b=0; q2=q+2
                while True:
                    for Ls,i in parse(q2): res.append((((a,b),)+Ls,i))
                    if r.startswith(V,q2): b+=1; q2+=3
                    else: break
            if r.startswith(W,q): a+=1; q+=3
            else: break
        return tuple(res[:200])
    return parse
def deepT(Ls,i): return bigL(Ls) and i<32 and (Ls or i in (27,28,30))
def check(s):
    s=s.rstrip('0')
    if not s.startswith('010'): return []
    hits=[]
    # shape 1: cfg p (lv 0 y T)
    m=re.match(r'010((?:110)*)111111100((?:100)*)',s)
    if m:
        p=len(m.group(1))//3; base=m.start(2)
        r=s[base:]; P=encs_parses(r); q=0; y=0
        while True:
            for Ls,i in P(q):
                if deepT(Ls,i) and p%2==0 and 5*p+40<=y: hits.append(('N',p,y,Ls,i))
            if r.startswith(V,q): y+=1; q+=3
            else: break
    # shape 2: cfgOne p X T : 010 W^(p+1) 101111 V^X T
    m=re.match(r'010((?:110)+)101111',s)
    if m:
        p=len(m.group(1))//3-1; r=s[m.end():]; P=encs_parses(r); q=0; X=0
        while True:
            for Ls,i in P(q):
                if deepT(Ls,i) and p%2==0 and 6*p+44<=X: hits.append(('One',p,X,Ls,i))
            if r.startswith(V,q): X+=1; q+=3
            else: break
    # shape 3: Cp n wa (encs ((a,b)::Ls) (tl i)) : 010 W^n VV W^wa VV R
    m=re.match(r'010((?:110)*)100100((?:110)*)100100',s)
    if m:
        n=len(m.group(1))//3; wa=len(m.group(2))//3; r=s[m.end():]; P=encs_parses(r)
        for Ls,i in P(0):
            if not Ls: continue
            (a,b),L2=Ls[0],Ls[1:]
            if (wa in (6,10,14) or wa>=18) and bigL(L2) and i<32 and (L2 or i in (27,28,30,31)) and a>=20 and a+b-b%2>=22 and n+b>=16:
                hits.append(('Cp',n,wa,Ls,i))
    return hits
if __name__=='__main__':
    for line in open(sys.argv[1]):
        p=line.split()
        if len(p)<2: continue
        h=check(p[1])
        if h: print(p[0],str(h[0])[:300]); 
        if h and len(sys.argv)>2: break
