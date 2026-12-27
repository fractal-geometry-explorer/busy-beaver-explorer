"""Closure of the sweep rule of 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF on short words of units.

A tape is a word, read from right to left; a letter is (kind of mark, distance to the next mark, last mark?).
Distances up to CAP are exact, larger ones are kept mod 6 only.  Starts from the K-letter words of tapes of the
run, and adds the K-letter words that one sweep (sweep_rule.py) can make out of any tape built from the set, until
nothing new appears.  Cases for which the sweep has no rule are listed; one such case is how the machine halts.
By default the case "the last long unit has at most CAP cells" is left out; --any keeps it in.

    python3 unit_closure.py [K] [CAP] [--any]      (default 3 10, a few seconds)
"""
import sys
from collections import defaultdict
from sweep_rule import NEXT,LEFT,machine,sweep
K=int(sys.argv[1]) if len(sys.argv)>1 else 3
CAP=int(sys.argv[2]) if len(sys.argv)>2 else 10
LONG='--any' not in sys.argv    # assume the last long unit stays longer than CAP cells
MV={'Q':(6,'|'),'R':(4,'|'),'F':(1,'S')}
def nz(v): return v if v<=CAP else CAP+1+(v-CAP-1)%6
def add(a,d):
    if a<=CAP: return [nz(a+d)]
    return [nz(a+d+600)]+[v+d for v in range(CAP+1,CAP+1-d) if (v-a)%6==0 and v+d<=CAP]
def addg(a,b,d):
    if a>CAP and b>CAP: return [nz(a+b+600+d)]
    return add(a,b+d) if a>CAP else add(b,a+d)
def word(lo,a):
    w=[(a[j][1],nz(a[j][0]-(a[j-1][0] if j else lo)),j==0) for j in range(len(a)-1,-1,-1)]
    w[0]=('E',)+w[0][1:]
    return w
G=set(); PAD=('^',)*(K-1)
def addword(w):
    h=PAD
    for c in w: g=h+(c,);G.add(g);h=g[1:]
seeds=[]
for n,lo,a in machine(300000):
    if n>20000: seeds.append((lo,a))
s=seeds[-1]
for k in range(1500): s=sweep(*s); seeds.append(s)
for lo,a in seeds: addword(word(lo,a))
problems=set()
def one(edges=None):
    """explores one sweep. edges (list) collects (src,dst,outs,ins,dX)"""
    succ=defaultdict(list);back=defaultdict(list)
    for g in G: succ[g[:-1]].append(g[-1]);back[g[1:]].append(g[0])
    ok=set();st=[]
    for g in G:
        if g[-1][2] and g[1:] not in ok: ok.add(g[1:]);st.append(g[1:])
    while st:
        n=st.pop()
        if n[-1][0]!='|': continue
        for b in back[n]:
            m=(b,)+n[:-1]
            if m not in ok: ok.add(m);st.append(m)
    new=set();seen=set();st=[]
    def E(src,dst,outs,ins,dx):
        for g in outs:
            if g not in G:new.add(g)
        if edges is not None: edges.append((src,dst,tuple(outs),tuple(ins),dx))
        if dst!='F' and dst not in seen: seen.add(dst);st.append(dst)
    def em(h,*ls):
        out=[]
        for l in ls: g=h+(l,);out.append(g);h=g[1:]
        return h,out
    def go(src,z,l,node,h,pk,pg,px,outs,ins,dx):
        # pending (pk,pg) sits pg right of the old position of the mark with letter l
        if not l[2]: E(src,(z,l,node,h,pk,pg,px),outs,ins,dx); return
        d=LEFT.get((z,l[1]%6))
        if d is None or px: problems.add(('left',z,l[1],px)); return
        for v in addg(pg,l[1],-4 if d==-5 else -d):
            if v<=0: problems.add(('neg left',));continue
            ls=[(pk,v,d!=-5)]+([('|',9,True)] if d==-5 else [])
            _,o=em(h,*ls); E(src,'F',list(outs)+o,ins,dx)
    def wins(node,m):           # longer windows: m letters more in front of node
        cur=[node]
        for _ in range(m):
            nx=[]
            for w in cur:
                if w[0]=='^': nx.append(('^',)+w)
                else: nx+= [(b,)+w for b in back[w[:K-1]]]
            cur=nx
        return cur
    nodes=[n for n in ok if n[-1][0]!='|']
    isX=lambda w,i: w[i][0]!='^' and w[i-1]!='^' and w[i-1][0]=='E'
    def ingr(w,cnt): return [w[len(w)-K-j:len(w)-j] for j in range(cnt)]
    for node in nodes:
        kind,g,last=l=node[-1]
        if kind=='E':
            go('0','END',l,node,PAD,'E',4,False,[],ingr(('^',)+node,1),0); continue
        for w in (wins(node,2) if kind=='S' else wins2(node,wins)):
            if kind=='S':
                r=w[-2];h=w[-2-(K-1):-2]; x1=isX(w,-2)
                if r[1]<5 or (g==2 and not last and r[1]<8): problems.add(('S',r,g)); continue
                if g==2 and not last:
                    for v in add(r[1],-4):
                        h2,o=em(h,(r[0],v,False),('S',1,False),('S',1,False))
                        for c in succ[node]:
                            nn=node[1:]+(c,)
                            if c[0]=='|' and nn in ok:
                                go('0','R',c,nn,h2,'T',4,False,o,ingr(w,2)+[node+(c,)],-4 if x1 else 0)
                else:
                    for v in add(r[1],-3):
                        h2,o=em(h,(r[0],v,False))
                        go('0','S',l,node,h2,'|',3,False,o,ingr(w,2),-3 if x1 else 0)
            else:
                rr=w[-4]
                if w[-2]!=('S',1,False) or w[-3]!=('S',1,False) or rr[0] in('E','T','^'): problems.add(('T',w[-4:])); continue
                h=w[-4-(K-1):-4];x1=isX(w,-4)
                for v in add(rr[1],2): go('0','T',l,node,h,rr[0],v,x1,[],ingr(w,4),2 if x1 else 0)
    while st:
        s=st.pop();z,l,node,h,pk,pg,px=s
        lx=isX(node,-1)
        if LONG and z=='F' and l[1]<=CAP: problems.add('last long unit short (excluded)'); continue
        z2=NEXT.get((z,l[1]%6))
        if z2 is None: problems.add((z,l[1])); continue
        for c in succ[node]:
            nn=node[1:]+(c,)
            if c[0]!='|' or nn not in ok: continue
            m=((6,'|') if not c[2] and c[1]%6==1 else (3,'S')) if z2=='P' else MV[z2]
            for v in addg(pg,l[1],-m[0]):
                if v<=0: problems.add(('neg',z,l[1]));continue
                h2,o=em(h,(pk,v,False))
                dx=pg-m[0] if lx else (l[1]-m[0] if px else 0)
                go(s,z2,c,nn,h2,m[1],m[0],False,o,[node+(c,)],dx)
    return new
def wins2(node,wins):
    out=[]
    for w in wins(node,1):
        if w[-2]!=('S',1,False): out.append(('^',)*4+w); continue
        for w2 in wins_from(w): out.append(w2)
    return out
def wins_from(w):
    cur=[w]
    for i in range(3):
        nx=[]
        for x in cur:
            if x[0]=='^': nx.append(('^',)+x)
            else: nx+=[(b,)+x for b in BK[x[:K-1]]]
        cur=nx
        if i==0 and K==3: cur=[x for x in cur if x[-3]==('S',1,False)]
    return cur
while True:
    BK=defaultdict(list)
    for g in G: BK[g[1:]].append(g[0])
    new=one()
    if not new: break
    G|=new
print(f'closed set: {len(G)} grams of {K} letters; cases without a rule:', sorted(map(str,problems)))
