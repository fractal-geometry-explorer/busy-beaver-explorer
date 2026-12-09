# Halting seeds for 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB built from the words of the collision census:
# random arrangements of census words in a 10 background, entered by a head moving right, run until halt or exit.
# usage: ./clhit 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB 1000000000 3 > words.txt; python3 seedsearch.py x words.txt
import sys,random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from tm import parse
M='1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB'; T=parse(M)
words=[]
for ln in open(sys.argv[2]):
    c,f,key=ln.rstrip('\n').split('\t'); d,s,w=key.split()
    if w=='END': continue
    if d=='L': w=w[::-1]
    words.append(w)
words=sorted(set(words)); print(len(words),words)
def build(ws,gaps,lead=12,tail=12):
    t=[]; v=0
    for i in range(lead): t.append(v); v^=1
    for w,g in zip(ws,gaps):
        if int(w[0])==t[-1]: t.append(1-t[-1])   # word must start unequal to background before it
        t+= [int(c) for c in w]
        v=1-t[-1]
        for i in range(g): t.append(v); v^=1
    for i in range(tail): t.append(v); v^=1
    return t
def run(t,p,st,maxn=20000):
    t=list(t); n=0; hist=[]
    while 0<=p<len(t) and n<maxn:
        tr=T[(st,t[p])]
        if tr is None: return 'HALT',n,t,p,st
        w,d,ns=tr; t[p]=w; p+=d; st=ns; n+=1
    return ('out' if n<maxn else 'loop'),n,t,p,st
random.seed(1)
found=[]
for trial in range(200000):
    k=random.randint(1,4); ws=random.choices(words,k=k); gaps=[random.randint(1,10) for _ in ws]
    t=build(ws,gaps)
    s=''.join(map(str,t))
    # head enters from the left, moving right, on a background cell: A reading 1 or B reading 1 (two phases); start at cell 1..3
    for p,st in ((1,0),(1,1),(3,0),(3,1)):
        if t[p]!=1: continue
        o,n,t2,p2,st2=run(t,p,st)
        if o=='HALT':
            # was the 1100 there at the start?
            x=p2  # head at E on cell x; the 1100 is cells x-? ; record
            pre=''.join(map(str,t))
            found.append((n,len(pre),pre,p,'ABCDEF'[st],ws,gaps))
if found:
    found.sort(key=lambda x:(x[1],x[0]))
    for f in found[:15]: print(f)
print(len(found))
