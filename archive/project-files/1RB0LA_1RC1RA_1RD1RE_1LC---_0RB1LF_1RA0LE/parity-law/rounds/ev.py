import sys,re
# input: lines "before => after" from rounds; tokens "b^L" with optional "@off"
def parse(s):
    out=[]
    for t in s.split():
        m=re.match(r'(\d)\^(\d+)(@(\d+))?',t); out.append((int(m.group(1)),int(m.group(2)),m.group(4) is not None))
    return out
def irr(tk):
    # head index
    hi=[i for i,t in enumerate(tk) if t[2]][0]
    c=[]
    for i,(b,l,hd) in enumerate(tk):
        if i==0 or i==len(tk)-1: continue   # edge tokens may be cut
        if i<hi-1 and b==1 and l%4!=2: c.append(('blk',l))
        if i>hi and b==0 and l>=3 and l%4!=2: c.append(('gap',l))
        if i>hi and b==1 and l>=2: c.append(('11',l))
    return c
from collections import Counter
cnt=Counter(); n=0
for line in sys.stdin:
    if '=>' not in line: continue
    a,b=line.split('=>'); A=parse(a); B=parse(b)
    ia=irr(A); ib=irr(B)
    if sorted(ia)!=sorted(ib):
        key=(tuple(sorted(x[0] for x in ia)),tuple(sorted(x[0] for x in ib)))
        cnt[key]+=1
        if cnt[key]<=3: print(key, '|', line.strip()[:300])
print(cnt)
