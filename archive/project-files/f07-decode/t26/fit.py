import re, collections, sys
rows=[]
for l in open(sys.argv[1]):
    h,r=l.split('|',1)
    rows.append(r.replace('|end','').split())
def parse(t): return [tuple(map(int,x.split('.'))) for x in t]
# state = last segment (X,y), comp (a,b), tail tokens
def norm(toks):
    p=parse(toks)
    # find last big segment: last index i with X>100 among positions
    big=[i for i,(x,y) in enumerate(p) if x>=100]
    if not big: return None
    i=big[-1]
    return p[i], p[i+1], p[i+2:], i
trans=collections.defaultdict(list)
for a,b in zip(rows,rows[1:]):
    A=norm(a); B=norm(b)
    if not A or not B: continue
    (X,y),(ca,cb),tail,i=A
    key=(y,ca,cb,tuple(t[0] for t in tail), tuple(t[1]%2 for t in tail))
    # describe B relative
    Bi=B[3]
    pushed = Bi>i
    desc=(pushed, B[0][1], B[1], tuple(t[0] for t in B[2]))
    nums_in=[t[1] for t in tail]
    nums_out=[B[0][0]] + [t[1] for t in B[2]]
    trans[(key,desc)].append((X,nums_in,nums_out))
for (key,desc),L in sorted(trans.items(), key=lambda kv: kv[0][0]):
    X,ni,no=L[0]
    print("IN y=%d comp=%d.%d tailheads=%s par=%s  ->  push=%s y=%d comp=%s heads=%s   n=%d   e.g. X=%d in=%s out=%s"%(key[0],key[1],key[2],key[3],key[4],desc[0],desc[1],desc[2],desc[3],len(L),X,ni,no))
