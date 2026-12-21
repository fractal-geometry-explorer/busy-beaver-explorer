import re,sys,collections
from sim import T
N=int(sys.argv[1])
tape=bytearray(4000000);h=2000000;s=0;lo=h
C=collections.Counter()
for st in range(N):
    r=tape[h]; w,d,s2=T[(s,r)]; tape[h]=w; h+=d; s=s2
    if h<lo:
        lo=h
        hi=max(i for i in range(lo,lo+400000) if tape[i]) if False else None
        if st>200000 and (lo%7==0):
            wd=tape[lo:lo+300000].decode('latin1').translate({0:'0',1:'1'}).rstrip('0')
            toks=re.split(r'((?:10)+)',wd)
            # sequence of (sep, len)
            seq=[]
            for t in toks:
                if t.startswith('10') and set(t[::2])=={'1'} and set(t[1::2])=={'0'}: seq.append(min(len(t)//2,4))
                elif t: seq.append(t)
            for i in range(len(seq)-4):
                C[tuple(seq[i:i+5])]+=1
for k,v in sorted(C.items(),key=lambda x:-x[1]):
    if 1 in k[1::2] or 1 in k[::2]:
        pass
print(len(C))
short=[(k,v) for k,v in C.items() if sum(1 for x in k if x in (1,2))>=2]
for k,v in sorted(short,key=lambda x:-x[1])[:40]: print(v,k)
