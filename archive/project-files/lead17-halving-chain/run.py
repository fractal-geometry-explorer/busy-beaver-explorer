from g import T, parse
import sys
N=int(float(sys.argv[1])); every=int(float(sys.argv[2]))
tape=bytearray(4000000); pos=2000000; q='A'
TT={}
for (s,c),v in T.items(): TT[(s,c)]=v
lo=hi=pos
lastleft=None
for n in range(N):
    c=tape[pos]
    if q=='D' and c==0 and tape[pos-1]==1: print('HALT',n); break
    w,d,q2=TT[(q,c)]
    tape[pos]=w; pos+=d; q=q2
    if pos<lo:
        lo=pos
        if n>=lastleft if lastleft else True:
            pass
    if pos>hi: hi=pos
print('lo',lo-2000000,'hi',hi-2000000)
s=''.join(map(str,tape[lo:hi+1]))
print(q,pos-lo)
print(parse(s.lstrip('0')))
