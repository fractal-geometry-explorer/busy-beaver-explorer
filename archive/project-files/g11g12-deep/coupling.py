import sys; from tm import *
# at tick starts (head at lo+P, state Q, reading R0): compare the left part's evolution under two different right parts
m=sys.argv[1]; N1=int(sys.argv[2]); N2=int(sys.argv[3]); P=int(sys.argv[4]); Q='ABCDEF'.index(sys.argv[5]); R0=int(sys.argv[6]); K=int(sys.argv[7]); cut=int(sys.argv[8])
T=table(m)
def run_to(N):
    tape=bytearray(4000); h=2000; q=0; t=0
    while t<N:
        r=tape[h]; w,d,q=T[(q,r)]; tape[h]=w; h+=d; t+=1
    lo=min(i for i in range(4000) if tape[i]); 
    while not (h-lo==P and q==Q and tape[h]==R0):
        r=tape[h]; w,d,q=T[(q,r)]; tape[h]=w; h+=d; t+=1
        lo=min(lo,h)
    return tape,h,q,lo
def ticks(tape,h,q,lo,K,side):
    tape=bytearray(tape); out=[]; n=0; steps=0
    b=h
    while n<K:
        r=tape[h]; a=T[(q,r)]
        if a is None: out.append('HALT'); break
        w,d,q=a; tape[h]=w; h+=d; steps+=1
        if h==b and q==Q and tape[h]==R0:
            n+=1
            out.append(bytes(tape[b-cut:b]) if side=='L' else bytes(tape[b+1:b+cut]))
        if h<lo-1 or steps>10**7: out.append('LEFT'); break
    return out
t1,h1,q1,lo1=run_to(N1); t2,h2,q2,lo2=run_to(N2)
# config A: tape1. config B: tape1's left of pivot (cells < h1+cut0) + tape2's right part
mix=bytearray(t1); off=h2-h1
for i in range(h1+2, 4000-abs(off)-1): mix[i]=t2[i+off]
a=ticks(t1,h1,q1,lo1,K,'L'); b=ticks(mix,h1,q1,lo1,K,'L')
same=sum(1 for x,y in zip(a,b) if x==y)
print('left part same in', same, 'of', min(len(a),len(b)), 'ticks; lens', len(a), len(b))
