import subprocess,sys
# run snapturn-like via python? use C snap: run original and a perturbed start... simpler: python sim with events
TM='1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD'
T={}
for s,part in enumerate(TM.split('_')):
    for r in range(2):
        x=part[3*r:3*r+3]
        T[(s,r)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
def run(tape,h,st,lo,hi,nevents):
    # events: head comes within 6 of lo after being >40 away (E mode)
    out=[]; arm=False
    while len(out)<nevents:
        r=T[(st,tape[h])]
        if r is None: out.append(('HALT',)); break
        tape[h]=r[0]; h+=r[1]; st=r[2]
        if h<lo: lo=h
        if h>hi: hi=h
        if h-lo>40: arm=True
        if arm and h<=lo+6:
            arm=False; out.append((lo,bytes(tape[lo:hi+1]),st,h-lo,hi))
    return out
N=1<<21
tape=bytearray(N); h=N//2; lo=hi=h; st=0
S0=int(sys.argv[1]); X=int(sys.argv[2]); K=int(sys.argv[3])
for i in range(S0):
    r=T[(st,tape[h])]; tape[h]=r[0]; h+=r[1]; st=r[2]
    lo=min(lo,h); hi=max(hi,h)
# advance to an L event

# rerun to get state: simpler: replicate run loop here
arm=False
while True:
    r=T[(st,tape[h])]; tape[h]=r[0]; h+=r[1]; st=r[2]
    lo=min(lo,h); hi=max(hi,h)
    if h-lo>40: arm=True
    if arm and h<=lo+6: break
x=lo+X
while not (tape[x]==0 and tape[x-1]==1 and tape[x+1]==1): x+=1
print('flip a block boundary at lo+',x-lo, bytes(tape[x-8:x+9]))
t2=bytearray(tape); t2[x]=1
A=run(tape,h,st,lo,hi,K); B=run(t2,h,st,lo,hi,K)
for k,(a,b) in enumerate(zip(A[:6],B[:6])):
    ta,tb=a[1],b[1]
    diffs=[i for i in range(min(len(ta),len(tb))) if ta[i]!=tb[i]]
    print(k,'lo',a[0]-N//2,b[0]-N//2,'len',len(ta),len(tb),'ndiff',len(diffs),'first',diffs[:5],'last',diffs[-3:])
    if k<4:
        print('  A',''.join(map(str,ta[:60])),'..',''.join(map(str,ta[-30:])))
        print('  B',''.join(map(str,tb[:60])),'..',''.join(map(str,tb[-30:])))
