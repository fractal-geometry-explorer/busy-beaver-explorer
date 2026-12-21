import sys
M="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA"
T={}
for i,g in enumerate(M.split('_')):
    for b in range(2):
        x=g[3*b:3*b+3]
        T[(i,b)]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
def run(n,show):
    tape={};h=0;s=0;lo=hi=0
    for k in range(1,n+1):
        b=tape.get(h,0);w,d,s2=T[(s,b)]
        tape[h]=w;h+=d;s=s2
        lo=min(lo,h);hi=max(hi,h)
        show(k,tape,h,s,lo,hi)
    return tape,h,s,lo,hi
