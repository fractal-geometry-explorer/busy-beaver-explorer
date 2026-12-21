from chk2 import *
import sys
G,st=build_G()
M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE"
tr={}
for i,p in enumerate(M.split('_')):
    for r in range(2):
        x=p[3*r:3*r+3]
        if x[2]!='-': tr[(i,r)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
N=1<<16; t=bytearray(N); h=N//2; hi=h; s=0; bad=0; samp=0
T=int(sys.argv[1])
for k in range(T):
    if k%37==0:
        samp+=1; q=0; i=hi; ok=True
        while i>h:
            q=G.get((q,t[i]))
            if q is None: ok=False; break
            i-=1
        if not ok:
            bad+=1
            if bad<6: print(k,s,''.join(map(str,t[h:hi+1]))[:80], 'fail at dist',i-h)
    r=t[h]; w,d,n=tr[(s,r)]; t[h]=w; h+=d; s=n; hi=max(hi,h)
print("samples",samp,"bad",bad)
