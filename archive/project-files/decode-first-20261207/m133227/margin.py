from dm import fast
import sys, math
s=('D0',0,0,4); N=int(float(sys.argv[1]))
par={}; mins=[]; best=None; types={}
Bpar=set(); Hpar=set()
for i in range(N):
    p=s; s=fast(s)
    if s is None: print("HALT",p); break
    if s[0]=='B' and s[2]==0 and s[3]==0 and i>300: Bpar.add(s[1]%2)
    if s[0]=='H' and p[0]=='B' and i>300: Hpar.add((s[1]%2, s[3]>=s[1]))
    if p[0]=='B' and s[0]=='A_pos' and i>300:
        a,k=s[1],s[2]
        L=max(1,k.bit_length()*0.6309)
        r=a.bit_length()-math.log2(L)
        if best is None or r<best[0]: best=(r,i,a.bit_length(),k.bit_length()); print("new min log2(a/log3 k)",best,flush=True)
print("B(a,0,0,d) parities of a:",Bpar,"H entry (A parity, M>=A):",Hpar)
print("final",s[0],[x.bit_length() for x in s[1:]])
