import sys,js,sim
stop,g,N=int(sys.argv[1]),int(sys.argv[2]),int(float(sys.argv[3]))
m=0
while m<stop: m+=1; sim.macro()
js.R[-1][1]=g
last=None
for k in range(N):
    if sim.crit(): print('CRIT at',k, js.L[-8:], js.R[-4:]); break
    r=sim.macro()
    if r not in('step','jump'): print(r,k); break
    if r=='jump':
        p=js.parse_rect(); n=len(p[0])+1
        if n!=last:
            last=n; ds=''.join(js.NAME[d] for d in [p[1]]+p[0][::-1])
            print(k,ds,' '.join(f'{a}^{b}' for a,b in js.R[::-1][:8]))
