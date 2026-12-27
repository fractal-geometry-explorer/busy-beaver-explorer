# python3 settle.py d.txt : from the trip lines of `DUMP=1 domains`, from which trip the first K blocks next to the right end
# repeat with period 9*3^j (block lengths equal after the two growing blocks; a leading block "2" shifts the list by one).
import sys
T={}
for l in open(sys.argv[1]):
    if l.startswith('T '):
        a=l.split('|')[0].split();T[int(a[1])]=list(map(int,a[4:]))
N=max(T)
def same(a,b,K):
    return a[2:K]==b[2:K] or a[3:K]==b[3:K]
for t in (N-9,N-8):
    print('trip',t,'blocks',T[t][:12])
for P in (27,729):
    d=set(tuple(y-x for x,y in zip(T[t][:2],T[t+P][:2])) for t in range(N//2,N-P) if T[t][0]!=2 and T[t+P][0]!=2)
    print('growth of the first two blocks over',P,'trips:',sorted(d))
for K in range(3,12):
    for j in range(1,12):
        P=9*3**j
        if 2*P>N: print('K',K,'no period found'); break
        bad=[t for t in range(1000,N-P) if len(T[t])>=K+1 and len(T[t+P])>=K+1 and len(T[t])>=12 and not same(T[t],T[t+P],K)]
        if not bad or bad[-1]<N-P-1000:
            print('K',K,'period',P,'from trip',bad[-1]+1 if bad else 1000,'of',N); break
