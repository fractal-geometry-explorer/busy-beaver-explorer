import random,subprocess,sys
P='1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---'; O='1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE'
SM={'D':'B','A':'C'}
turns=[l.split() for l in open('tH93.txt') if l.split()[1]=='1' and l.split()[2] in 'DA']
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); nflip=int(sys.argv[3])
cases=[]
for _ in range(N):
    ev,side,q,h,step,tape=random.choice(turns); h=int(h)
    T=list(tape[:h])  # cells left of the head; head on the new 0 cell at index h
    for _ in range(nflip):
        i=random.randrange(len(T)); T[i]='1' if T[i]=='0' else '0'
    T=''.join(T)
    cases.append((q,T+'0',h, SM[q], T+('11' if q=='D' else '10')+'0', h+2))
inp=''.join(f'{a} {b} {c}\n{d} {e} {f}\n' for a,b,c,d,e,f in cases)
out=subprocess.run(['./pair1',P,O,'2000000000'],input=inp,capture_output=True,text=True).stdout.split('\n')
import collections; C=collections.Counter(); bad=0
for i,(a,b,c,d,e,f) in enumerate(cases):
    rp=out[2*i].split(); ro=out[2*i+1].split()
    k=(rp[0],ro[0])
    if rp[0]=='T' and ro[0]=='T':
        tp,to=rp[4],ro[4]; hp,ho=int(rp[3]),int(ro[3])
        ok= (to[:hp]==tp[:hp] and ho==hp+2 and SM.get(rp[2])==ro[2])
        k=k+('match' if ok else 'nomatch',)
    C[k]+=1
print(dict(C))
