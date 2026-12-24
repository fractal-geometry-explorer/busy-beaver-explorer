"""Tests of tripmap.py against the machine.

usage: for f in trip resync visits; do gcc -O2 -o ../c/$f ../c/$f.c; done; python3 test_tripmap.py [N]
(or TRIPBIN=dir with the three binaries)

1. trip_model against one real trip on N random words of blocks 4m+1 (words where the scan runs off are only counted).
2. cap/adv (many trips by arithmetic, real trips only at walls) against trip-by-trip runs on random words that also
   contain blocks of other lengths.
3. The accelerated run from the visit at step 21,020 against the words at all later visits of the real machine up
   to 2.6e8 steps (this passes the phase change in tick 19).
4. The phase change in tick 37: the accelerated run continues at tick 23 after it; from the configuration before the
   event the real machine is run to its next visit (tick 24) is compared.
"""
import os,random,subprocess,sys
from tripmap import *
def visits(steps):
    """(step, n, W) at the visits  W 0 1^(4n+1) 0 1 0 1 1 C>0  of the right end"""
    V=[]
    for l in subprocess.run([os.path.join(BIN,'visits'),M,str(steps),'C'],capture_output=True,text=True).stdout.strip().split('\n'):
        p=l.split(); b=dec(p[2])
        if len(b)>3 and b[-2:]==[1,2] and b[-3]%4==1 and b[-3]>=9: V.append((int(p[0]),(b[-3]-1)//4,b[:-3]))
    return V
def main(N):
    random.seed(5); agree=left=0
    for _ in range(N):
        w=[0]*14+[random.choice([0,0,0,1,1,2,3,4]) for _ in range(random.randint(3,12))]
        st,steps,B,ex=raw_trip([4*m+1 for m in w],10**8)
        try: m=trip_model(w)
        except LeftEnd: left+=1; continue
        assert st=='ok' and ex=='B' and B==[4*x+1 for x in m],(w,B,m)
        agree+=1
    print('1. one trip: %d agree, 0 disagree, %d reach the left end'%(agree,left))
    random.seed(23); tot=trips=rawc=0
    for _ in range(max(N//10,50)):
        B=[random.choice([4,5,1,1,8,9,2])]+[4*random.choice([0,0,0,1,1,2])+1 for _ in range(random.randint(4,13))]
        for _ in range(random.choice([0,1,1,2,3])): B[random.randrange(1,len(B))]=random.choice([2,2,2,6,6,6,10,10,14,3,4,7,8])
        t=random.randint(1,120); X=B; ok=True
        for _ in range(t):
            st,steps,X,ex=raw_trip(X)
            if st!='ok' or ex!='B': ok=False; break
        if not ok: continue
        Y=B; left=t
        while left>0:
            q=wall(Y); c=cap(Y[q:])
            if c>=left: Y=Y[:q]+adv(Y[q:],left); break
            if c: Y=Y[:q]+adv(Y[q:],c); left-=c
            Y=raw_trip(Y)[2]; left-=1; rawc+=1
        assert Y==X,(B,t,Y,X)
        tot+=1; trips+=t
    print('2. many trips: %d words, %d trips, %d of them run on the machine, all agree'%(tot,trips,rawc))
    real=[v for v in visits(260000000) if v[0]>21020]; W,n,k=start(); got=[]
    def seen(n,W):
        got.append((n,W)); return len(got)==len(real)
    r=run(W,n,k,10**6,on_visit=seen)
    assert r[0]=='stop' and got==[(m,w) for s,m,w in real]
    print('3. accelerated run agrees with the machine at its %d visits between steps 21,020 and 2.6e8 (ticks 9..19, a phase change, ticks 8..23)'%len(real))
    log=[]; r=run(r[1],r[2],r[3],38,log.append)
    ev=[l for l in log if 'leaves' in l]; assert len(ev)==1 and 'tick 37 trip 8631884874' in ev[0],ev
    W1,n1,k1=[101,2,41],37,8631884874
    s=resync(W1,n1,k1,10**7); assert s[0]=='sync' and s[1]=='512986' and unright(s[3])==(23,526848)
    r2=run(dec(s[2]),23,526848,24)
    def go(left,state,right):
        return subprocess.run([os.path.join(BIN,'trip'),M,state,'900000000'],input=left+' '+right+'\n',capture_output=True,text=True).stdout.split()
    t=enc(W1); out=go('00'+t[:-1],'A',t[-1]+rightpart(n1,k1))
    for _ in range(8):                      # on to the next visit of the form W 0 1^(4n+1) 0 1 0 1 1 C>0
        b=dec(out[2])
        if out[3]=='C' and b[-2:]==[1,2] and b[-3]%4==1 and b[-3]>=9: break
        out=go(out[2],out[3],'0')
    assert out[0]=='ok' and b[-3:]==[97,1,2] and b[:-3]==r2[1],(out[0],out[3],b[-3:])
    print('4. phase change of tick 37: back to the form after 512,986 steps at tick 23, trip 526,848; the next visit agrees with the machine')
    print('TRIPMAP_OK')
if __name__=='__main__': main(int(sys.argv[1]) if len(sys.argv)>1 else 3000)
