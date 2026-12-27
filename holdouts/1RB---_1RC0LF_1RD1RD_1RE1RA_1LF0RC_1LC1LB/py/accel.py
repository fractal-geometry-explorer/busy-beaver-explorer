"""Accelerated run of 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB (tested, not proved).

usage: gcc -O2 -o ../c/cycle ../c/cycle.c
       python3 accel.py raw N c1,c2,...   plain run, tape hash at main events c1,c2,... up to N
       python3 accel.py acc N [c1,...]    accelerated run to N main events (same hashes at the checkpoints)

Raw simulation (orc2) between 'F-entry' events; at an event the tape is  W | clock  with the clock a binary counter c of k bits
and W a binary down-counter (model.py).  N = min(value of W's digits, 2^k-1-c) cycles are skipped at once."""
import os,subprocess,sys,hashlib
HERE=os.path.dirname(os.path.abspath(__file__))
CYCLE=os.environ.get('CYCLE',os.path.join(HERE,'..','c','cycle'))
M1='1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB'
class Raw:
    def __init__(s,maxsteps=10**12):
        s.p=subprocess.Popen([CYCLE,M1,str(maxsteps)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def run(s,L,S,R):
        s.p.stdin.write('%s %s %s\n'%(L or '-',S,R or '-')); s.p.stdin.flush()
        o=s.p.stdout.readline().split(); return o[0],int(o[1]),('' if o[2]=='-' else o[2]),o[3],o[4]
def clock(R):
    assert R.startswith('10100') and R.endswith('101') and (len(R)-8)%3==0,R
    body=R[5:-3]; k=len(body)//3; c=0
    for i in range(k):
        grp=body[3*i:3*i+3]; assert grp in('100','101'),R
        if grp=='101': c|=1<<i
    return k,c
def mkclock(k,c):
    return '10100'+''.join('101' if (c>>i)&1 else '100' for i in range(k))+'101'
def digits(W):
    """W: cells of the word (without the zero that follows it). Returns (positions, bits) of digit cells, LSB first,
    using only the regular part (zeros at distance multiple of 3 from the right end, top regular zero excluded)."""
    n=len(W)  # implied zero at index n
    zs=[n]; i=n-1
    while i>=0:
        if W[i]=='0':
            if (n-i)%3!=0 or zs[-1]-i<3: break
            zs.append(i)
        i-=1
    reg_complete = i<0
    # zs: descending cell indices of regular zeros. slots: s=(n-z)/3 distance
    if len(zs)<3: return [],[]
    S=[(n-z)//3 for z in zs]  # ascending distance; S[0]=0
    top=len(S)-1  # index of top regular zero: excluded
    Q=2; pos=[]; bits=[]
    for j in range(0,top):
        z=S[j]
        if Q==0 and j>0: pos.append(z); bits.append(1)
        elif Q==0 and j==0: raise Exception('Q0 at start')
        if j+1>top-0 and False: break
        nxt=S[j+1]; gap=nxt-z
        if j+1==top:
            break
        p=z+2
        while p<nxt:
            if Q>0: Q-=1
            if Q==0: pos.append(p); bits.append(0)
            p+=2
        if gap%2==0:
            if Q>0: Q-=1
        else: Q=max(Q+1,2)
    return pos,bits
def apply(W,pos,v):
    n=len(W); w=list(W)
    for i,p in enumerate(pos):
        w[n-3*p]='0' if (v>>i)&1 else '1'
    return ''.join(w)
def main(maxev,log_every=0,verify=None):
    raw=Raw(); L,S,R='','A',''; ev=0; rawsteps=0; jumps=0
    while True:
        st,k,L,S,R=raw.run(L,S,R); rawsteps+=k
        if st!='ev': print('STOP',st,'events',ev,'rawsteps',rawsteps); return st
        kb,c=clock(R)
        W=L+'1'
        # last block length
        lb=len(W)-1-W.rfind('0') if '0' in W else len(W)
        if lb!=2:
            ev+=1
            if verify is not None and ev in verify:
                print('CHK',ev,hashlib.md5((L+'|'+R).encode()).hexdigest()[:12])
            pos,bits=digits(W)
            v=sum(b<<i for i,b in enumerate(bits))
            room=(1<<kb)-1-c
            N=min(v,room)
            if verify is not None:
                nxt=min([x for x in verify if x>ev],default=None)
                if nxt is not None: N=min(N,nxt-ev)
            if N>0:
                W2=apply(W,pos,v-N); L=W2[:-1]; assert W2[-1]=='1'
                R=mkclock(kb,c+N); ev+=N; jumps+=1
                if verify is not None and ev in verify:
                    print('CHK',ev,hashlib.md5((L+'|'+R).encode()).hexdigest()[:12])
        if log_every:
            import time
            if not hasattr(main,'t0'): main.t0=time.time(); main.last=0
            if time.time()-main.last>log_every:
                main.last=time.time(); print('t=%ds events~2^%d rawsteps %.3g jumps %d tape %d clockbits %d'%(time.time()-main.t0,ev.bit_length(),rawsteps,jumps,len(L)+len(R),kb),flush=True)
        if ev>=maxev: print('END events',ev,'rawsteps',rawsteps,'jumps',jumps,'tape',len(L)+len(R),'clockbits',kb); return 'end'
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='raw':
        raw=Raw(); L,S,R='','A',''; chk=set(int(x) for x in sys.argv[3].split(','))
        ev=0
        while ev<int(sys.argv[2]):
            st,k,L,S,R=raw.run(L,S,R)
            if L.endswith('01'): continue
            ev+=1
            if ev in chk: print('CHK',ev,hashlib.md5((L+'|'+R).encode()).hexdigest()[:12])
    else:
        main(int(sys.argv[2]),log_every=(20 if len(sys.argv)<=3 else 0),verify=set(int(x) for x in sys.argv[3].split(',')) if len(sys.argv)>3 else None)
