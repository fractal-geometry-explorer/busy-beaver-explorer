import sys,collections
import os; M=os.environ.get('TM','1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD')
tr={}
for q,g in enumerate(M.split('_')):
    for y in (0,1):
        t=g[3*y:3*y+3]
        tr[(q,y)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
LMIN=12; MARG=6; PB=30
def bulk(P,mode):
    b=['10']*P; b[P-1]='00'
    if mode: b[P-1-2]='00'
    return ''.join(b)
def split(cells):
    N=len(cells)
    if N%2: off=1
    else: off=0
    # parse pairs from the right
    P=(N-off)//2; last=-1  # last irregular cell index (from left)
    for j in range(P):
        st=off+2*j; pr=cells[st:st+2]; idx=P-1-j
        if pr=='10': continue
        if pr=='00' and (idx==0 or idx%3==2): continue
        last=st+1
    if off and last<0: last=0
    if cells[-2:]!='00': return ('BADEND',)
    c=max(LMIN,last+1+MARG)
    if (N-c)%2: c+=1
    if N-c<6: return ('SHORT',)
    return (cells[:c],((N-c)//2)%3)
def step(Z,phi,mode,maxsteps=10**6):
    P=PB+((phi-PB)%3)
    tape=list(map(int,Z+bulk(P,mode)))
    h=len(tape)-2; q=3; lo=0; hi=len(tape)-1
    T=collections.defaultdict(int,{i:v for i,v in enumerate(tape)})
    for s in range(maxsteps):
        y=T[h]; t=tr[(q,y)]
        if t is None: return ('HALT',)
        w,d,nq=t; T[h]=w; ph=h; h+=d; q=nq
        if h<lo: lo=h
        if h>hi: hi=h
        elif ph==hi and h<ph and q==3 and T[hi]==0 and T[hi-1]==0 and s>2:
            return split(''.join(str(T[i]) for i in range(lo,hi+1)))
    return ('LONG',)
def show(s): 
    z=s[0]; return '%d %s'%(s[1],z)
if __name__=='__main__':
    mode=sys.argv[2]
    if mode=='val':
        rows=[l.split()[2] for l in open(sys.argv[3])]
        bad=collections.Counter(); ok=0
        for k in range(len(rows)-1):
            a=split(rows[k]); b=split(rows[k+1])
            if len(a)<2 or len(b)<2: bad['skip']+=1; continue
            res=[step(a[0],a[1],m) for m in (0,1)]
            if b in res: ok+=1
            else:
                bad['miss']+=1
                if bad['miss']<4: print(k,a,b,res)
        print(ok,bad)
    if mode=='bfs':
        rows=[l.split()[2] for l in open(sys.argv[3])]
        start=split(rows[int(sys.argv[5])]); seen={start:None}; Q=collections.deque([start]); ev=collections.Counter()
        lim=int(sys.argv[4]); maxz=0
        while Q and len(seen)<lim:
            s=Q.popleft()
            for m in (0,1):
                r=step(s[0],s[1],m)
                if len(r)<2:
                    ev[r[0]]+=1
                    if ev[r[0]]<=1:
                        path=[]; x=s
                        while x is not None: path.append(x); x=seen[x]
                        print(r[0],'depth',len(path))
                        for x in path[::-1][-10:]: print('  ',show(x))
                    continue
                if r not in seen:
                    seen[r]=s; Q.append(r)
                    if len(r[0])>maxz: maxz=len(r[0]); print('maxz',maxz,len(seen),show(r))
        print(len(seen),len(Q),ev)
