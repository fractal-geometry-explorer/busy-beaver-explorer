import sys
M="1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC"
T={}
for q,s in enumerate(M.split('_')):
    for b in range(2):
        x=s[3*b:3*b+3]
        T[q,b]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
def trip(R):
    """one inner trip on the list R (cells right of the counter). returns new R"""
    i=0;R=R+[0]*6;n=len(R)
    g=lambda j: R[j]
    while True:
        if g(i)==0:
            return R[:i]+[1,1,1]+R[i+1:]
        if g(i+1)==1: i+=2; continue
        if g(i+2)==0: i+=3; continue
        return R[:i+2]+[0,1,0]+R[i+3:]
def post_E(tape):
    """tape = cells from the left 0 (head there, state E). micro-simulate to the first canonical event. returns (k,R) or 'HALT'"""
    t=dict(enumerate(tape));p=0;q=4;lastd=-1
    for step in range(10**7):
        b=t.get(p,0)
        if q==3 and b==1 and lastd==-1 and t.get(p+1,0)==1 and step>0:
            hi=max(t); return p-1,[t.get(i,0) for i in range(p,hi+1)]
        if T[q,b] is None: return 'HALT'
        w,d,q=T[q,b]; t[p]=w;p+=d;lastd=d
        if p<0: return 'LEFT'
    return 'LIMIT'
def strip(R):
    while R and R[-1]==0: R=R[:-1]
    return R
if __name__=="__main__":
    evs=[]
    for l in open('c4.txt'):
        a,b=l.split(':'); cells=[]
        for tok in b.split():
            s,n=tok.split('^'); cells+=[int(s)]*int(n)
        evs.append(cells)
    start=int(sys.argv[1]); N=int(sys.argv[2])
    cur=evs[start]; ok=0
    for e in range(start,start+N):
        r=post_E(cur)
        if isinstance(r,str): print('event',e,r); break
        k,R=r
        ntr=0
        while k>=0:
            R=strip(trip(R)); k-=2; ntr+=1
        # k==-1: E event with tape 0 R ;  (k even case -> -2?)
        if k!=-1: print('even counter at',e,k); break
        cur=[0]+R
        if cur!=strip(evs[e+1]):
            print('MISMATCH at event',e+1); print(cur[:80]); print(evs[e+1][:80]); break
        ok+=1
    print('ok',ok)
