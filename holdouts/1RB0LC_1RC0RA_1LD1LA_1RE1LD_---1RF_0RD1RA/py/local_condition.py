"""local_condition.py SEED TRIALS STEPS: random starts A>1; how often is the local condition (README, step 7) lost?"""
import random, collections, sys
M = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"
T = {("ABCDEF"[q], y): (int(M[q*7+y*3]), 1 if M[q*7+y*3+1] == "R" else -1, M[q*7+y*3+2]) for q in range(6) for y in (0, 1) if M[q*7+y*3+2] != "-"}
def run_blocks_left(t,h):
    b=[];i=h
    while len(b)<3:
        u=0
        while t[i]: u+=1;i-=1
        b.append(u); 
        if not t[i-1]: break     # blank (or a double zero)
        i-=1
    return b
def dangerous(t,h,hi):
    i=h+1
    # singles separated by 1 or 2 zeros up to a gap >= 3 / the end
    while True:
        if t[i]!=1: return False
        if t[i+1]: return False
        if not t[i+2] and not t[i+3]: return True
        i+= 2 if t[i+2] else 3
def bad(t,h):
    b=run_blocks_left(t,h)
    return b[0]%2==1 and (len(b)==1 or b[1] in(2,3))
def start(rng,rmax,tail):
    W=[rng.randint(1,rng.choice([3,8])) for _ in range(rng.randint(1,5))]
    R=[1]*rng.randint(0,2)+[rng.randint(0,rmax) for _ in range(rng.randint(0,4))]
    l=[]
    for u in W: l+=[1]*u+[0]
    l.pop(); r=[1,0]
    for u in R: r+=[1]*u+[0]
    r+=tail
    return l,r
def go(l,r,lim):
    off=60; t=[0]*off+l+r+[0]*400; h=off+len(l)-1; s='A'; ev=0
    for n in range(lim):
        if s=='A' and t[h]:
            if dangerous(t,h,0):
                if bad(t,h):
                    return ('viol',ev,n)
            ev+=1
        if h<6: return ('left',ev,n)
        if (s,t[h]) not in T: return ('HALT',ev,n)
        w,d,s=T[s,t[h]]; t[h]=w; h+=d
        if h>len(t)-10: t+=[0]*400
    return ('ok',ev,n)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); C=collections.Counter(); ex={}
    for i in range(int(sys.argv[2])):
        l,r=start(rng,9,[1,0,1])
        k,ev,n=go(l,r,int(sys.argv[3]))
        if k=='viol' and ev==0: C['start excluded']+=1; continue
        C[k]+=1
        if k in('viol','HALT') and (k not in ex or len(l+r)<len(''.join(ex[k][0]))): ex[k]=(''.join(map(str,l+['|']+r)),ev,n)
    print(C,ex)
