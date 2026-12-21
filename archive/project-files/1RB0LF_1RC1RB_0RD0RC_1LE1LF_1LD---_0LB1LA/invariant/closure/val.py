import sys,random
sys.path.insert(0,'/tmp/inv/cl'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import fix, phasemap as P
def strip(w):
    w=list(w)
    while w and w[0]==0: w.pop(0)
    return w
def nfa_out(w,k,z,pad=30):
    W=[0]*pad+list(w); res=set()
    for cs,(t,hi) in fix.right_full(k,z):
        sc,K2,Z2=fix.parse((t,hi))
        # paths: process W right to left
        paths=[(cs,[])]
        for a in reversed(W):
            np=[]
            for c,out in paths:
                if c=='DONE': np.append((c,[a]+out)); continue
                for a2,l,h in fix.tiles(a,c):
                    if h: np.append(('HALT',out)); continue
                    np.append(('DONE' if l==() else l,[a2]+out))
            paths=[p for p in np if p[0]!='HALT'] + ([] )
            pass
        for c,out in paths:
            if c=='DONE':
                full=out+list(t[:hi+1]); q=len(full)-1; Z=0
                while full[q]==0: Z+=1; q-=1
                K=0
                while q>=0 and full[q]==1: K+=1; q-=1
                res.add((tuple(strip(full[:q+1])),K%4,Z%4))
    return res
rnd=random.Random(3); bad=0
for tr in range(300):
    w=[1]+[rnd.randint(0,1) for _ in range(rnd.randint(3,25))]
    k=rnd.randint(0,3); z=rnd.choice([1,3])
    K=10**20*4+k; Z=40+z
    w2,K2,Z2,dt=P.full_sweep(bytes(w),K,Z)
    exp=(tuple(w2),K2%4,Z2%4)
    got=nfa_out(w,k,z)
    if got!={exp}: bad+=1; print("MISMATCH",w,k,z,exp,got) if bad<4 else None
print("mismatches",bad)
