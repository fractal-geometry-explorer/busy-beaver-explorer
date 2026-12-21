"""Closed form of the stable counter states inside an S1 epoch (fitted to the harvest, checked below)."""
import pickle, sys
def zalign(h):
    ao,dd,pre,used,f6,post,pf=h
    j=next(j for j in range(6) if (f6[j:]+f6[:j])=="001111")
    return ao,dd,pre+f6[:j],used+j,post,pf
def digits(V,w): return "".join("00111" if (V>>(w-1-i))&1 else "001" for i in range(w))
def trips(V): return V-bin(V).count("1")+2*((V+1)//2)+V//2
def stable(w,V,T0,U0,D0):
    """(trip offset, d used, zone, cells used) of the stable state with value V at width w"""
    return (5*2**(w-1)+T0+trips(V), w+D0, "11"+digits(V,w)+"0011110011", 3*(2**w+V)+U0+2*(V&1))
def check(H,T0,U0,D0,step):
    ok=bad=0
    for w in range(3,40):
        for V in range(2**w):
            t,dd,z,u=stable(w,V,T0,U0,D0)
            if step*t>=len(H): return ok,bad,w
            g=zalign(H[step*t])
            if (g[0],g[1],g[2],g[3],g[4])==(t,dd,z,u,""): ok+=1
            else:
                bad+=1
                if bad<4: print("mismatch",w,V,(t,dd,z,u),g)
if __name__=="__main__":
    H=pickle.load(open('/tmp/claude-0/res1/harvest_21000.pkl','rb'))
    print(check(H,-4,-5,-2,2))
