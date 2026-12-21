import js,sim,sys,collections
CAP=64
N=int(float(sys.argv[1]))
def toks():
    out=[];p=0
    for a,b in js.L:
        if a==1: p+=b
        else: out.append(min(p,CAP)); out+=[0]*(b-1); p=0
    return out,p
m=0; c=collections.Counter(); ex={}
while m<N:
    m+=1; sim.macro()
    t,p=toks()
    # find index of first '2,2,0' after a big token, i.e. small wall after trail
    for i in range(len(t)-3):
        if t[i]>=7 and t[i+1]==2 and t[i+2]<7 and t[i+3]==0:
            key=(t[i+2], tuple(t[i+4:i+6]), 'ABCDEF'[js.s])
            c[key]+=1
            if key not in ex: ex[key]=(m,t[i:i+12],p)
            break
for k,v in sorted(c.items()): print(v,k,ex[k])
