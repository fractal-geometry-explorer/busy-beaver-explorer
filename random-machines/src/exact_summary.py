# Summarise exactm output: truncated conditional means, trap starts, spread across pasts, by N and table share.
import sys, numpy as np, pandas as pd
base="N machine kind x t fresh gR gL starts s100 s1000 s10000 scap ssq maxL ncap p0 m0 m1 m2 m3".split()
cols=base+[f"T{z}" for z in range(18)]+[f"C{z}" for z in range(18)]
rows=[]
for fi,f in enumerate(sys.argv[2:]):
    for l in open(f):
        if l.startswith("P "):
            v=l.split()[1:]
            if len(v)==len(cols):
                r=[float(z) for z in v]; r[1]+=1000*fi      # machine ids are per file
                rows.append(r)
D=pd.DataFrame(rows,columns=cols)
D["xk"]=D.x.round(2).where(D.x>0.0075,0.005)
D["c"]=D.t/D.fresh-1                      # copied steps per fresh step so far
LONG=10                                   # "long" start: run of at least 2^LONG = 1024 steps
for z in [7,10,13,17]:
    n=2**z
    D[f"m{n}"]=D[f"T{z}"]/D.starts                                   # E[min(L,n) | past, run nonempty]
    D[f"b{n}"]=(D[f"T{z}"]-n*D[f"C{z}"])/(D.starts-D[f"C{z}"])        # the same without starts whose run reaches n
D["b128"]=(D.T7-128*D.C7)/(D.starts-D.C7)
D["bulk"]=(D.T10-1024*D.C10)/(D.starts-D.C10)                         # mean over runs shorter than 1024
D["K1024"]=D.C10; D["K131072"]=D.C17
D["long_part_1024"]=1024*D.C10/D.starts
D.to_pickle(sys.argv[1]+".pkl")
pd.set_option("display.width",260); pd.set_option("display.max_rows",500)
q=lambda p:(lambda s:s.quantile(p))
out=[]
for kind,name in [(0,"scheduled"),(1,"edge")]:
    K=D[D.kind==kind]
    T=K.groupby(["xk","N"]).agg(pasts=("bulk","size"),machines=("machine","nunique"),copied_per_fresh=("c","mean"),p_copied_over_2x=("p0","mean"),
        bulk_mean=("bulk","mean"),bulk_sd=("bulk","std"),bulk_max=("bulk","max"),
        m128_mean=("m128","mean"),m128_sd=("m128","std"),m128_max=("m128","max"),
        m1024_mean=("m1024","mean"),m1024_sd=("m1024","std"),m1024_p99=("m1024",q(.99)),m1024_max=("m1024","max"),
        m8192_mean=("m8192","mean"),m8192_sd=("m8192","std"),m8192_max=("m8192","max"),
        long_starts_mean=("K1024","mean"),long_starts_median=("K1024","median"),long_starts_max=("K1024","max"),trap_starts_mean=("K131072","mean")).reset_index()
    T["p_copied_over_2x"]=T.p_copied_over_2x/(2*T.xk); T.insert(0,"past_kind",name); out.append(T)
T=pd.concat(out); T.to_csv(sys.argv[1]+".csv",index=False,float_format="%.4f")
print(T.round(3).to_string(index=False))
