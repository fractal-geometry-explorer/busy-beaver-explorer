# Build the result tables for STEP_B.md from the pickled per-past table written by exact_summary.py.
import sys, numpy as np, pandas as pd
D=pd.read_pickle(sys.argv[1]); out=sys.argv[2]
for z in range(18): D[f"mm{z}"]=D[f"T{z}"]/D.starts
D["kindname"]=D.kind.map({0:"scheduled",1:"edge"})
# 1. tail of the run-length law, pooled over scheduled pasts
rows=[]
for (N,xk),K in D[D.kind==0].groupby(["N","xk"]):
    for z in range(18): rows.append(dict(N=int(N),x=xk,length_at_least=2**z,share=K[f"C{z}"].sum()/K.starts.sum(),runs=int(K.starts.sum())))
pd.DataFrame(rows).to_csv(out+"/exact_run_length_tail.csv",index=False,float_format="%.3g")
# 2. cut at a fraction of the steps so far
def m_at(row,frac):
    lz=np.log2(frac*row.t)
    if lz>=17 or lz<0: return np.nan
    z0=int(np.floor(lz)); w=lz-z0
    return row[f"mm{z0}"]*(1-w)+row[f"mm{z0+1}"]*w
rows=[]
K0=D[(D.x>0.0075)&(D.x<0.035)]
for (kind,N),K in K0.groupby(["kindname","N"]):
    for f in [0.01,0.05,0.2]:
        v=K.apply(lambda r:m_at(r,f),axis=1).dropna()
        rows.append(dict(past_kind=kind,N=int(N),cut_as_share_of_steps_so_far=f,pasts=len(v),machines=K.machine.nunique(),mean=v.mean(),median=v.median(),p90=v.quantile(.9),p99=v.quantile(.99),max=v.max()))
pd.DataFrame(rows).to_csv(out+"/exact_mean_cut_share_of_history.csv",index=False,float_format="%.3f")
# 3. edge pasts
rows=[]
for N,K in D[(D.kind==1)&(D.x>0.0075)&(D.x<0.035)].groupby("N"):
    rows.append(dict(N=int(N),pasts=len(K),machines=K.machine.nunique(),fresh_steps_so_far=K.fresh.mean(),mean_runs_under_1024=K.bulk.mean(),sd=K.bulk.std(),max=K.bulk.max(),
        mean_cut_1024=K.m1024.mean(),max_cut_1024=K.m1024.max(),starts_reaching_1024=K.K1024.mean(),starts_reaching_1024_over_sqrt_fresh=(K.K1024/np.sqrt(K.fresh)).mean(),starts_reaching_131072=K.K131072.mean()))
pd.DataFrame(rows).to_csv(out+"/exact_edge_pasts.csv",index=False,float_format="%.3f")
# 4. bulk law against 4(1+c)
S=D[(D.kind==0)].groupby(["N","xk"]).agg(pasts=("bulk","size"),mean_runs_under_1024=("bulk","mean"),copied_per_fresh_step=("c","mean"),p_copied=("p0","mean")).reset_index()
S["four_times_1_plus_c"]=4*(1+S.copied_per_fresh_step); S["ratio"]=S.mean_runs_under_1024/S.four_times_1_plus_c
S.rename(columns={"xk":"x"}).to_csv(out+"/exact_bulk_mean_vs_4_1_plus_c.csv",index=False,float_format="%.4f")
