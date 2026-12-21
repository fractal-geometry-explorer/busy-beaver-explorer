import pickle,numpy as np,scipy.sparse as sp
succ,dist,vis,idx=pickle.load(open('chain_36.pkl','rb'))
N=len(idx); rows=[];cols=[]
for T,out in succ.items():
    for n in out:
        if n!='H' and n!=() and n in idx: rows.append(idx[T]);cols.append(idx[n])
P=sp.csr_matrix((np.full(len(rows),1/3),(rows,cols)),shape=(N,N))
v=np.zeros(N); v[idx[()]]=1
# distribution over excursion: v_L = mass still in excursion after L phases (not returned to [])
PT=P.T.tocsr()
surv=[];h=[]
for L in range(1,301):
    v=PT@v
    surv.append(v.sum())
for L in (1,2,5,10,20,30,40,60,80,100,108,150,200,300):
    print(L, f"{surv[L-1]:.4e}")
print("decay per phase ~", (surv[299]/surv[199])**(1/100))
