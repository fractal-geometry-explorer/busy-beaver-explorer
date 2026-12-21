import json,pickle,sys,math,collections
succ,dist,vis,idx=pickle.load(open('chain_36.pkl','rb'))
tot=sum(vis)  # = mean excursion length
pi={t:vis[i]/tot for t,i in idx.items()}
for f in sys.argv[1:]:
    d=json.load(open(f)); N=d['phases']
    V=collections.Counter(); R=collections.Counter(); RT=collections.defaultdict(collections.Counter)
    for r,t,v in d['vis']:
        V[tuple(t)]+=v; R[r]+=v; RT[tuple(t)][r]+=v
    print(f"== orbit {d['orbit']}: {N} phases, M bits {d['bits']}, final tail {d['T']}, {len(V)} distinct tails")
    print("  residues M mod 3:", {r:round(R[r]/N,6) for r in sorted(R)})
    exc=dict((int(a),b) for a,b in d['exc']); ne=sum(exc.values())
    print(f"  excursions {ne}, mean length {N/ne:.5f} (model {tot:.5f}), longest {d['st']['maxexc']}")
    # chi-square over the most common tails
    top=sorted(pi,key=lambda t:-pi[t])[:25]
    chi=0;rows=[]
    for t in top:
        e=pi[t]*N; o=V.get(t,0); chi+=(o-e)**2/e; rows.append((t,o/N,pi[t]))
    rest_e=N*(1-sum(pi[t] for t in top)); rest_o=N-sum(V.get(t,0) for t in top)
    chi+=(rest_o-rest_e)**2/rest_e
    print(f"  chi-square, 25 commonest tails + rest (25 dof): {chi:.1f}")
    for t,o,p in rows[:12]: print(f"    {str(list(t)):24s} orbit {o:.6f}  model {p:.6f}")
    # residue uniformity per tail (top tails)
    worst=max(((sum((RT[t][r]-sum(RT[t].values())/3)**2/(sum(RT[t].values())/3) for r in range(3)),t) for t in top))
    print(f"  worst per-tail residue chi-square (2 dof) among top tails: {worst[0]:.2f} at {list(worst[1])}")
    # excursion length distribution vs geometric-ish model: P(len>=L)
    tail_counts=[(L,sum(v for k,v in exc.items() if k>=L)/ne) for L in (1,2,5,10,20,30,40)]
    print("  P(excursion >= L):",[(L,f"{p:.3e}") for L,p in tail_counts])
