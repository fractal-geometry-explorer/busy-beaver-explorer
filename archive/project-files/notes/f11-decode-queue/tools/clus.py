import sys
bg=int(sys.argv[1]); J=int(sys.argv[2]) # join clusters separated by < J background gaps
def clusters(t,lo):
    # positions of zeros
    z=[i for i,c in enumerate(t) if c=='0']
    gaps=[(z[i],z[i+1]-z[i]-1) for i in range(len(z)-1)]
    cl=[];cur=None;run=0
    for (p,g) in gaps:
        if g==bg:
            run+=1
            if cur is not None: cur['tail'].append(g)
            if cur is not None and run>=J:
                cur['tail']=cur['tail'][:-run]; cl.append(cur); cur=None
        else:
            if cur is None: cur={'pos':p+lo,'tail':[]}
            run=0; cur['tail'].append(g); cur['end']=p+lo
    if cur: cl.append(cur)
    return [(c['pos'],c['end'],' '.join(map(str,c['tail']))) for c in cl]
for line in sys.stdin:
    p=line.split()
    if len(p)<6: print(line.strip());continue
    cs=clusters(p[5],int(p[4]))
    print(p[1], ' | '.join(f"{a}:{w}" for a,b,w in cs))
