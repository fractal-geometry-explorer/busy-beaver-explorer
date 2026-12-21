import sys
D=lambda j: 3 if j==0 else 2*4**j
rows=[]
for line in open(sys.argv[1]):
    if ' V:' in line and not line.startswith('SIX'):
        rows.append(list(map(int,line.split('V:')[1].split())))
for c in range(len(rows)-1):
    a,b=rows[c],rows[c+1]
    k=len(a)
    # expected generic
    gen=[a[k-1-j]-D(j) for j in range(k)][::-1]
    neg=[(k-1-i, a[i]) for i in range(k) if a[i]-D(k-1-i)<0]
    print(c, 'len',len(a),'->',len(b), 'runouts(place,t,D):',[(p,t,D(p)) for p,t in neg])
