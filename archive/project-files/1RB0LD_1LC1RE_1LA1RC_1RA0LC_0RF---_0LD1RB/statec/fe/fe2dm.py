import pickle,sys
L=open(sys.argv[1]).read().split('\n')
q,d=map(int,L[0].split()[1:3])
i=[k for k,x in enumerate(L) if x.startswith('L ')][0]; m=int(L[i].split()[1]); Litems=[(x.split()[0],int(x.split()[1],16)) for x in L[i+1:i+1+m]]
j=i+1+m; m2=int(L[j].split()[1]); Ritems=[(x.split()[0],int(x.split()[1],16)) for x in L[j+1:j+1+m2]]
l=[(tuple(int(ch) for ch in reversed(w)),n) for w,n in reversed(Litems)]
r=[(tuple(int(ch) for ch in w),n) for w,n in reversed(Ritems)]
pickle.dump({'c':(l,r,q,'R' if d else 'L')},open(sys.argv[2],'wb'))
