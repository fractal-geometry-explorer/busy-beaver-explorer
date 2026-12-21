from dm import fast
s=(4,0,11); R=[]
while len(R)<2000000:
    s=fast(s)
    if s[1]==0: R.append((s[0],s[2]))
R=R[50:]
for m in (3,9,27,81,243,729):
    P=set((b%m,c%m) for b,c in R)
    hal=set(); 
    for b in range(m):
        hal.add((b,(2*b-2)%m)); hal.add((b,(2*b-1)%m))
    print(m,len(P),'of',m*m,' halting residues reached:',len(P&hal),'of',len(hal))
