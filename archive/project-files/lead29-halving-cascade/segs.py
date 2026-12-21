import sys
# maximal alternating segment lengths (cells) of a tape string
every=int(sys.argv[1]) if len(sys.argv)>1 else 1
for k,line in enumerate(sys.stdin):
    if k%every: continue
    t,st,h,tp=line.split()
    segs=[];start=0
    for i in range(len(tp)-1):
        if tp[i]==tp[i+1]:
            segs.append(i+1-start); start=i+1
    segs.append(len(tp)-start)
    big=[s for s in segs if s>=20]
    print(t,st,len(tp),len(segs),big[:14])
