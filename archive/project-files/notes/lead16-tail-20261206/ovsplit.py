import sys; sys.path.insert(0,'/tmp'); from inc2 import inc2, _inc
cases=[("1.84e7","X||X.a.b|.Xab.X","X||XX|b|.Xab.X"),("1.91e8","X|||||X|bba.b.ba..bX","X|||||XbX||b.ba..bX"),
("1.68e9","X||||||b|||.abbXbX..aba.b","X|||||X||||...X..|.aba.b"),("8.34e9","X||||||b||||.b|bb|a.bXab.XXbab","X|||||X|X||||XX|ab|."),
("1.75e10","X||||||b|X|||X|b|||b|.abbXbXbbbXa.b","X|||||X||X|||bX|||X||bXb.")]
for name,b,a in cases:
    found=[]
    for i in range(1,len(b)):
        Y=b[i:]
        for i2 in range(1,len(a)):
            Yp=a[i2:]
            # iterate
            w=Y
            for j in range(0,5000):
                if w==Yp or (len(w)>len(Yp) and w.startswith(Yp)) : found.append((i,i2,j,b[:i],a[:i2])); break
                w=_inc(w)
            if found and found[-1][0]==i: break
        if len(found)>=3: break
    print(name, found[:3])
