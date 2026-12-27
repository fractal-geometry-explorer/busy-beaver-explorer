import sys
names=["self","hidden","exposed","blank"]
for l in open(sys.argv[1]):
    v=l.split()
    if v[0]=='C':
        r,f,s,e=map(float,v[5:9])
        if r: print(f"N={v[1]} x={v[2]} kind={v[3]} {names[int(v[4])]:8s} reads={r:10.0f} follow={f/r:.3f} switch={s/r:.3f} stop={e/r:.3f}")
    else:
        print(f"   runs {v[4]} mean {float(v[5])/float(v[4]):.3f} share of steps after a switch {float(v[6])/float(v[5]):.3f} capped {v[7]}")
