"""How the list of clusters changes after 5*10^11 steps: number of clusters, the three most common gaps and the two
most common clusters, about every 6% in step count.  usage: python3 lattice.py MAXSTEPS MAXSECONDS > lattice_out.txt"""
import sys,pickle,collections,time
sys.path.insert(0,'.')
import macro2
S = macro2.Sim2(10)

t0=time.time(); nxt=5e11; out=[]
while S.steps<float(sys.argv[1]) and time.time()-t0<float(sys.argv[2]):
    for _ in range(5000): S.meet()
    if S.steps>=nxt:
        nxt=S.steps*1.06
        g=collections.Counter(S.gap).most_common(3); c=collections.Counter(S.cl).most_common(2)
        print("%.3e n=%d gaps=%s cl=%s"%(S.steps,len(S.cl),g,[(v,k.hex() if 0 else ''.join(map(str,k))) for k,v in c]),flush=True)
