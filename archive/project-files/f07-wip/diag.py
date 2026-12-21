import sys,time,pickle
sys.path.insert(0,'/tmp/w')
from rsim import RSim
from collections import Counter
M=sys.argv[1]; a=float(sys.argv[2]); b=float(sys.argv[3])
sim=RSim(M); sim.KEEP=32
sim.run(int(a)); sim.jlog=[]
st=Counter(); seq=[]
def cb(s):
    sig=s.samples[-1][0]
    prev=s.hist.get(sig,[])
    st['novel' if not prev else 'seen%d'%min(len(prev),5)]+=1
    seq.append((sig%997,len(prev),len(s.samples[-1][1])))
sim.on_sample=cb
t0=time.time(); n0=sim.nsamp; k0=sim.jumped
sim.run(int(b))
print(time.time()-t0,'samples',sim.nsamp-n0,'skipped',sim.jumped-k0,'jumps',len([j for j in sim.jlog if (j[1] or 0)>=2]))
print(st.most_common())
print(seq[2000:2060])
