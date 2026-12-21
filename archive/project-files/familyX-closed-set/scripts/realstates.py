# Compute DFA states of real arguments (sampled) for a given language, to locate where the fixpoint leaves reality.
import sys, pickle, time
sys.path.insert(0,'.')
import vxrec as vx
from vxu import VXU
def collect(L, E0, E1, samp, maxn=None):
    x=VXU(vx.M1); x.start()
    while x.round_no<4*E0: x.round()
    real={}; c={'n':0}
    def hook(i):
        c['n']+=1
        if i<120 or c['n']%samp==0:
            w=''.join(map(str,x.t[i:]))
            q=L.pre(L.start,w)
            if q not in real: real[q]=w.rstrip('0')
    x.hook=hook
    while x.round_no<4*E1:
        x.round()
        real.setdefault(L.pre(L.start,x.word()),x.word())
    return real
