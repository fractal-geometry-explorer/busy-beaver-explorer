# Along the orbit of DeepMind's map: at each entry into the base-3 digit phase (B -> A_pos), the slack
# a - (number of base-3 digits of k).  A halt through this phase needs slack <= 0; the parity route is closed
# (absint.py).  Prints the minimum slack per window of events (as bit length of the slack).
from dm_map import fast
import sys
s=('D0',0,0,4); N=int(float(sys.argv[1])); W=int(float(sys.argv[2])); mn=None; ev=0
def d3(k):
    n=0
    while k: k//=3; n+=1
    return n
def d3fast(k): return int(k.bit_length()/1.58496)+2
for i in range(N):
    p=s; s=fast(s)
    if s is None: print("HALT",p); break
    if p[0]=='B' and s[0]=='A_pos':
        sl=s[1]-d3fast(s[2])
        if mn is None or sl<mn: mn=sl
    if i%W==W-1:
        print(i+1, "min slack bits", mn.bit_length() if mn>0 else mn, "state sizes", s[0], [x.bit_length() for x in s[1:]], flush=True); mn=None
