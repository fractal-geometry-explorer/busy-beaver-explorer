"""turns.py MIN W: from snap output (every step), print token views at the left extremes of long sweeps:
steps i where the head position is minimal within +-W steps and the head went >= MIN cells right since the last one."""
import sys
from tok import toks
MIN=int(sys.argv[1]) if len(sys.argv)>1 else 20
W=int(sys.argv[2]) if len(sys.argv)>2 else 40
rows=[l.split() for l in sys.stdin if not l.startswith('HALT')]
pos=[int(r[1]) for r in rows]
last=0
for i in range(len(rows)):
    if pos[i]==min(pos[max(0,i-W):i+W+1]) and (i==0 or max(pos[last:i+1])-pos[i]>=MIN):
        l,r=rows[i][3].split('|'); print(rows[i][0],toks(l),f"[{rows[i][2]}]",toks(r)); last=i
