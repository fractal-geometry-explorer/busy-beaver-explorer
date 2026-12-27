import sys
import os as _os
sys.path.insert(0,_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'..','..','py'))
import clockx, clock
m=sys.argv[1]; C=clock.Clock(m); T=C.T
tab=''.join('---' if T[(s,b)] is None else f"{T[(s,b)][0]}{'R' if T[(s,b)][1]==1 else 'L'}{'ABCDEF'[T[(s,b)][2]]}" for s in range(6) for b in (0,1))
s=lambda x: ''.join(map(str,x)) or '-'
print(tab, s(C.plc), s(C.prc), 'ABCDEF'[C.Z], 'ABCDEF'[C.Y], C.h, s(C.jcells(C.B0)))
