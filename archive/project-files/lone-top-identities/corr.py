import sys; sys.path.insert(0,'.')
from ev import *
Ws=rounds(int(sys.argv[1])+1)
k=int(sys.argv[1])
la=derive_log(Ws[k-1]); lb=derive_log(Ws[k])
ov=[(b,info) for kind,b,a,info in la if kind=='over']
mk=[(kind,b,a,info) for kind,b,a,info in lb if kind in ('even','odd','tail','over')]
print('round',k,'overflows',len(ov))
for o in ov[:40]: print('  ov n=%d J=%d'%(o[0][0],o[1][1]), '4^n-J=',4**(o[0][0]-1)-o[1][1] if False else 4**o[0][0]-o[1][1])
print('round',k+1)
for m in mk[:60]: print('  ',m[0],m[1],m[2],m[3] if m[0]!='over' else (m[3][0],m[3][1]))
