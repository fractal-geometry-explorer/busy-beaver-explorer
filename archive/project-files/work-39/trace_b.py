import sys
sys.path.insert(0,'.')
from sweeps import Sim, show, norm, parse_gaps
w=sys.argv[1]
s=Sim(); s.side={'L':[[(0,),1]],'R':parse_gaps(w)}; s.d,s.q,s.w='R','E',(1,0)
for _ in range(400000):
    r=s.move()
    if r=='halt': print('HALT',s.steps); break
    if r=='turn' and s.d=='L' and s.side['R']!=[[(0,),1]]:
        print('BOUNCE at',s.steps,'| stack',show(s.side['L'])[:150],'| R',show(s.side['R'])[:150]); 
        if len(sys.argv)<3: break
    if r=='turn' and s.d=='R':
        R=s.side['R']
        if s.side['L']==[[(0,),1]]: print('event',s.steps,show(norm([list(x) for x in R])))
        elif len(sys.argv)>2: print('  frame',s.steps,'| stack',show(s.side['L'])[:120],'| queue',show(R)[:120])
