import sys, copy
sys.path.insert(0,'.')
from sweeps import Sim, show, norm
sim=Sim(); lastev=None; n=0
while sim.steps<float(sys.argv[1]):
    r=sim.move()
    if r=='turn' and sim.d=='R':
        if sim.side['L']==[[(0,),1]]: lastev=(sim.steps-3, show(norm([list(x) for x in sim.side['R']]))[:120])
        R=sim.side['R']
        if R and R[0][0][0]==2:
            n+=1
            print('step',sim.steps,'| last event',lastev)
            print('   stack:', show(sim.side['L'])[:200])
            print('   queue:', show(R)[:200])
