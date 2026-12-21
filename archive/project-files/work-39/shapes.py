import sys
sys.path.insert(0,'.')
from sweeps import Sim, show, norm, parse_gaps
w=sys.argv[1]; nev=int(sys.argv[2]) if len(sys.argv)>2 else 1
s=Sim(); s.side={'L':[[(0,),1]],'R':parse_gaps(w)}; s.d,s.q,s.w='R','E',(1,0)
prev=None; e=0; k=0
def shape(side): return tuple(tuple(x[0]) for x in side)
while True:
    r=s.move()
    if r=='halt': print('HALT'); break
    if r=='turn' and s.d=='L' and s.side['R']!=[[(0,),1]]: print('BOUNCE', s.steps); break
    if r=='turn' and s.d=='R':
        k+=1
        L=norm([list(x) for x in s.side['L']]); R=norm([list(x) for x in s.side['R']])
        sh=(shape(L),shape(R))
        if s.side['L']==[[(0,),1]]:
            print('EVENT',s.steps,show(R)); e+=1; prev=None
            if e>=nev: break
            continue
        if sh!=prev: print('%6d %4d  %s | %s'%(s.steps,k,show(L)[:110],show(R)[:110]))
        prev=sh
