import sys
sys.path.insert(0,'.')
from sweeps import Sim, show, norm, parse_gaps
def cyc(stack, queue, n=1):
    s=Sim(); s.side={'L':parse_gaps(stack),'R':parse_gaps(queue)}; s.d,s.q,s.w='R','E',(1,0)
    out=[]; st0=0
    while len(out)<n:
        r=s.move()
        if r=='halt': return 'HALT'
        if r=='turn' and s.d=='L' and s.side['R']!=[[(0,),1]]: out.append('BOUNCE'); break
        if r=='turn' and s.d=='R':
            out.append((s.steps-st0, show(norm([list(x) for x in s.side['L']]))[:80], show(norm([list(x) for x in s.side['R']]))))
            st0=s.steps
    return out
if __name__=='__main__':
    for x in cyc(sys.argv[1], sys.argv[2], int(sys.argv[3])): print(x)
