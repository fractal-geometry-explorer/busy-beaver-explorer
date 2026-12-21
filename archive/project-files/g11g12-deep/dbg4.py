import sys; sys.path.insert(0,'.')
import chain2, chain
from chain import Trouble
e=chain2.Engine(sys.argv[1])
orig=e.step_engine
done=[0]
def se():
    t0=e.t
    ok=orig()
    if not ok and e.t>2.1e12 and done[0]<3:
        done[0]+=1
        tape=dict(e.tape); h=e.h; q=e.q; b=e.b; cr=e.cr
        lo=min(tape); hi=max(tape)
        print('fallback at t',e.t,'head',h-b,'state','ABCDEF'[q],'tape right end rel b',hi-b, 'R blocks',len(e.Rs.blocks))
        # direct excursion
        T=e.T; n=0; maxh=h
        while h>=b+cr+1 and n<10**7:
            r=tape.get(h,0); tr=T[q][r]
            if tr is None: print('HALT in direct'); break
            if tr[0]: tape[h]=1
            elif r: del tape[h]
            h+=tr[1]; q=tr[2]; n+=1; maxh=max(maxh,h)
        print(' direct excursion: steps',n,'returned state','ABCDEF'[q],'max head rel b',maxh-b)
    return ok
e.step_engine=se
import io
e.run(int(float(sys.argv[2])))
