import sys; sys.path.insert(0,'.')
import chain2
e=chain2.Engine(sys.argv[1]); T=e.T
orig=e.step_engine
state={'snap':None,'n':0}
def se():
    if state['snap'] is None and e.t>2.11e12:
        state['snap']=(dict(e.tape),e.h,e.q,e.t)
    ok=orig()
    if ok and state['snap'] is not None:
        tape0,h,q,t0=state['snap']
        # direct from snap to e.t
        N=e.t-t0; arr=bytearray(20000); off=10000-h
        for k,v in tape0.items(): arr[k+off]=1
        hh=h+off
        for i in range(N):
            r=arr[hh]; tr=T[q][r]
            if tr is None: print('direct HALT at', t0+i+1); break
            arr[hh]=tr[0]; hh+=tr[1]; q=tr[2]
        ones={k-off for k in range(20000) if arr[k]}
        print('check event', e.t, 'from', t0, 'steps', N, 'same tape', ones==set(e.tape), 'same head', hh-off==e.h, q==e.q)
        if ones!=set(e.tape):
            d=sorted(ones ^ set(e.tape)); print(' diff cells rel b', [x-e.b for x in d][:20])
        state['n']+=1; state['snap']=(dict(e.tape),e.h,e.q,e.t)
        if state['n']>=3: sys.exit()
    return ok
e.step_engine=se
e.run(int(float(sys.argv[2])))
