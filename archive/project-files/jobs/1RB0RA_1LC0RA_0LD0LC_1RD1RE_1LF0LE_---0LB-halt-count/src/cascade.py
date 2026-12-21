# Finish the greedy return-count search for the twin of #436 from a saved depth-0 state.
import os, sys, pickle, json, time, threading
sys.setrecursionlimit(10**6)
threading.stack_size(1024*1024*1024)
from ev import *
import greedy
def untoks(ts):
    w=NIL
    for t in reversed(ts):
        w=(t[0],w) if len(t)==1 else (t[0],t[1],w)
    return w
CK=os.environ.get('LR_CKPT','.')
def main():
    k,inp,cnt0,wt=pickle.load(open('start_state.pkl','rb'))
    w=untoks(wt)
    t=time.time()
    c,wf=greedy.G(w)
    total=cnt0+c
    term=terminal(wf)
    res={'returns':str(total),'terminal':term,'seconds':time.time()-t}
    tmp=os.path.join(CK,'result.json.tmp'); open(tmp,'w').write(json.dumps(res)); os.rename(tmp,os.path.join(CK,'result.json'))
    print(res,flush=True)
th=threading.Thread(target=main); th.start(); th.join()
