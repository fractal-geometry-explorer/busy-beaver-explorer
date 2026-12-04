import sys, threading, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.argv_saved = sys.argv
import pskip as PS
import regaccel as RA
m=sys.argv[1]; k=int(sys.argv[2]); N=int(sys.argv[3]); cap=int(float(sys.argv[4])) if len(sys.argv)>4 else 4e6
if 'mirror' in sys.argv[5:]: m=RA.mirror(m)
def go():
    a=PS.Runner(m,k,cap,4); a.run(10**6, N)
    A=a.arr
    b=PS.Runner(m,k,cap,4,noskip=True); b.run(10**6, A)
    same = (a.s.L==b.s.L and a.s.q==b.s.q and a.arr==b.arr)
    print('skip-run jumps',a.jumps,'jumped arrivals',a.jumped_arrivals,'final arrival',A,'tapes equal',same,
          'exact steps',b.s.steps.bit_length() if b.s.steps else 0,'bits; skip lb ok', a.s.steps<=b.s.steps)
threading.stack_size(1024*1024*1024); t=threading.Thread(target=go); t.start(); t.join()
