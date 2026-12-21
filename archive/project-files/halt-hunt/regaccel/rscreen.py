import sys, time, threading
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py/bbtools')
sys.set_int_max_str_digits(0); sys.setrecursionlimit(1000000)
threading.stack_size(512*1024*1024)
import regaccel as G
m=sys.argv[1]; sec=float(sys.argv[2])
def go():
  for mir in (False,True):
    mm=G.mirror(m) if mir else m
    for k in (2,3,4,6):
        s=G.Sim(mm,k); t=time.time(); s.run(sec)
        tag='HALT' if s.halted else ('NONHALT:'+s.nonhalt if s.nonhalt else '')
        print(m,'mir' if mir else 'fwd',k,'digits',G.ndigits(s.steps),'apps',s.napply,'cyc',s.ncycles,tag,flush=True)
        if s.halted: print('HALTSTEPS',m,mir,k,s.steps,flush=True); return
th=threading.Thread(target=go); th.start(); th.join()
