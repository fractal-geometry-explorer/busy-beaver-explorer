import sys,pickle,time
sys.path.insert(0,'.')
import msim
ev=[]
msim.LOG=lambda kind,steps,A,b,z,k: ev.append((kind,steps,A,b,z,k))
s=msim.Sim(); t=time.time()
a0=float(sys.argv[1]); N=float(sys.argv[2])
msim.run(s,until_steps=a0); ev.clear(); print('reached',s.steps,time.time()-t,flush=True)
msim.run(s,until_steps=N); print('done',len(ev),time.time()-t)
pickle.dump(ev,open(sys.argv[3],'wb'))
