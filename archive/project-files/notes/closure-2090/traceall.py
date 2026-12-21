import sys,pickle,time
sys.path.insert(0,'.')
import msim
ev=[]
msim.LOG=lambda kind,steps,A,b,z,k: ev.append((kind,steps,A,b,z,k))
s=msim.Sim(); t=time.time()
N=float(sys.argv[1])
msim.run(s,until_steps=N); print('done',len(ev),time.time()-t)
pickle.dump(ev,open(sys.argv[2],'wb'))
