import sys, time, pickle; sys.path.insert(0,'.')
import lsim3
X = pickle.load(open(sys.argv[2],'rb')); t0 = time.time(); last=t0
while time.time() - t0 < float(sys.argv[1]):
    X.run(1e300, wall=30)
    print('%.0fs rnd %.3e steps %.4e halted %s G %d A %d kA %d conc %d' % (time.time()-t0, X.rnd, X.steps, X.halted, len(X.G), len(X.A), X.kA, X.nconc), flush=True)
    if X.halted or time.time()-last > 120:
        pickle.dump(X, open(sys.argv[3]+'.tmp', 'wb')); import os; os.replace(sys.argv[3]+'.tmp', sys.argv[3]); last=time.time()
    if X.halted: break
print(X.compact()[:3000])
pickle.dump(X, open(sys.argv[3], 'wb'))
